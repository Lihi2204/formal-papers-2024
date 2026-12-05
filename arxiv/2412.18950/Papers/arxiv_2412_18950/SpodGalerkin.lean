module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tobias Breiten, Shubhaditya Burela, and
Philipp Schulze, "Optimal control for a class of linear transport-dominated systems via the
shifted proper orthogonal decomposition", arXiv:2412.18950 (arXiv:2412.18950v1, 2024-12-25),
https://arxiv.org/abs/2412.18950v1. Original paper copyright (c) 2024 Tobias Breiten,
Shubhaditya Burela, and Philipp Schulze, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors or licensor is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2412_18950.SpodAnsatz

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Nonlinear sPOD-Galerkin Dynamical System and Variational Projection

Formalization of the shift-derivative chain rule, nonlinear sPOD-Galerkin reduced dynamical system,
variational Galerkin projection equivalences, Gram least-squares initial condition, and single- vs.
multi-frame initial-condition behavior of Section 2.2 of Breiten, Burela,
and Schulze (`arXiv:2412.18950v1`).

## Main declarations

- **Differential & chain-rule calculus**: `hasFDerivAt_spodBasisMatrix_entry`,
  `hasFDerivAt_spodLift_shift`, `hasFDerivAt_spodLift_shift_apply`,
  `hasFDerivAt_spodLift_shift_of_hasDerivAt`, `hasDerivAt_spodLift`,
  `hasDerivAt_spodBasisMatrix_mulVec`, `hasDerivAt_spodAmpBlockDiag_mulVec`,
  `hasDerivAt_transpose_spodAmpBlockDiag_mulVec`.
- **Galerkin system, variational projection & witnesses**: `spodRhsMatrix`, `IsSpodGalerkinODEAt`,
  `IsSpodGalerkinInit`, `IsSpodGalerkinSol`, `spodResidual`, `isSpodGalerkinODEAt_iff_fromBlocks`,
  `isSpodGalerkinODEAt_iff_residual_orthogonal`,
  `isSpodGalerkinODEAt_iff_jacobian_transpose_mulVec_residual`,
  `isSpodGalerkinODEAt_iff_forall_dotProduct_residual`,
  `isSpodGalerkinODEAt_iff_forall_inner_residual`,
  `isSpodGalerkinODEAt_iff_deriv_residual_orthogonal`, `gram_eq_iff_isMin_euclideanSq`,
  `isSpodGalerkinInit_iff_isMin_initial_error`, `spodM1_eq_one_of_subsingleton`,
  `isSpodGalerkinInit_iff_eq_transpose_mulVec_of_subsingleton`, `spodTwoFrameT`, `spodTwoFrameU`,
  `two_frame_gram_non_orthonormal_witness`, `rotation_oneFrame_isSpodGalerkinSol_witness`.

## Source correspondence

Anchored to `template.tex` (`arXiv:2412.18950v1`, Section 2.2,
lines 340–372): `\label{eq_def:sPOD_galerkin}` (lines 341–347, where
`\mathcal{D}_\mathrm{s}(a_\mathrm{s})^\top` is a font-variant notation for
`D_\mathrm{s}(a_\mathrm{s})^\top`), multi-frame Gram initial condition remark (line 362,
confirmed for `K ≥ 2` by `two_frame_gram_non_orthonormal_witness`), and lifted state reconstruction
(line 366).
-/

public section

namespace Papers.arxiv_2412_18950

open scoped Matrix BigOperators

/-! ### 4. Differential and Chain-Rule Calculus of `V_s(z_s)`, `D_s(a_s)`, and `spodLift` -/

section DifferentialCalculus

variable {m κ : Type*} {ρ : κ → Type*} [Fintype m]

/-- Entrywise Fréchet derivative of `z ↦ spodBasisMatrix T_bar U z x idx` at `z_s` is
`(spodDerivBasisMatrix dT_bar U z_s x idx) • ContinuousLinearMap.proj idx.1`. -/
theorem hasFDerivAt_spodBasisMatrix_entry [Finite κ] (T_bar dT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) {z_s : κ → ℝ}
    (hT : ∀ (k : κ) (x y : m), HasDerivAt (fun z ↦ T_bar k z x y) (dT_bar k (z_s k) x y) (z_s k))
    (x : m) (idx : Sigma ρ) :
    HasFDerivAt (fun z ↦ spodBasisMatrix T_bar U z x idx)
      ((spodDerivBasisMatrix dT_bar U z_s x idx) •
        (ContinuousLinearMap.proj idx.1 : (κ → ℝ) →L[ℝ] ℝ)) z_s := by
  let : Fintype κ := Fintype.ofFinite κ
  have hfn : (fun z ↦ spodBasisMatrix T_bar U z x idx) =
      fun z ↦ ∑ y : m, T_bar idx.1 (z idx.1) x y * U idx.1 y idx.2 := by
    ext z; simp [spodBasisMatrix_apply, Matrix.mulVec, dotProduct]
  have hterm : ∀ y : m,
      HasFDerivAt (fun z ↦ T_bar idx.1 (z idx.1) x y * U idx.1 y idx.2)
        ((dT_bar idx.1 (z_s idx.1) x y * U idx.1 y idx.2) •
          (ContinuousLinearMap.proj idx.1 : (κ → ℝ) →L[ℝ] ℝ)) z_s := fun y ↦ by
    have hproj : HasFDerivAt (fun z : κ → ℝ ↦ z idx.1)
        (ContinuousLinearMap.proj idx.1 : (κ → ℝ) →L[ℝ] ℝ) z_s :=
      (ContinuousLinearMap.proj idx.1 : (κ → ℝ) →L[ℝ] ℝ).hasFDerivAt
    have hcomp := HasDerivAt.comp_hasFDerivAt z_s (hT idx.1 x y) hproj
    convert hcomp.mul_const (U idx.1 y idx.2) using 1
    · rfl
    · rw [smul_smul, mul_comm]
  rw [hfn]
  have hsum := HasFDerivAt.fun_sum fun y (_ : y ∈ Finset.univ) ↦ hterm y
  convert hsum using 1
  rw [← Finset.sum_smul]
  simp [spodDerivBasisMatrix_apply, Matrix.mulVec, dotProduct]

/-- **Key shift-derivative identity**: for fixed amplitudes `a_s`, the Fréchet derivative of
`z ↦ spodLift (spodBasisMatrix T_bar U z) a_s` at `z_s` is `W_s(z_s) * D_s(a_s)`. -/
theorem hasFDerivAt_spodLift_shift [Fintype κ] [DecidableEq κ] [∀ k, Fintype (ρ k)]
    (T_bar dT_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ) (a_s : Sigma ρ → ℝ)
    {z_s : κ → ℝ}
    (hT : ∀ (k : κ) (x y : m), HasDerivAt (fun z ↦ T_bar k z x y) (dT_bar k (z_s k) x y) (z_s k)) :
    HasFDerivAt (fun z ↦ spodLift (spodBasisMatrix T_bar U z) a_s)
      ((spodDerivBasisMatrix dT_bar U z_s *
        spodAmpBlockDiag a_s).mulVecLin.toContinuousLinearMap) z_s := by
  rw [hasFDerivAt_pi']; intro x
  have hcoord : (fun z ↦ spodLift (spodBasisMatrix T_bar U z) a_s x) =
      fun z ↦ ∑ idx : Sigma ρ, spodBasisMatrix T_bar U z x idx * a_s idx := by
    ext z; simp [spodLift_apply, Matrix.mulVec, dotProduct]
  have hsum : HasFDerivAt
      (fun z ↦ ∑ idx : Sigma ρ, spodBasisMatrix T_bar U z x idx * a_s idx)
      (∑ idx : Sigma ρ, (spodDerivBasisMatrix dT_bar U z_s x idx * a_s idx) •
        (ContinuousLinearMap.proj idx.1 : (κ → ℝ) →L[ℝ] ℝ)) z_s :=
    HasFDerivAt.fun_sum fun idx _ ↦ by
      simpa only [smul_smul, mul_comm] using
        (hasFDerivAt_spodBasisMatrix_entry T_bar dT_bar U hT x idx).mul_const (a_s idx)
  rw [hcoord]
  convert hsum using 1
  ext h_z
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, FunLike.coe_sum,
    Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec]
  simp only [dotProduct, spodAmpBlockDiag_mulVec]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_; ring

/-- Exact directional evaluation `(V_s'(z_s) a_s) h_z = W_s(z_s) *ᵥ (D_s(a_s) *ᵥ h_z)`. -/
theorem hasFDerivAt_spodLift_shift_apply [Fintype κ] [DecidableEq κ] [∀ k, Fintype (ρ k)]
    (T_bar dT_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ) (a_s : Sigma ρ → ℝ)
    {z_s : κ → ℝ}
    (hT : ∀ (k : κ) (x y : m), HasDerivAt (fun z ↦ T_bar k z x y) (dT_bar k (z_s k) x y) (z_s k))
    (h_z : κ → ℝ) :
    fderiv ℝ (fun z ↦ spodLift (spodBasisMatrix T_bar U z) a_s) z_s h_z =
      spodDerivBasisMatrix dT_bar U z_s *ᵥ (spodAmpBlockDiag a_s *ᵥ h_z) := by
  rw [(hasFDerivAt_spodLift_shift T_bar dT_bar U a_s hT).fderiv]; simp [Matrix.mulVec_mulVec]

open scoped Matrix.Norms.Elementwise Topology in
/-- Matrix-normed variant of `hasFDerivAt_spodLift_shift` under `Matrix.Norms.Elementwise`. -/
theorem hasFDerivAt_spodLift_shift_of_hasDerivAt [Fintype κ] [DecidableEq κ] [∀ k, Fintype (ρ k)]
    (T_bar dT_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ) (a_s : Sigma ρ → ℝ)
    {z_s : κ → ℝ} (hT : ∀ k : κ, HasDerivAt (T_bar k) (dT_bar k (z_s k)) (z_s k)) :
    HasFDerivAt (fun z ↦ spodLift (spodBasisMatrix T_bar U z) a_s)
      ((spodDerivBasisMatrix dT_bar U z_s *
        spodAmpBlockDiag a_s).mulVecLin.toContinuousLinearMap) z_s := by
  refine hasFDerivAt_spodLift_shift T_bar dT_bar U a_s fun k x y ↦ ?_
  rw [hasDerivAt_iff_isLittleO]
  have hle : (fun z ↦ T_bar k z x y - T_bar k (z_s k) x y -
      (z - z_s k) * dT_bar k (z_s k) x y) =O[𝓝 (z_s k)]
      fun z ↦ T_bar k z - T_bar k (z_s k) - (z - z_s k) • dT_bar k (z_s k) :=
    Asymptotics.isBigO_of_le (𝓝 (z_s k)) fun z ↦ by
      simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using
        Matrix.norm_apply_le_norm
          (T_bar k z - T_bar k (z_s k) - (z - z_s k) • dT_bar k (z_s k)) (i := x) (j := y)
  exact hle.trans_isLittleO (hasDerivAt_iff_isLittleO.mp (hT k))

/-- **Time-derivative chain rule for the lifted sPOD state**: along differentiable curves `a_s`
and `z_s`, `q_hat t := spodLift (V_s (z_s t)) (a_s t)` has derivative
`V_s(z_s t) *ᵥ da_s + W_s(z_s t) *ᵥ (D_s(a_s t) *ᵥ dz_s)`. -/
theorem hasDerivAt_spodLift [Fintype κ] [DecidableEq κ] [∀ k, Fintype (ρ k)]
    (T_bar dT_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ)
    {a_s : ℝ → Sigma ρ → ℝ} {da_s : Sigma ρ → ℝ} {z_s : ℝ → κ → ℝ} {dz_s : κ → ℝ} {t : ℝ}
    (ha : HasDerivAt a_s da_s t) (hz : HasDerivAt z_s dz_s t)
    (hT : ∀ (k : κ) (x y : m),
      HasDerivAt (fun z ↦ T_bar k z x y) (dT_bar k (z_s t k) x y) (z_s t k)) :
    HasDerivAt (fun s ↦ spodLift (spodBasisMatrix T_bar U (z_s s)) (a_s s))
      (spodBasisMatrix T_bar U (z_s t) *ᵥ da_s +
        spodDerivBasisMatrix dT_bar U (z_s t) *ᵥ (spodAmpBlockDiag (a_s t) *ᵥ dz_s)) t := by
  rw [hasDerivAt_pi]; intro x
  have hcoord : (fun s ↦ spodLift (spodBasisMatrix T_bar U (z_s s)) (a_s s) x) =
      fun s ↦ ∑ idx : Sigma ρ, spodBasisMatrix T_bar U (z_s s) x idx * a_s s idx := by
    ext s; simp [spodLift_apply, Matrix.mulVec, dotProduct]
  have hcol : ∀ idx : Sigma ρ,
      HasDerivAt (fun s ↦ spodBasisMatrix T_bar U (z_s s) x idx)
        (spodDerivBasisMatrix dT_bar U (z_s t) x idx * dz_s idx.1) t := fun idx ↦ by
    have hV_comp := (hasFDerivAt_spodBasisMatrix_entry T_bar dT_bar U hT x idx).comp_hasDerivAt t hz
    simpa only [Function.comp_def, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      using hV_comp
  have hsum := HasDerivAt.fun_sum fun idx (_ : idx ∈ Finset.univ) ↦
    (hcol idx).mul (hasDerivAt_pi.mp ha idx)
  rw [hcoord]
  convert hsum using 1
  simp only [Pi.add_apply]; rw [Matrix.mulVec, Matrix.mulVec]
  simp only [dotProduct, spodAmpBlockDiag_mulVec, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_; ring

/-- Time derivative of `s ↦ spodBasisMatrix T_bar U (z_s s) *ᵥ a₀` for fixed `a₀`. -/
theorem hasDerivAt_spodBasisMatrix_mulVec [Fintype κ] [DecidableEq κ] [∀ k, Fintype (ρ k)]
    (T_bar dT_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ) (a₀ : Sigma ρ → ℝ)
    {z_s : ℝ → κ → ℝ} {dz_s : κ → ℝ} {t : ℝ} (hz : HasDerivAt z_s dz_s t)
    (hT : ∀ (k : κ) (x y : m),
      HasDerivAt (fun z ↦ T_bar k z x y) (dT_bar k (z_s t k) x y) (z_s t k)) :
    HasDerivAt (fun s ↦ spodBasisMatrix T_bar U (z_s s) *ᵥ a₀)
      (spodDerivBasisMatrix dT_bar U (z_s t) *ᵥ (spodAmpBlockDiag a₀ *ᵥ dz_s)) t := by
  simpa only [spodLift_def, Matrix.mulVec_zero, zero_add] using
    hasDerivAt_spodLift T_bar dT_bar U (hasDerivAt_const t a₀) hz hT

/-- Time derivative of `s ↦ spodAmpBlockDiag (a_s s) *ᵥ h` for fixed `h : κ → ℝ`. -/
theorem hasDerivAt_spodAmpBlockDiag_mulVec [Fintype κ] [DecidableEq κ]
    {a_s : ℝ → Sigma ρ → ℝ} {da_s : Sigma ρ → ℝ} {t : ℝ}
    (ha : HasDerivAt a_s da_s t) (h : κ → ℝ) :
    HasDerivAt (fun s ↦ spodAmpBlockDiag (a_s s) *ᵥ h) (spodAmpBlockDiag da_s *ᵥ h) t := by
  rw [hasDerivAt_pi]; intro idx; simp only [spodAmpBlockDiag_mulVec]
  exact (hasDerivAt_pi.mp ha idx).mul_const (h idx.1)

/-- Time derivative of `s ↦ (spodAmpBlockDiag (a_s s))ᵀ *ᵥ w` for fixed `w : Sigma ρ → ℝ`. -/
theorem hasDerivAt_transpose_spodAmpBlockDiag_mulVec [Fintype κ] [DecidableEq κ]
    [∀ k, Fintype (ρ k)] {a_s : ℝ → Sigma ρ → ℝ} {da_s : Sigma ρ → ℝ} {t : ℝ}
    (ha : HasDerivAt a_s da_s t) (w : Sigma ρ → ℝ) :
    HasDerivAt (fun s ↦ (spodAmpBlockDiag (a_s s))ᵀ *ᵥ w)
      ((spodAmpBlockDiag da_s)ᵀ *ᵥ w) t := by
  rw [hasDerivAt_pi]; intro k; simp only [transpose_spodAmpBlockDiag_mulVec]
  exact HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.mp ha ⟨k, i⟩).mul_const (w ⟨k, i⟩)

end DifferentialCalculus

/-! ### 5. Nonlinear sPOD-Galerkin Dynamical System and Variational Projection -/

section SpodGalerkinSystem

variable {m n_c κ : Type*} {ρ : κ → Type*}
  [Fintype m] [Fintype n_c] [Fintype κ] [∀ k, Fintype (ρ k)]

/-- Right-hand side `2 × 2` block state operator `[[A_{1,s}, 0], [D_sᵀ A_{2,s}, 0]]`. -/
@[expose] def spodRhsMatrix [DecidableEq κ] (A : Matrix m m ℝ) (V_s W_s : Matrix m (Sigma ρ) ℝ)
    (a_s : Sigma ρ → ℝ) : Matrix (Sigma ρ ⊕ κ) (Sigma ρ ⊕ κ) ℝ :=
  Matrix.fromBlocks (spodA1 A V_s) 0 ((spodAmpBlockDiag a_s)ᵀ * spodA2 A V_s W_s) 0

theorem spodRhsMatrix_def [DecidableEq κ] (A : Matrix m m ℝ) (V_s W_s : Matrix m (Sigma ρ) ℝ)
    (a_s : Sigma ρ → ℝ) :
    spodRhsMatrix A V_s W_s a_s =
      Matrix.fromBlocks (spodA1 A V_s) 0 ((spodAmpBlockDiag a_s)ᵀ * spodA2 A V_s W_s) 0 := by
  rfl

@[simp, grind =] theorem spodRhsMatrix_toBlocks₁₁ [DecidableEq κ] (A : Matrix m m ℝ)
    (V_s W_s : Matrix m (Sigma ρ) ℝ) (a_s : Sigma ρ → ℝ) :
    (spodRhsMatrix A V_s W_s a_s).toBlocks₁₁ = spodA1 A V_s := by rfl

@[simp, grind =] theorem spodRhsMatrix_toBlocks₁₂ [DecidableEq κ] (A : Matrix m m ℝ)
    (V_s W_s : Matrix m (Sigma ρ) ℝ) (a_s : Sigma ρ → ℝ) :
    (spodRhsMatrix A V_s W_s a_s).toBlocks₁₂ = 0 := by rfl

@[simp, grind =] theorem spodRhsMatrix_toBlocks₂₁ [DecidableEq κ] (A : Matrix m m ℝ)
    (V_s W_s : Matrix m (Sigma ρ) ℝ) (a_s : Sigma ρ → ℝ) :
    (spodRhsMatrix A V_s W_s a_s).toBlocks₂₁ = (spodAmpBlockDiag a_s)ᵀ * spodA2 A V_s W_s := by
  rfl

@[simp, grind =] theorem spodRhsMatrix_toBlocks₂₂ [DecidableEq κ] (A : Matrix m m ℝ)
    (V_s W_s : Matrix m (Sigma ρ) ℝ) (a_s : Sigma ρ → ℝ) :
    (spodRhsMatrix A V_s W_s a_s).toBlocks₂₂ = 0 := by rfl

/-- Pointwise nonlinear sPOD-Galerkin ODE equations for `(a_s, z_s)` and velocities
`(da_s, dz_s)` at control value `u`. -/
@[expose] def IsSpodGalerkinODEAt [DecidableEq κ] (T_bar dT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ) (u : n_c → ℝ)
    (a_s da_s : Sigma ρ → ℝ) (z_s dz_s : κ → ℝ) : Prop :=
  let V := spodBasisMatrix T_bar U z_s
  let W := spodDerivBasisMatrix dT_bar U z_s
  let D := spodAmpBlockDiag a_s
  spodM1 V *ᵥ da_s + (spodN V W * D) *ᵥ dz_s = spodA1 A V *ᵥ a_s + Vᵀ *ᵥ (B *ᵥ u) ∧
    (Dᵀ * (spodN V W)ᵀ) *ᵥ da_s + (Dᵀ * spodM2 W * D) *ᵥ dz_s =
      (Dᵀ * spodA2 A V W) *ᵥ a_s + Dᵀ *ᵥ (Wᵀ *ᵥ (B *ᵥ u))

theorem isSpodGalerkinODEAt_def [DecidableEq κ] (T_bar dT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ) (u : n_c → ℝ)
    (a_s da_s : Sigma ρ → ℝ) (z_s dz_s : κ → ℝ) :
    IsSpodGalerkinODEAt T_bar dT_bar U A B u a_s da_s z_s dz_s =
      (let V := spodBasisMatrix T_bar U z_s
       let W := spodDerivBasisMatrix dT_bar U z_s
       let D := spodAmpBlockDiag a_s
       spodM1 V *ᵥ da_s + (spodN V W * D) *ᵥ dz_s = spodA1 A V *ᵥ a_s + Vᵀ *ᵥ (B *ᵥ u) ∧
         (Dᵀ * (spodN V W)ᵀ) *ᵥ da_s + (Dᵀ * spodM2 W * D) *ᵥ dz_s =
           (Dᵀ * spodA2 A V W) *ᵥ a_s + Dᵀ *ᵥ (Wᵀ *ᵥ (B *ᵥ u))) := by rfl

theorem isSpodGalerkinODEAt_iff [DecidableEq κ]
    (T_bar dT_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ) (A : Matrix m m ℝ)
    (B : Matrix m n_c ℝ) (u : n_c → ℝ) (a_s da_s : Sigma ρ → ℝ) (z_s dz_s : κ → ℝ) :
    IsSpodGalerkinODEAt T_bar dT_bar U A B u a_s da_s z_s dz_s ↔
      spodM1 (spodBasisMatrix T_bar U z_s) *ᵥ da_s +
          (spodN (spodBasisMatrix T_bar U z_s) (spodDerivBasisMatrix dT_bar U z_s) *
            spodAmpBlockDiag a_s) *ᵥ dz_s =
          spodA1 A (spodBasisMatrix T_bar U z_s) *ᵥ a_s +
            (spodBasisMatrix T_bar U z_s)ᵀ *ᵥ (B *ᵥ u) ∧
        ((spodAmpBlockDiag a_s)ᵀ *
          (spodN (spodBasisMatrix T_bar U z_s) (spodDerivBasisMatrix dT_bar U z_s))ᵀ) *ᵥ da_s +
          ((spodAmpBlockDiag a_s)ᵀ * spodM2 (spodDerivBasisMatrix dT_bar U z_s) *
            spodAmpBlockDiag a_s) *ᵥ dz_s =
          ((spodAmpBlockDiag a_s)ᵀ *
            spodA2 A (spodBasisMatrix T_bar U z_s) (spodDerivBasisMatrix dT_bar U z_s)) *ᵥ a_s +
            (spodAmpBlockDiag a_s)ᵀ *ᵥ ((spodDerivBasisMatrix dT_bar U z_s)ᵀ *ᵥ (B *ᵥ u)) := by
  exact Iff.rfl

/-- Equivalence between `IsSpodGalerkinODEAt` and the bundled `2 × 2` block-matrix equation. -/
theorem isSpodGalerkinODEAt_iff_fromBlocks [DecidableEq κ] (T_bar dT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ) (u : n_c → ℝ)
    (a_s da_s : Sigma ρ → ℝ) (z_s dz_s : κ → ℝ) :
    IsSpodGalerkinODEAt T_bar dT_bar U A B u a_s da_s z_s dz_s ↔
      spodMassMatrix (spodBasisMatrix T_bar U z_s) (spodDerivBasisMatrix dT_bar U z_s) a_s *ᵥ
          Sum.elim da_s dz_s =
        spodRhsMatrix A (spodBasisMatrix T_bar U z_s) (spodDerivBasisMatrix dT_bar U z_s) a_s *ᵥ
            Sum.elim a_s z_s +
          Sum.elim ((spodBasisMatrix T_bar U z_s)ᵀ *ᵥ (B *ᵥ u))
            ((spodAmpBlockDiag a_s)ᵀ *ᵥ ((spodDerivBasisMatrix dT_bar U z_s)ᵀ *ᵥ (B *ᵥ u))) := by
  rw [isSpodGalerkinODEAt_iff, spodMassMatrix_def, spodRhsMatrix_def,
    Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec]
  have h1 : (Sum.elim da_s dz_s) ∘ Sum.inl = da_s := rfl
  have h2 : (Sum.elim da_s dz_s) ∘ Sum.inr = dz_s := rfl
  have h3 : (Sum.elim a_s z_s) ∘ Sum.inl = a_s := rfl
  rw [h1, h2, h3]; simp only [Matrix.zero_mulVec, add_zero]
  rw [show Sum.elim (spodA1 A (spodBasisMatrix T_bar U z_s) *ᵥ a_s)
      (((spodAmpBlockDiag a_s)ᵀ *
        spodA2 A (spodBasisMatrix T_bar U z_s) (spodDerivBasisMatrix dT_bar U z_s)) *ᵥ a_s) +
      Sum.elim ((spodBasisMatrix T_bar U z_s)ᵀ *ᵥ (B *ᵥ u))
        ((spodAmpBlockDiag a_s)ᵀ *ᵥ ((spodDerivBasisMatrix dT_bar U z_s)ᵀ *ᵥ (B *ᵥ u))) =
      Sum.elim (spodA1 A (spodBasisMatrix T_bar U z_s) *ᵥ a_s +
          (spodBasisMatrix T_bar U z_s)ᵀ *ᵥ (B *ᵥ u))
        (((spodAmpBlockDiag a_s)ᵀ *
          spodA2 A (spodBasisMatrix T_bar U z_s) (spodDerivBasisMatrix dT_bar U z_s)) *ᵥ a_s +
          (spodAmpBlockDiag a_s)ᵀ *ᵥ ((spodDerivBasisMatrix dT_bar U z_s)ᵀ *ᵥ (B *ᵥ u))) by
    ext (_ | _) <;> rfl]
  exact ⟨fun ⟨ha, hb⟩ ↦ by rw [ha, hb],
    fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun k ↦ congrFun h (Sum.inr k)⟩⟩

/-- Initial condition for the sPOD-Galerkin system: `M_{1,s}(z_init) a₀ = V_s(z_init)ᵀ q₀`
together with `z_init = z₀`. -/
@[expose] def IsSpodGalerkinInit (T_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ)
    (q₀ : m → ℝ) (z₀ : κ → ℝ) (a₀ : Sigma ρ → ℝ) (z_init : κ → ℝ) : Prop :=
  spodM1 (spodBasisMatrix T_bar U z_init) *ᵥ a₀ =
      (spodBasisMatrix T_bar U z_init)ᵀ *ᵥ q₀ ∧ z_init = z₀

theorem isSpodGalerkinInit_def (T_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ)
    (q₀ : m → ℝ) (z₀ : κ → ℝ) (a₀ : Sigma ρ → ℝ) (z_init : κ → ℝ) :
    IsSpodGalerkinInit T_bar U q₀ z₀ a₀ z_init =
      (spodM1 (spodBasisMatrix T_bar U z_init) *ᵥ a₀ =
        (spodBasisMatrix T_bar U z_init)ᵀ *ᵥ q₀ ∧ z_init = z₀) := by rfl

theorem isSpodGalerkinInit_iff (T_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) (q₀ : m → ℝ) (z₀ : κ → ℝ) (a₀ : Sigma ρ → ℝ) (z_init : κ → ℝ) :
    IsSpodGalerkinInit T_bar U q₀ z₀ a₀ z_init ↔
      spodM1 (spodBasisMatrix T_bar U z_init) *ᵥ a₀ =
        (spodBasisMatrix T_bar U z_init)ᵀ *ᵥ q₀ ∧ z_init = z₀ := by exact Iff.rfl

/-- Trajectory solution predicate for the nonlinear sPOD-Galerkin IVP on `[0, t_f]`. -/
@[expose] def IsSpodGalerkinSol [DecidableEq κ] (T_bar dT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ) (q₀ : m → ℝ)
    (z₀ : κ → ℝ) (u : ℝ → n_c → ℝ) (t_f : ℝ) (a_s : ℝ → Sigma ρ → ℝ) (z_s : ℝ → κ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 t_f,
      DifferentiableAt ℝ a_s t ∧ DifferentiableAt ℝ z_s t ∧
        IsSpodGalerkinODEAt T_bar dT_bar U A B (u t) (a_s t) (deriv a_s t) (z_s t)
          (deriv z_s t)) ∧ IsSpodGalerkinInit T_bar U q₀ z₀ (a_s 0) (z_s 0)

theorem isSpodGalerkinSol_def [DecidableEq κ] (T_bar dT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ) (q₀ : m → ℝ)
    (z₀ : κ → ℝ) (u : ℝ → n_c → ℝ) (t_f : ℝ) (a_s : ℝ → Sigma ρ → ℝ) (z_s : ℝ → κ → ℝ) :
    IsSpodGalerkinSol T_bar dT_bar U A B q₀ z₀ u t_f a_s z_s =
      ((∀ t ∈ Set.Icc 0 t_f,
          DifferentiableAt ℝ a_s t ∧ DifferentiableAt ℝ z_s t ∧
            IsSpodGalerkinODEAt T_bar dT_bar U A B (u t) (a_s t) (deriv a_s t) (z_s t)
              (deriv z_s t)) ∧ IsSpodGalerkinInit T_bar U q₀ z₀ (a_s 0) (z_s 0)) := by rfl

theorem isSpodGalerkinSol_iff [DecidableEq κ]
    (T_bar dT_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ) (A : Matrix m m ℝ)
    (B : Matrix m n_c ℝ) (q₀ : m → ℝ) (z₀ : κ → ℝ) (u : ℝ → n_c → ℝ) (t_f : ℝ)
    (a_s : ℝ → Sigma ρ → ℝ) (z_s : ℝ → κ → ℝ) :
    IsSpodGalerkinSol T_bar dT_bar U A B q₀ z₀ u t_f a_s z_s ↔
      (∀ t ∈ Set.Icc 0 t_f,
          DifferentiableAt ℝ a_s t ∧ DifferentiableAt ℝ z_s t ∧
            IsSpodGalerkinODEAt T_bar dT_bar U A B (u t) (a_s t) (deriv a_s t) (z_s t)
              (deriv z_s t)) ∧ IsSpodGalerkinInit T_bar U q₀ z₀ (a_s 0) (z_s 0) := by
  exact Iff.rfl

/-- Constructor for `IsSpodGalerkinSol` from explicit `HasDerivAt` certificates `da_s, dz_s`. -/
theorem isSpodGalerkinSol_of_hasDerivAt [DecidableEq κ] {T_bar dT_bar : κ → ℝ → Matrix m m ℝ}
    {U : ∀ k, Matrix m (ρ k) ℝ} {A : Matrix m m ℝ} {B : Matrix m n_c ℝ} {q₀ : m → ℝ}
    {z₀ : κ → ℝ} {u : ℝ → n_c → ℝ} {t_f : ℝ} {a_s : ℝ → Sigma ρ → ℝ} {z_s : ℝ → κ → ℝ}
    (da_s : ℝ → Sigma ρ → ℝ) (dz_s : ℝ → κ → ℝ)
    (ha : ∀ t ∈ Set.Icc 0 t_f, HasDerivAt a_s (da_s t) t)
    (hz : ∀ t ∈ Set.Icc 0 t_f, HasDerivAt z_s (dz_s t) t)
    (hode : ∀ t ∈ Set.Icc 0 t_f,
      IsSpodGalerkinODEAt T_bar dT_bar U A B (u t) (a_s t) (da_s t) (z_s t) (dz_s t))
    (hinit : IsSpodGalerkinInit T_bar U q₀ z₀ (a_s 0) (z_s 0)) :
    IsSpodGalerkinSol T_bar dT_bar U A B q₀ z₀ u t_f a_s z_s := by
  refine ⟨fun t ht ↦ ?_, hinit⟩
  have hat := ha t ht; have hzt := hz t ht
  refine ⟨hat.differentiableAt, hzt.differentiableAt, ?_⟩
  rw [hat.deriv, hzt.deriv]; exact hode t ht

/-- Lifted trajectory time derivative along any solution of `IsSpodGalerkinSol`. -/
theorem IsSpodGalerkinSol.hasDerivAt_lift [DecidableEq κ]
    {T_bar dT_bar : κ → ℝ → Matrix m m ℝ} {U : ∀ k, Matrix m (ρ k) ℝ} {A : Matrix m m ℝ}
    {B : Matrix m n_c ℝ} {q₀ : m → ℝ} {z₀ : κ → ℝ} {u : ℝ → n_c → ℝ} {t_f : ℝ}
    {a_s : ℝ → Sigma ρ → ℝ} {z_s : ℝ → κ → ℝ}
    (hsol : IsSpodGalerkinSol T_bar dT_bar U A B q₀ z₀ u t_f a_s z_s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 t_f)
    (hT : ∀ (k : κ) (x y : m),
      HasDerivAt (fun z ↦ T_bar k z x y) (dT_bar k (z_s t k) x y) (z_s t k)) :
    HasDerivAt (fun s ↦ spodLift (spodBasisMatrix T_bar U (z_s s)) (a_s s))
      (spodBasisMatrix T_bar U (z_s t) *ᵥ deriv a_s t +
        spodDerivBasisMatrix dT_bar U (z_s t) *ᵥ (spodAmpBlockDiag (a_s t) *ᵥ deriv z_s t)) t := by
  obtain ⟨ha, hz, _⟩ := hsol.1 t ht
  exact hasDerivAt_spodLift T_bar dT_bar U ha.hasDerivAt hz.hasDerivAt hT

/-- Full-order state residual
`R = (V_s *ᵥ da_s + W_s *ᵥ (D_s(a_s) *ᵥ dz_s)) - A *ᵥ (V_s *ᵥ a_s) - B *ᵥ u`. -/
@[expose] def spodResidual [DecidableEq κ] (V_s W_s : Matrix m (Sigma ρ) ℝ) (A : Matrix m m ℝ)
    (B : Matrix m n_c ℝ) (u : n_c → ℝ) (a_s da_s : Sigma ρ → ℝ) (dz_s : κ → ℝ) : m → ℝ :=
  (V_s *ᵥ da_s + W_s *ᵥ (spodAmpBlockDiag a_s *ᵥ dz_s)) - A *ᵥ (V_s *ᵥ a_s) - B *ᵥ u

theorem spodResidual_def [DecidableEq κ] (V_s W_s : Matrix m (Sigma ρ) ℝ) (A : Matrix m m ℝ)
    (B : Matrix m n_c ℝ) (u : n_c → ℝ) (a_s da_s : Sigma ρ → ℝ) (dz_s : κ → ℝ) :
    spodResidual V_s W_s A B u a_s da_s dz_s =
      (V_s *ᵥ da_s + W_s *ᵥ (spodAmpBlockDiag a_s *ᵥ dz_s)) - A *ᵥ (V_s *ᵥ a_s) - B *ᵥ u := by
  rfl

theorem spodResidual_apply [DecidableEq κ] (V_s W_s : Matrix m (Sigma ρ) ℝ) (A : Matrix m m ℝ)
    (B : Matrix m n_c ℝ) (u : n_c → ℝ) (a_s da_s : Sigma ρ → ℝ) (dz_s : κ → ℝ) (x : m) :
    spodResidual V_s W_s A B u a_s da_s dz_s x =
      (V_s *ᵥ da_s + W_s *ᵥ (spodAmpBlockDiag a_s *ᵥ dz_s)) x - (A *ᵥ (V_s *ᵥ a_s)) x -
        (B *ᵥ u) x := by rfl

private lemma spodResidual_transpose_mulVec_left [DecidableEq κ]
    (V_s W_s : Matrix m (Sigma ρ) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ) (u : n_c → ℝ)
    (a_s da_s : Sigma ρ → ℝ) (dz_s : κ → ℝ) :
    V_sᵀ *ᵥ spodResidual V_s W_s A B u a_s da_s dz_s =
      (spodM1 V_s *ᵥ da_s + (spodN V_s W_s * spodAmpBlockDiag a_s) *ᵥ dz_s) -
        (spodA1 A V_s *ᵥ a_s + V_sᵀ *ᵥ (B *ᵥ u)) := by
  simp only [spodResidual_def, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    spodM1_def, spodN_def, spodA1_def, Matrix.mul_assoc]; abel

private lemma spodResidual_transpose_mulVec_right [DecidableEq κ]
    (V_s W_s : Matrix m (Sigma ρ) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ) (u : n_c → ℝ)
    (a_s da_s : Sigma ρ → ℝ) (dz_s : κ → ℝ) :
    (W_s * spodAmpBlockDiag a_s)ᵀ *ᵥ spodResidual V_s W_s A B u a_s da_s dz_s =
      (((spodAmpBlockDiag a_s)ᵀ * (spodN V_s W_s)ᵀ) *ᵥ da_s +
        ((spodAmpBlockDiag a_s)ᵀ * spodM2 W_s * spodAmpBlockDiag a_s) *ᵥ dz_s) -
        (((spodAmpBlockDiag a_s)ᵀ * spodA2 A V_s W_s) *ᵥ a_s +
          (spodAmpBlockDiag a_s)ᵀ *ᵥ (W_sᵀ *ᵥ (B *ᵥ u))) := by
  simp only [spodResidual_def, Matrix.transpose_mul, Matrix.mulVec_sub, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, spodN_def, spodM2_def, spodA2_def, Matrix.transpose_transpose,
    Matrix.mul_assoc]; abel

/-- **Variational Galerkin projection equivalence (componentwise)**. -/
theorem isSpodGalerkinODEAt_iff_residual_orthogonal [DecidableEq κ]
    (T_bar dT_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ) (A : Matrix m m ℝ)
    (B : Matrix m n_c ℝ) (u : n_c → ℝ) (a_s da_s : Sigma ρ → ℝ) (z_s dz_s : κ → ℝ) :
    IsSpodGalerkinODEAt T_bar dT_bar U A B u a_s da_s z_s dz_s ↔
      (spodBasisMatrix T_bar U z_s)ᵀ *ᵥ
          spodResidual (spodBasisMatrix T_bar U z_s) (spodDerivBasisMatrix dT_bar U z_s)
            A B u a_s da_s dz_s = 0 ∧
        (spodDerivBasisMatrix dT_bar U z_s * spodAmpBlockDiag a_s)ᵀ *ᵥ
          spodResidual (spodBasisMatrix T_bar U z_s) (spodDerivBasisMatrix dT_bar U z_s)
            A B u a_s da_s dz_s = 0 := by
  rw [isSpodGalerkinODEAt_iff, spodResidual_transpose_mulVec_left,
    spodResidual_transpose_mulVec_right, sub_eq_zero, sub_eq_zero]

/-- **Variational Galerkin projection equivalence (Jacobian)**: `Jᵀ *ᵥ R = 0`. -/
theorem isSpodGalerkinODEAt_iff_jacobian_transpose_mulVec_residual [DecidableEq κ]
    (T_bar dT_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ) (A : Matrix m m ℝ)
    (B : Matrix m n_c ℝ) (u : n_c → ℝ) (a_s da_s : Sigma ρ → ℝ) (z_s dz_s : κ → ℝ) :
    IsSpodGalerkinODEAt T_bar dT_bar U A B u a_s da_s z_s dz_s ↔
      (spodJacobian (spodBasisMatrix T_bar U z_s) (spodDerivBasisMatrix dT_bar U z_s) a_s)ᵀ *ᵥ
        spodResidual (spodBasisMatrix T_bar U z_s) (spodDerivBasisMatrix dT_bar U z_s)
          A B u a_s da_s dz_s = 0 := by
  rw [isSpodGalerkinODEAt_iff_residual_orthogonal, spodJacobian_def, Matrix.transpose_fromCols,
    Matrix.fromRows_mulVec]
  exact ⟨fun ⟨h1, h2⟩ ↦ by rw [h1, h2]; ext (_ | _) <;> rfl,
    fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun k ↦ congrFun h (Sum.inr k)⟩⟩

/-- **Variational Galerkin projection equivalence (dot-product tangent space)**. -/
theorem isSpodGalerkinODEAt_iff_forall_dotProduct_residual [DecidableEq κ]
    (T_bar dT_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ) (A : Matrix m m ℝ)
    (B : Matrix m n_c ℝ) (u : n_c → ℝ) (a_s da_s : Sigma ρ → ℝ) (z_s dz_s : κ → ℝ) :
    IsSpodGalerkinODEAt T_bar dT_bar U A B u a_s da_s z_s dz_s ↔
      ∀ (h_a : Sigma ρ → ℝ) (h_z : κ → ℝ),
        dotProduct (spodBasisMatrix T_bar U z_s *ᵥ h_a +
            (spodDerivBasisMatrix dT_bar U z_s * spodAmpBlockDiag a_s) *ᵥ h_z)
          (spodResidual (spodBasisMatrix T_bar U z_s) (spodDerivBasisMatrix dT_bar U z_s)
            A B u a_s da_s dz_s) = 0 := by
  classical
  rw [isSpodGalerkinODEAt_iff_jacobian_transpose_mulVec_residual]
  constructor
  · intro h h_a h_z
    have heq : spodBasisMatrix T_bar U z_s *ᵥ h_a +
          (spodDerivBasisMatrix dT_bar U z_s * spodAmpBlockDiag a_s) *ᵥ h_z =
        spodJacobian (spodBasisMatrix T_bar U z_s) (spodDerivBasisMatrix dT_bar U z_s) a_s *ᵥ
          Sum.elim h_a h_z := (spodJacobian_mulVec_elim _ _ a_s h_a h_z).symm
    rw [heq, dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec, h, dotProduct_zero]
  · intro h; ext s
    have hs := h (fun i ↦ if Sum.inl i = s then 1 else 0) (fun k ↦ if Sum.inr k = s then 1 else 0)
    have heq :
        spodJacobian (spodBasisMatrix T_bar U z_s) (spodDerivBasisMatrix dT_bar U z_s) a_s *ᵥ
            Pi.single s (1 : ℝ) =
          spodBasisMatrix T_bar U z_s *ᵥ (fun i ↦ if Sum.inl i = s then 1 else 0) +
            (spodDerivBasisMatrix dT_bar U z_s * spodAmpBlockDiag a_s) *ᵥ
              (fun k ↦ if Sum.inr k = s then 1 else 0) := by
      rw [← spodJacobian_mulVec_elim]; congr 1
      ext (i | k) <;> simp [Pi.single_apply, eq_comm]
    rw [← heq, dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec] at hs
    simpa [Pi.single_apply] using hs

/-- **Variational Galerkin projection equivalence (`EuclideanSpace ℝ m` inner product)**. -/
theorem isSpodGalerkinODEAt_iff_forall_inner_residual [DecidableEq κ]
    (T_bar dT_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ) (A : Matrix m m ℝ)
    (B : Matrix m n_c ℝ) (u : n_c → ℝ) (a_s da_s : Sigma ρ → ℝ) (z_s dz_s : κ → ℝ) :
    IsSpodGalerkinODEAt T_bar dT_bar U A B u a_s da_s z_s dz_s ↔
      ∀ (h_a : Sigma ρ → ℝ) (h_z : κ → ℝ),
        @inner ℝ (EuclideanSpace ℝ m) _
          (WithLp.toLp 2 (spodBasisMatrix T_bar U z_s *ᵥ h_a +
            (spodDerivBasisMatrix dT_bar U z_s * spodAmpBlockDiag a_s) *ᵥ h_z))
          (WithLp.toLp 2 (spodResidual (spodBasisMatrix T_bar U z_s)
            (spodDerivBasisMatrix dT_bar U z_s) A B u a_s da_s dz_s)) = 0 := by
  rw [isSpodGalerkinODEAt_iff_forall_dotProduct_residual]
  refine forall₂_congr fun h_a h_z ↦ ?_
  have hinner :
      @inner ℝ (EuclideanSpace ℝ m) _
        (WithLp.toLp 2 (spodBasisMatrix T_bar U z_s *ᵥ h_a +
          (spodDerivBasisMatrix dT_bar U z_s * spodAmpBlockDiag a_s) *ᵥ h_z))
        (WithLp.toLp 2 (spodResidual (spodBasisMatrix T_bar U z_s)
          (spodDerivBasisMatrix dT_bar U z_s) A B u a_s da_s dz_s)) =
      dotProduct (spodBasisMatrix T_bar U z_s *ᵥ h_a +
        (spodDerivBasisMatrix dT_bar U z_s * spodAmpBlockDiag a_s) *ᵥ h_z)
        (spodResidual (spodBasisMatrix T_bar U z_s)
          (spodDerivBasisMatrix dT_bar U z_s) A B u a_s da_s dz_s) := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [hinner]

/-- **Trajectory variational Galerkin theorem**: along differentiable curves `(a_s, z_s)` and
differentiable `T_bar`, `IsSpodGalerkinODEAt` at time `t` holds iff the true lifted-state FOM
residual is orthogonal to `V_s(z_s t)` and `W_s(z_s t) D_s(a_s t)`. -/
theorem isSpodGalerkinODEAt_iff_deriv_residual_orthogonal [DecidableEq κ]
    (T_bar dT_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ) (A : Matrix m m ℝ)
    (B : Matrix m n_c ℝ) (u : n_c → ℝ) {a_s : ℝ → Sigma ρ → ℝ} {z_s : ℝ → κ → ℝ} {t : ℝ}
    (ha : DifferentiableAt ℝ a_s t) (hz : DifferentiableAt ℝ z_s t)
    (hT : ∀ (k : κ) (x y : m),
      HasDerivAt (fun z ↦ T_bar k z x y) (dT_bar k (z_s t k) x y) (z_s t k)) :
    let V := spodBasisMatrix T_bar U (z_s t)
    let W := spodDerivBasisMatrix dT_bar U (z_s t)
    let R := deriv (fun s ↦ spodLift (spodBasisMatrix T_bar U (z_s s)) (a_s s)) t -
      A *ᵥ spodLift V (a_s t) - B *ᵥ u
    IsSpodGalerkinODEAt T_bar dT_bar U A B u (a_s t) (deriv a_s t) (z_s t) (deriv z_s t) ↔
      Vᵀ *ᵥ R = 0 ∧ (W * spodAmpBlockDiag (a_s t))ᵀ *ᵥ R = 0 := by
  intro V W R
  have hderiv :
      deriv (fun s ↦ spodLift (spodBasisMatrix T_bar U (z_s s)) (a_s s)) t =
        V *ᵥ deriv a_s t + W *ᵥ (spodAmpBlockDiag (a_s t) *ᵥ deriv z_s t) :=
    (hasDerivAt_spodLift T_bar dT_bar U ha.hasDerivAt hz.hasDerivAt hT).deriv
  have hR : R = spodResidual V W A B u (a_s t) (deriv a_s t) (deriv z_s t) := by
    dsimp only [R]; rw [hderiv]; simp only [spodResidual_def, spodLift_def]
  rw [hR]
  exact isSpodGalerkinODEAt_iff_residual_orthogonal T_bar dT_bar U A B u (a_s t)
    (deriv a_s t) (z_s t) (deriv z_s t)

/-- **Least-squares characterization of the Gram normal equations**: `spodM1 V *ᵥ a₀ = Vᵀ *ᵥ q₀`
holds iff `a₀` minimizes `‖V *ᵥ a - q₀‖_2^2` over all `a : r → ℝ`. -/
theorem gram_eq_iff_isMin_euclideanSq {r : Type*} [Fintype r] (V : Matrix m r ℝ)
    (q₀ : m → ℝ) (a₀ : r → ℝ) :
    spodM1 V *ᵥ a₀ = Vᵀ *ᵥ q₀ ↔
      ∀ a : r → ℝ,
        ‖(WithLp.toLp 2 (V *ᵥ a₀ - q₀) : EuclideanSpace ℝ m)‖ ^ 2 ≤
          ‖(WithLp.toLp 2 (V *ᵥ a - q₀) : EuclideanSpace ℝ m)‖ ^ 2 := by
  have hnorm : ∀ v : m → ℝ, ‖(WithLp.toLp 2 v : EuclideanSpace ℝ m)‖ ^ 2 = dotProduct v v :=
    fun v ↦ by rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
  simp only [hnorm]
  have hexpand : ∀ h : r → ℝ,
      dotProduct (V *ᵥ (a₀ + h) - q₀) (V *ᵥ (a₀ + h) - q₀) =
        dotProduct (V *ᵥ a₀ - q₀) (V *ᵥ a₀ - q₀) +
          2 * dotProduct (spodM1 V *ᵥ a₀ - Vᵀ *ᵥ q₀) h + dotProduct (V *ᵥ h) (V *ᵥ h) := by
    intro h
    have hsplit : V *ᵥ (a₀ + h) - q₀ = (V *ᵥ a₀ - q₀) + V *ᵥ h := by rw [Matrix.mulVec_add]; abel
    have hcross : dotProduct (V *ᵥ a₀ - q₀) (V *ᵥ h) =
        dotProduct (spodM1 V *ᵥ a₀ - Vᵀ *ᵥ q₀) h := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_sub,
        Matrix.mulVec_mulVec, ← spodM1_def, dotProduct_comm]
    rw [hsplit, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_comm (V *ᵥ h) _, hcross]
    ring
  constructor
  · intro hgram a
    have ha := hexpand (a - a₀)
    rw [add_sub_cancel, hgram, sub_self, zero_dotProduct, mul_zero, add_zero] at ha
    have hnonneg : 0 ≤ dotProduct (V *ᵥ (a - a₀)) (V *ᵥ (a - a₀)) :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    linarith
  · intro hmin; by_contra hne
    set g : r → ℝ := spodM1 V *ᵥ a₀ - Vᵀ *ᵥ q₀
    have hg_ne : g ≠ 0 := sub_ne_zero.mpr hne
    have hgg : 0 < dotProduct g g :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
        fun heq ↦ hg_ne (dotProduct_self_eq_zero.mp heq.symm)
    have hVg : 0 ≤ dotProduct (V *ᵥ g) (V *ᵥ g) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    set t : ℝ := dotProduct g g / (dotProduct (V *ᵥ g) (V *ᵥ g) + 1)
    have ht_pos : 0 < t := div_pos hgg (by linarith)
    have hstep := hmin (a₀ - t • g)
    have hexp := hexpand (-(t • g)); rw [← sub_eq_add_neg] at hexp
    have hdot1 : dotProduct g (-(t • g)) = -(t * dotProduct g g) := by
      rw [dotProduct_neg, dotProduct_smul, smul_eq_mul]
    have hdot2 : dotProduct (V *ᵥ (-(t • g))) (V *ᵥ (-(t • g))) =
        t ^ 2 * dotProduct (V *ᵥ g) (V *ᵥ g) := by
      rw [Matrix.mulVec_neg, Matrix.mulVec_smul, neg_dotProduct, dotProduct_neg, neg_neg,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    rw [hdot1, hdot2] at hexp
    have : 0 ≤ -(2 * (t * dotProduct g g)) + t ^ 2 * dotProduct (V *ᵥ g) (V *ᵥ g) := by linarith
    have hdenom : 0 < dotProduct (V *ᵥ g) (V *ᵥ g) + 1 := by linarith
    have ht_mul : t * (dotProduct (V *ᵥ g) (V *ᵥ g) + 1) = dotProduct g g :=
      div_mul_cancel₀ _ hdenom.ne'
    nlinarith

/-- Variational equivalence for `IsSpodGalerkinInit`: `a₀` satisfies the Gram initial condition
with `z_init = z₀` iff `z_init = z₀` and `a₀` minimizes `‖V_s(z₀) a - q₀‖_2^2`. -/
theorem isSpodGalerkinInit_iff_isMin_initial_error (T_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) (q₀ : m → ℝ) (z₀ : κ → ℝ) (a₀ : Sigma ρ → ℝ) (z_init : κ → ℝ) :
    IsSpodGalerkinInit T_bar U q₀ z₀ a₀ z_init ↔
      z_init = z₀ ∧
        ∀ a : Sigma ρ → ℝ,
          ‖(WithLp.toLp 2 (spodLift (spodBasisMatrix T_bar U z₀) a₀ - q₀) :
              EuclideanSpace ℝ m)‖ ^ 2 ≤
            ‖(WithLp.toLp 2 (spodLift (spodBasisMatrix T_bar U z₀) a - q₀) :
              EuclideanSpace ℝ m)‖ ^ 2 := by
  rw [isSpodGalerkinInit_iff]; simp only [spodLift_def]
  constructor
  · rintro ⟨hg, rfl⟩; exact ⟨rfl, (gram_eq_iff_isMin_euclideanSq _ q₀ a₀).mp hg⟩
  · rintro ⟨rfl, hm⟩; exact ⟨(gram_eq_iff_isMin_euclideanSq _ q₀ a₀).mpr hm, rfl⟩

end SpodGalerkinSystem

/-! ### 6. Single-Frame Orthonormality vs. Multi-Frame Non-Orthonormality and Dynamical Witness -/

section SingleVsMultiFrame

variable {m κ : Type*} {ρ : κ → Type*}

/-- **Single-frame (`K = 1`) unit Gram matrix**: when `[Subsingleton κ]`, an isometric shift
`(T_bar k (z_s k))ᵀ * T_bar k (z_s k) = 1` and orthonormal basis `(U k)ᵀ * U k = 1` make
`spodM1 (V_s z_s) = 1`. -/
theorem spodM1_eq_one_of_subsingleton [Fintype m] [DecidableEq m] [Subsingleton κ]
    [DecidableEq κ] [∀ k, DecidableEq (ρ k)] (T_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) (z_s : κ → ℝ)
    (hT : ∀ k, (T_bar k (z_s k))ᵀ * T_bar k (z_s k) = 1)
    (hU : ∀ k, (U k)ᵀ * U k = 1) :
    spodM1 (spodBasisMatrix T_bar U z_s) = 1 := by
  ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
  have hk : k₁ = k₂ := Subsingleton.elim k₁ k₂; subst hk
  have hgram : ((T_bar k₁ (z_s k₁) * U k₁)ᵀ * (T_bar k₁ (z_s k₁) * U k₁)) = 1 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (T_bar k₁ (z_s k₁))ᵀ,
      hT k₁, Matrix.one_mul, hU k₁]
  have hent := congrFun (congrFun hgram i₁) i₂
  simp only [spodM1_apply, spodBasisMatrix_eq_mul, ← Matrix.transpose_apply _ i₁,
    ← Matrix.mul_apply, hent, Matrix.one_apply, Sigma.mk.injEq, heq_eq_eq, true_and]

/-- Under `[Subsingleton κ]`, isometric `T_bar`, and orthonormal `U`, the Gram initial condition
collapses identically to `a₀ = (V_s z₀)ᵀ *ᵥ q₀ ∧ z_init = z₀`. -/
theorem isSpodGalerkinInit_iff_eq_transpose_mulVec_of_subsingleton [Fintype m] [DecidableEq m]
    [Fintype κ] [Subsingleton κ] [∀ k, Fintype (ρ k)] [∀ k, DecidableEq (ρ k)]
    (T_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ) (q₀ : m → ℝ) (z₀ : κ → ℝ)
    (a₀ : Sigma ρ → ℝ) (z_init : κ → ℝ)
    (hT : ∀ k, (T_bar k (z₀ k))ᵀ * T_bar k (z₀ k) = 1)
    (hU : ∀ k, (U k)ᵀ * U k = 1) :
    IsSpodGalerkinInit T_bar U q₀ z₀ a₀ z_init ↔
      a₀ = (spodBasisMatrix T_bar U z₀)ᵀ *ᵥ q₀ ∧ z_init = z₀ := by
  classical
  rw [isSpodGalerkinInit_iff]
  constructor
  · rintro ⟨hgram, rfl⟩
    rw [spodM1_eq_one_of_subsingleton T_bar U z_init hT hU, Matrix.one_mulVec] at hgram
    exact ⟨hgram, rfl⟩
  · rintro ⟨ha, rfl⟩
    rw [spodM1_eq_one_of_subsingleton T_bar U z_init hT hU, Matrix.one_mulVec]
    exact ⟨ha, rfl⟩

/-- Identity shift operator for the `2`-frame non-orthonormality witness (`T_bar k z = I₂`). -/
@[expose] def spodTwoFrameT (_ : Fin 2) (_ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := 1

theorem spodTwoFrameT_apply (k : Fin 2) (z : ℝ) : spodTwoFrameT k z = 1 := by rfl

/-- Per-frame orthonormal mode bases `U⁰ = [1, 0]ᵀ` and `U¹ = [3/5, 4/5]ᵀ` for the `2`-frame
non-orthonormality witness. -/
@[expose] noncomputable def spodTwoFrameU (k : Fin 2) : Matrix (Fin 2) (Fin 1) ℝ :=
  if k = 0 then Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  else Matrix.of fun i _ ↦ if i = 0 then (3 : ℝ) / 5 else 4 / 5

@[simp, grind =]
theorem spodTwoFrameU_zero (i : Fin 2) (j : Fin 1) :
    spodTwoFrameU 0 i j = if i = 0 then 1 else 0 := by simp [spodTwoFrameU]

@[simp, grind =]
theorem spodTwoFrameU_one (i : Fin 2) (j : Fin 1) :
    spodTwoFrameU 1 i j = if i = 0 then (3 : ℝ) / 5 else 4 / 5 := by simp [spodTwoFrameU]

/-- **Multi-frame (`K = 2`) Gram initial condition witness**: with isometric shifts `spodTwoFrameT`
and individually orthonormal frame bases `spodTwoFrameU 0`, `spodTwoFrameU 1`, the combined basis
`V₀ = V_s(z₀)` satisfies `M_{1,s} ≠ 1` yet `PosDef M_{1,s}` and `IsUnit M_{1,s}`, and for
`q₀ = ![1, 0]` the unique Gram solution `a₀` satisfies `V₀ *ᵥ a₀ = q₀` while `V₀ᵀ *ᵥ q₀ ≠ a₀`. -/
theorem two_frame_gram_non_orthonormal_witness (z₀ : Fin 2 → ℝ) :
    let V₀ := spodBasisMatrix spodTwoFrameT spodTwoFrameU z₀
    let q₀ : Fin 2 → ℝ := ![1, 0]
    let a₀ : Sigma (fun _ : Fin 2 ↦ Fin 1) → ℝ := fun idx ↦ if idx.1 = 0 then 1 else 0
    (∀ k z, (spodTwoFrameT k z)ᵀ * spodTwoFrameT k z = 1) ∧
      (∀ k, (spodTwoFrameU k)ᵀ * spodTwoFrameU k = 1) ∧
      spodM1 V₀ ≠ 1 ∧ (spodM1 V₀).PosDef ∧ IsUnit (spodM1 V₀) ∧
      IsSpodGalerkinInit spodTwoFrameT spodTwoFrameU q₀ z₀ a₀ z₀ ∧
      (∀ a, IsSpodGalerkinInit spodTwoFrameT spodTwoFrameU q₀ z₀ a z₀ → a = a₀) ∧
      V₀ *ᵥ a₀ = q₀ ∧ V₀ᵀ *ᵥ q₀ ≠ a₀ := by
  intro V₀ q₀ a₀
  have hT : ∀ k z, (spodTwoFrameT k z)ᵀ * spodTwoFrameT k z = 1 :=
    fun k z ↦ by simp [spodTwoFrameT_apply]
  have hU : ∀ k, (spodTwoFrameU k)ᵀ * spodTwoFrameU k = 1 := fun k ↦ by
    fin_cases k
    · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
    · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]; norm_num
  have hM_ne : spodM1 V₀ ≠ 1 := fun h ↦ by
    have h01 := congrFun (congrFun h ⟨0, 0⟩) ⟨1, 0⟩
    simp only [V₀, spodM1_apply, spodBasisMatrix_apply, spodTwoFrameT_apply, Matrix.one_mulVec,
      Fin.sum_univ_two, spodTwoFrameU_zero, spodTwoFrameU_one, Matrix.one_apply] at h01
    norm_num at h01
  have hV_inj : Function.Injective V₀.mulVec := fun x y hxy ↦ by
    have h0 := congrFun hxy 0; have h1 := congrFun hxy 1
    simp only [V₀, Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, spodBasisMatrix_apply,
      spodTwoFrameT_apply, spodTwoFrameU_zero, spodTwoFrameU_one, Fin.isValue] at h0 h1
    norm_num at h0 h1
    have hx1 : x ⟨1, 0⟩ = y ⟨1, 0⟩ := h1
    have hx0 : x ⟨0, 0⟩ = y ⟨0, 0⟩ := by linarith
    ext ⟨k, i⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    fin_cases k
    · exact hx0
    · exact hx1
  have hPD : (spodM1 V₀).PosDef := (spodM1_posDef_iff_mulVec_injective V₀).mpr hV_inj
  have hVa : V₀ *ᵥ a₀ = q₀ := by
    ext x; fin_cases x <;>
      simp [V₀, a₀, q₀, Matrix.mulVec, dotProduct, Fintype.sum_sigma, spodBasisMatrix_apply,
        spodTwoFrameT_apply]
  have hInit : IsSpodGalerkinInit spodTwoFrameT spodTwoFrameU q₀ z₀ a₀ z₀ := by
    rw [isSpodGalerkinInit_iff]; refine ⟨?_, rfl⟩
    rw [spodM1_def, ← Matrix.mulVec_mulVec, hVa]
  have hVt_ne : V₀ᵀ *ᵥ q₀ ≠ a₀ := fun h ↦ by
    have h1 := congrFun h ⟨1, 0⟩
    simp only [V₀, q₀, a₀, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      spodBasisMatrix_apply, spodTwoFrameT_apply, spodTwoFrameU_one, Fin.sum_univ_two] at h1
    norm_num at h1
  exact ⟨hT, hU, hM_ne, hPD, hPD.isUnit, hInit,
    fun a ha ↦ hPD.mulVec_injective (ha.1.trans hInit.1.symm), hVa, hVt_ne⟩

/-- **Concrete dynamical non-vacuity witness**: a 1-frame planar rotation sPOD-Galerkin trajectory
with `T_bar 0 z = [[cos z, -sin z], [sin z, cos z]]`, `a_s t _ = 1`, and moving shift `z_s t _ = t`
solves `IsSpodGalerkinSol` on `[0, t_f]` with `spodMassMatrix = 1` (`PosDef`) and zero residual. -/
theorem rotation_oneFrame_isSpodGalerkinSol_witness (t_f : ℝ) :
    let T_rot : Fin 1 → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ z ↦
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then Real.cos z else if i = 0 ∧ j = 1 then -Real.sin z
        else if i = 1 ∧ j = 0 then Real.sin z else Real.cos z
    let dT_rot : Fin 1 → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ z ↦
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then -Real.sin z else if i = 0 ∧ j = 1 then -Real.cos z
        else if i = 1 ∧ j = 0 then Real.cos z else -Real.sin z
    let U : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 1) ℝ :=
      fun _ ↦ Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
    let B : Matrix (Fin 2) (Fin 1) ℝ := 0
    let q₀ : Fin 2 → ℝ := ![1, 0]
    let z₀ : Fin 1 → ℝ := fun _ ↦ 0
    let a_s : ℝ → Sigma (fun _ : Fin 1 ↦ Fin 1) → ℝ := fun _ _ ↦ 1
    let z_s : ℝ → Fin 1 → ℝ := fun t _ ↦ t
    IsSpodGalerkinSol T_rot dT_rot U A B q₀ z₀ (fun _ _ ↦ 0) t_f a_s z_s ∧
      (∀ t, (spodMassMatrix (spodBasisMatrix T_rot U (z_s t))
        (spodDerivBasisMatrix dT_rot U (z_s t)) (a_s t)).PosDef) ∧
      (∀ t, spodResidual (spodBasisMatrix T_rot U (z_s t))
        (spodDerivBasisMatrix dT_rot U (z_s t)) A B (fun _ ↦ 0) (a_s t) 0 (fun _ ↦ 1) = 0) := by
  intro T_rot dT_rot U A B q₀ z₀ a_s z_s
  have hR_zero : ∀ t, spodResidual (spodBasisMatrix T_rot U (z_s t))
      (spodDerivBasisMatrix dT_rot U (z_s t)) A B (fun _ ↦ 0) (a_s t) 0 (fun _ ↦ 1) = 0 := by
    intro t; ext x
    fin_cases x <;>
      simp [spodResidual_apply, spodBasisMatrix_apply, spodDerivBasisMatrix_apply,
        spodAmpBlockDiag_apply, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fintype.sum_sigma,
        T_rot, dT_rot, U, A, B, a_s, z_s]
  have hode : ∀ t ∈ Set.Icc 0 t_f,
      IsSpodGalerkinODEAt T_rot dT_rot U A B (fun _ ↦ 0) (a_s t) 0 (z_s t) (fun _ ↦ 1) := by
    intro t _; rw [isSpodGalerkinODEAt_iff_residual_orthogonal]; simp [hR_zero t]
  have hinit : IsSpodGalerkinInit T_rot U q₀ z₀ (a_s 0) (z_s 0) := by
    rw [isSpodGalerkinInit_iff]
    refine ⟨?_, by ext _; simp [z_s, z₀]⟩
    ext ⟨k, i⟩; fin_cases k; fin_cases i
    simp [spodM1_apply, spodBasisMatrix_apply, Matrix.mulVec, dotProduct, T_rot, U, q₀, a_s,
      z_s]
  have hM_one : ∀ t, spodMassMatrix (spodBasisMatrix T_rot U (z_s t))
      (spodDerivBasisMatrix dT_rot U (z_s t)) (a_s t) = 1 := by
    intro t
    have hV : ∀ x, spodBasisMatrix T_rot U (z_s t) x ⟨0, 0⟩ =
        if x = 0 then Real.cos t else Real.sin t := fun x ↦ by
      fin_cases x <;> simp [spodBasisMatrix_apply, Matrix.mulVec, dotProduct, T_rot, U, z_s]
    have hW : ∀ x, (spodDerivBasisMatrix dT_rot U (z_s t) * spodAmpBlockDiag (a_s t)) x 0 =
        if x = 0 then -Real.sin t else Real.cos t := fun x ↦ by
      fin_cases x <;> simp [Matrix.mul_apply, Fintype.sum_sigma, spodDerivBasisMatrix_apply,
        spodAmpBlockDiag_apply, Matrix.mulVec, dotProduct, dT_rot, U, a_s, z_s]
    rw [spodMassMatrix_eq_transpose_mul_self]
    ext (⟨k₁, i₁⟩ | k₁) (⟨k₂, i₂⟩ | k₂)
    · obtain rfl : k₁ = 0 := Subsingleton.elim k₁ 0
      obtain rfl : i₁ = 0 := Subsingleton.elim i₁ 0
      obtain rfl : k₂ = 0 := Subsingleton.elim k₂ 0
      obtain rfl : i₂ = 0 := Subsingleton.elim i₂ 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        spodJacobian_apply_inl, hV, Matrix.one_apply, ite_true, ite_false, one_ne_zero,
        Fin.isValue]
      nlinarith [Real.sin_sq_add_cos_sq t]
    · obtain rfl : k₁ = 0 := Subsingleton.elim k₁ 0
      obtain rfl : i₁ = 0 := Subsingleton.elim i₁ 0
      obtain rfl : k₂ = 0 := Subsingleton.elim k₂ 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        spodJacobian_apply_inl, spodJacobian_apply_inr, hV, hW, Matrix.one_apply, Fin.isValue]
      simp; ring
    · obtain rfl : k₁ = 0 := Subsingleton.elim k₁ 0
      obtain rfl : k₂ = 0 := Subsingleton.elim k₂ 0
      obtain rfl : i₂ = 0 := Subsingleton.elim i₂ 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        spodJacobian_apply_inl, spodJacobian_apply_inr, hV, hW, Matrix.one_apply, Fin.isValue]
      simp; ring
    · obtain rfl : k₁ = 0 := Subsingleton.elim k₁ 0
      obtain rfl : k₂ = 0 := Subsingleton.elim k₂ 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        spodJacobian_apply_inr, hW, Matrix.one_apply, ite_true, ite_false, one_ne_zero,
        Fin.isValue]
      nlinarith [Real.sin_sq_add_cos_sq t]
  refine ⟨isSpodGalerkinSol_of_hasDerivAt (fun _ ↦ 0) (fun _ _ ↦ 1)
    (fun t _ ↦ hasDerivAt_const t _) (fun t _ ↦ hasDerivAt_pi.2 fun _ ↦ hasDerivAt_id t)
    hode hinit, fun t ↦ ?_, hR_zero⟩
  rw [hM_one t]; exact Matrix.PosDef.one

end SingleVsMultiFrame


end Papers.arxiv_2412_18950
