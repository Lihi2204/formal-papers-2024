module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siva Prasad Chakri Dhanakoti, "Stability of
   Cantilever-like Structures with Applications to Soft Robot Arms", arXiv:2407.07601 (v1),
   https://arxiv.org/abs/2407.07601, DOI: https://doi.org/10.1098/rspa.2024.0561. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07601.CantileverStability
public import Papers.arxiv_2407_07601.DirectorHessians

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Exact Second Variation and Hessians of the Decoupled Rod Energy

Exact `4 × 4` Lagrangian Hessians `(P_L, C_L, Q_L)` and tip boundary Hessian `B_L` of
`decoupledRodEnergy`, the exact second directional derivative
`hasDerivAt_second_decoupledRodEnergy`, and its projection onto tangent coordinates
`secondVariation_decoupledRodEnergy_tangentProj` for S. P. C. Dhanakoti, *Stability of
Cantilever-like Structures with Applications to Soft Robot Arms*, `arXiv:2407.07601v1`
(*Proc. R. Soc. A* **481**, 20240561, 2025).

## Main declarations

* `rodLagrangianGradQ`, `rodLagrangianGradV`, `rodHessianQQ`, `rodHessianQQ_isSymm`,
  `rodHessianQQPrime`, `rodTipPotentialQ`, `rodTipGradB`, `rodTipHessianB`, `rodTipHessianB_isSymm`.
* `hasFDerivAt_decoupledRodLagrangian`, `hasFDerivAt_rodLagrangianGradQ`,
  `hasFDerivAt_rodLagrangianGradV`, `hasFDerivAt_rodTipPotentialQ`, `hasFDerivAt_rodTipGradB`.
* `hasDerivAt_second_decoupledRodEnergy`, `secondVariation_decoupledRodEnergy_tangentProj`.

## Source correspondence

Read against `Arxiv.tex` (`arXiv:2407.07601v1`), Section 3.2
(`\label{sec:Elastic_rods_Jacobi_condition}`, lines 470–506).

## Formalization Notes
None in this module (the errata on the printed `P̄ = diag(K)` and single-term `Q̄` are in
`CantileverStability.lean`, and the printed `+1` vs `-2` tip-torque derivative coefficient is in
`CantileverJacobi.lean`).
-/

public section

noncomputable section

open ContinuousLinearMap Filter Matrix Set
open scoped ContDiff Matrix.Norms.Elementwise Topology

namespace Papers.arxiv_2407_07601

/-! ### 1. Exact Gradients and Hessians of `decoupledRodLagrangian` and Tip Potential -/

section RodLagrangianHessians

/-- Gradient `∇_q L` of `decoupledRodLagrangian K uHat F` for `q ≠ 0`. -/
def rodLagrangianGradQ (K uHat : ℝ → Fin 3 → ℝ) (F : Fin 3 → ℝ)
    (q q' : Fin 4 → ℝ) (s : ℝ) : Fin 4 → ℝ :=
  (∑ j : Fin 3, linearMoment K uHat (fun k ↦ quatStrain k q q') s j • quatStrainGradQ j q q') -
    dirGradVec 2 F q

theorem rodLagrangianGradQ_def (K uHat : ℝ → Fin 3 → ℝ) (F : Fin 3 → ℝ)
    (q q' : Fin 4 → ℝ) (s : ℝ) :
    rodLagrangianGradQ K uHat F q q' s =
      (∑ j : Fin 3, linearMoment K uHat (fun k ↦ quatStrain k q q') s j • quatStrainGradQ j q q') -
        dirGradVec 2 F q := by rfl

/-- Gradient `∇_{q'} L` of `decoupledRodLagrangian K uHat F` for `q ≠ 0`. -/
def rodLagrangianGradV (K uHat : ℝ → Fin 3 → ℝ) (q q' : Fin 4 → ℝ) (s : ℝ) : Fin 4 → ℝ :=
  ∑ j : Fin 3, linearMoment K uHat (fun k ↦ quatStrain k q q') s j • quatStrainGradV j q

theorem rodLagrangianGradV_def (K uHat : ℝ → Fin 3 → ℝ) (q q' : Fin 4 → ℝ) (s : ℝ) :
    rodLagrangianGradV K uHat q q' s =
      ∑ j : Fin 3, linearMoment K uHat (fun k ↦ quatStrain k q q') s j • quatStrainGradV j q :=
  by rfl

/-- Exact `4 × 4` potential Hessian `L_{qq}` of `decoupledRodLagrangian K uHat F`. -/
def rodHessianQQ (K uHat : ℝ → Fin 3 → ℝ) (F : Fin 3 → ℝ)
    (q q' : Fin 4 → ℝ) (s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (∑ j : Fin 3,
    (K s j • vecOuter (quatStrainGradQ j q q') (quatStrainGradQ j q q') +
      linearMoment K uHat (fun k ↦ quatStrain k q q') s j • quatStrainHessianQQ j q q')) -
    dirHessMat 2 F q

theorem rodHessianQQ_def (K uHat : ℝ → Fin 3 → ℝ) (F : Fin 3 → ℝ)
    (q q' : Fin 4 → ℝ) (s : ℝ) :
    rodHessianQQ K uHat F q q' s =
      (∑ j : Fin 3,
        (K s j • vecOuter (quatStrainGradQ j q q') (quatStrainGradQ j q q') +
          linearMoment K uHat (fun k ↦ quatStrain k q q') s j • quatStrainHessianQQ j q q')) -
        dirHessMat 2 F q := by rfl

/-- Symmetry of `rodHessianQQ K uHat F q q' s`. -/
theorem rodHessianQQ_isSymm (K uHat : ℝ → Fin 3 → ℝ) (F : Fin 3 → ℝ)
    (q q' : Fin 4 → ℝ) (s : ℝ) : (rodHessianQQ K uHat F q q' s).IsSymm := by
  rw [Matrix.IsSymm, rodHessianQQ_def, Matrix.transpose_sub, transpose_sum,
    (dirHessMat_isSymm 2 F q).eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
    (vecOuter_self_isSymm (quatStrainGradQ j q q')).eq, (quatStrainHessianQQ_isSymm j q q').eq]

/-- Exact `4 × 4` mixed Hessian `L_{qq'}` of `decoupledRodLagrangian K uHat F`. -/
def rodHessianQQPrime (K uHat : ℝ → Fin 3 → ℝ) (q q' : Fin 4 → ℝ) (s : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let φ := (q ⬝ᵥ q)⁻¹
  ∑ j : Fin 3,
    let m := linearMoment K uHat (fun k ↦ quatStrain k q q') s j
    K s j • vecOuter (quatStrainGradQ j q q') (quatStrainGradV j q) -
      (2 * φ * m) • quatGen j - (2 * φ * m) • vecOuter q (quatStrainGradV j q)

theorem rodHessianQQPrime_def (K uHat : ℝ → Fin 3 → ℝ) (q q' : Fin 4 → ℝ) (s : ℝ) :
    rodHessianQQPrime K uHat q q' s =
      ∑ j : Fin 3,
        (K s j • vecOuter (quatStrainGradQ j q q') (quatStrainGradV j q) -
          (2 * (q ⬝ᵥ q)⁻¹ * linearMoment K uHat (fun k ↦ quatStrain k q q') s j) • quatGen j -
          (2 * (q ⬝ᵥ q)⁻¹ * linearMoment K uHat (fun k ↦ quatStrain k q q') s j) •
            vecOuter q (quatStrainGradV j q)) := by rfl

private lemma rodHessianQQPrime_transpose (K uHat : ℝ → Fin 3 → ℝ) (q q' : Fin 4 → ℝ) (s : ℝ) :
    (rodHessianQQPrime K uHat q q' s)ᵀ =
      ∑ j : Fin 3,
        (K s j • vecOuter (quatStrainGradV j q) (quatStrainGradQ j q q') +
          (2 * (q ⬝ᵥ q)⁻¹ * linearMoment K uHat (fun k ↦ quatStrain k q q') s j) • quatGen j -
          (2 * (q ⬝ᵥ q)⁻¹ * linearMoment K uHat (fun k ↦ quatStrain k q q') s j) •
            vecOuter (quatStrainGradV j q) q) := by
  rw [rodHessianQQPrime_def, transpose_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.transpose_sub, Matrix.transpose_smul, vecOuter_transpose, quatGen_transpose,
    smul_neg, sub_neg_eq_add]

private lemma rodStrainHessianQPrime_eq_sum_outer (K : ℝ → Fin 3 → ℝ) (q : Fin 4 → ℝ) (s : ℝ) :
    rodStrainHessianQPrime K q s =
      ∑ j : Fin 3, K s j • vecOuter (quatStrainGradV j q) (quatStrainGradV j q) := by
  ext a b
  simp only [rodStrainHessianQPrime_apply, Matrix.sum_apply, Matrix.smul_apply, vecOuter_apply,
    quatStrainGradV_def, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Tip potential function `-F · Υ(q)` in `decoupledRodEnergy`. -/
def rodTipPotentialQ (F Δ : Fin 3 → ℝ) (q : Fin 4 → ℝ) : ℝ := -(F ⬝ᵥ leverArm Δ q)

theorem rodTipPotentialQ_def (F Δ : Fin 3 → ℝ) (q : Fin 4 → ℝ) :
    rodTipPotentialQ F Δ q = -(F ⬝ᵥ leverArm Δ q) := by rfl

/-- Gradient `∇_q (-F · Υ(q))` of the tip lever-arm potential for `q ≠ 0`. -/
def rodTipGradB (F Δ : Fin 3 → ℝ) (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ∑ i : Fin 3, dirGradVec i ((-Δ i) • F) q

theorem rodTipGradB_def (F Δ : Fin 3 → ℝ) (q : Fin 4 → ℝ) :
    rodTipGradB F Δ q = ∑ i : Fin 3, dirGradVec i ((-Δ i) • F) q := by rfl

/-- Exact symmetric `4 × 4` tip boundary Hessian `B_L = ∇²_q (-F · Υ(q))` for `q ≠ 0`. -/
def rodTipHessianB (F Δ : Fin 3 → ℝ) (q : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ∑ i : Fin 3, dirHessMat i ((-Δ i) • F) q

theorem rodTipHessianB_def (F Δ : Fin 3 → ℝ) (q : Fin 4 → ℝ) :
    rodTipHessianB F Δ q = ∑ i : Fin 3, dirHessMat i ((-Δ i) • F) q := by rfl

/-- Symmetry of `rodTipHessianB F Δ q`. -/
theorem rodTipHessianB_isSymm (F Δ : Fin 3 → ℝ) (q : Fin 4 → ℝ) :
    (rodTipHessianB F Δ q).IsSymm := by
  rw [Matrix.IsSymm, rodTipHessianB_def, transpose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (dirHessMat_isSymm i ((-Δ i) • F) q).eq

/-- Fréchet derivative of `(q, q') ↦ decoupledRodLagrangian K uHat F q q' s` for `q ≠ 0`. -/
theorem hasFDerivAt_decoupledRodLagrangian (K uHat : ℝ → Fin 3 → ℝ) (F : Fin 3 → ℝ)
    (s : ℝ) {q : Fin 4 → ℝ} (hq : q ≠ 0) (q' : Fin 4 → ℝ) :
    HasFDerivAt (fun uv : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ decoupledRodLagrangian K uHat F uv.1 uv.2 s)
      ((dotProductCLM (rodLagrangianGradQ K uHat F q q' s)).coprod
        (dotProductCLM (rodLagrangianGradV K uHat q q' s))) (q, q') := by
  have hterm : ∀ j : Fin 3,
      HasFDerivAt (fun uv : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦
          (1 / 2 : ℝ) * K s j * (quatStrain j uv.1 uv.2 - uHat s j) ^ 2)
        (linearMoment K uHat (fun k ↦ quatStrain k q q') s j •
          ((dotProductCLM (quatStrainGradQ j q q')).coprod
            (dotProductCLM (quatStrainGradV j q)))) (q, q') := fun j ↦ by
    have hsub := (hasFDerivAt_quatStrain j hq q').sub_const (uHat s j)
    have hsq := hsub.pow 2
    refine (hsq.const_mul ((1 / 2 : ℝ) * K s j)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dq, dq'⟩ ↦ ?_)
    simp only [smul_apply, smul_eq_mul, linearMoment_apply, coprod_apply, dotProductCLM_apply]
    ring
  have hW : HasFDerivAt (fun uv : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦
      linearStrainEnergy K uHat (fun j ↦ quatStrain j uv.1 uv.2) s)
      (∑ j : Fin 3, linearMoment K uHat (fun k ↦ quatStrain k q q') s j •
        ((dotProductCLM (quatStrainGradQ j q q')).coprod
          (dotProductCLM (quatStrainGradV j q)))) (q, q') := by
    refine (((hterm 0).add ((hterm 1).add (hterm 2))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun uv ↦ ?_)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dq, dq'⟩ ↦ ?_)
    · simp [linearStrainEnergy_apply, Fin.sum_univ_three, add_assoc]
    · simp [Fin.sum_univ_three, add_assoc]
  have hFd3 := (hasFDerivAt_dot_director 2 F hq).comp (q, q')
    (hasFDerivAt_fst (𝕜 := ℝ) (E := Fin 4 → ℝ) (F := Fin 4 → ℝ))
  refine ((hW.sub hFd3).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun uv ↦ ?_)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dq, dq'⟩ ↦ ?_)
  · simp [decoupledRodLagrangian_apply]
  · simp only [sub_apply, add_apply, smul_apply, coprod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', dotProductCLM_apply, smul_eq_mul, rodLagrangianGradQ_def,
      rodLagrangianGradV_def, sub_dotProduct, add_dotProduct, smul_dotProduct, Fin.sum_univ_three]
    ring

/-- Fréchet derivative of `(q, q') ↦ rodLagrangianGradQ K uHat F q q' s` for `q ≠ 0`. -/
theorem hasFDerivAt_rodLagrangianGradQ (K uHat : ℝ → Fin 3 → ℝ) (F : Fin 3 → ℝ)
    (s : ℝ) {q : Fin 4 → ℝ} (hq : q ≠ 0) (q' : Fin 4 → ℝ) :
    HasFDerivAt (fun uv : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ rodLagrangianGradQ K uHat F uv.1 uv.2 s)
      ((mulVecCLM (rodHessianQQ K uHat F q q' s)).coprod
        (mulVecCLM (rodHessianQQPrime K uHat q q' s))) (q, q') := by
  have hm : ∀ j : Fin 3,
      HasFDerivAt (fun uv : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦
          linearMoment K uHat (fun k ↦ quatStrain k uv.1 uv.2) s j)
        (K s j • ((dotProductCLM (quatStrainGradQ j q q')).coprod
          (dotProductCLM (quatStrainGradV j q)))) (q, q') := fun j ↦
    (((hasFDerivAt_quatStrain j hq q').sub_const (uHat s j)).const_mul
      (K s j)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun uv ↦ by simp [linearMoment_apply])
  have hterm : ∀ j : Fin 3,
      HasFDerivAt (fun uv : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦
          linearMoment K uHat (fun k ↦ quatStrain k uv.1 uv.2) s j • quatStrainGradQ j uv.1 uv.2)
        ((mulVecCLM (K s j • vecOuter (quatStrainGradQ j q q') (quatStrainGradQ j q q') +
            linearMoment K uHat (fun k ↦ quatStrain k q q') s j •
              quatStrainHessianQQ j q q')).coprod
          (mulVecCLM (K s j • vecOuter (quatStrainGradQ j q q') (quatStrainGradV j q) -
            (2 * (q ⬝ᵥ q)⁻¹ * linearMoment K uHat (fun k ↦ quatStrain k q q') s j) • quatGen j -
            (2 * (q ⬝ᵥ q)⁻¹ * linearMoment K uHat (fun k ↦ quatStrain k q q') s j) •
              vecOuter q (quatStrainGradV j q)))) (q, q') := fun j ↦ by
    refine ((hm j).smul (hasFDerivAt_quatStrainGradQ j hq q')).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dq, dq'⟩ ↦ ?_)
    ext a
    simp only [add_apply, smul_apply, coprod_apply, dotProductCLM_apply, mulVecCLM_apply,
      Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, vecOuter_mulVec, smul_eq_mul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smulRight_apply]
    ring
  have hsum := (hterm 0).add ((hterm 1).add (hterm 2))
  have hd2 := (hasFDerivAt_dirGradVec 2 F hq).comp (q, q')
    (hasFDerivAt_fst (𝕜 := ℝ) (E := Fin 4 → ℝ) (F := Fin 4 → ℝ))
  refine ((hsum.sub hd2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun uv ↦ ?_)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dq, dq'⟩ ↦ ?_)
  · simp [rodLagrangianGradQ_def, Fin.sum_univ_three, add_assoc]
  · ext a
    simp only [sub_apply, add_apply, coprod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', mulVecCLM_apply, rodHessianQQ_def, rodHessianQQPrime_def,
      Matrix.add_mulVec, Matrix.sub_mulVec, Pi.sub_apply, Fin.sum_univ_three, Pi.add_apply]
    ring

/-- Fréchet derivative of `(q, q') ↦ rodLagrangianGradV K uHat q q' s` for `q ≠ 0`. -/
theorem hasFDerivAt_rodLagrangianGradV (K uHat : ℝ → Fin 3 → ℝ)
    (s : ℝ) {q : Fin 4 → ℝ} (hq : q ≠ 0) (q' : Fin 4 → ℝ) :
    HasFDerivAt (fun uv : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ rodLagrangianGradV K uHat uv.1 uv.2 s)
      ((mulVecCLM (rodHessianQQPrime K uHat q q' s)ᵀ).coprod
        (mulVecCLM (rodStrainHessianQPrime K q s))) (q, q') := by
  have hm : ∀ j : Fin 3,
      HasFDerivAt (fun uv : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦
          linearMoment K uHat (fun k ↦ quatStrain k uv.1 uv.2) s j)
        (K s j • ((dotProductCLM (quatStrainGradQ j q q')).coprod
          (dotProductCLM (quatStrainGradV j q)))) (q, q') := fun j ↦
    (((hasFDerivAt_quatStrain j hq q').sub_const (uHat s j)).const_mul
      (K s j)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun uv ↦ by simp [linearMoment_apply])
  have hterm : ∀ j : Fin 3,
      HasFDerivAt (fun uv : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦
          linearMoment K uHat (fun k ↦ quatStrain k uv.1 uv.2) s j • quatStrainGradV j uv.1)
        ((mulVecCLM (K s j • vecOuter (quatStrainGradV j q) (quatStrainGradQ j q q') +
            (2 * (q ⬝ᵥ q)⁻¹ * linearMoment K uHat (fun k ↦ quatStrain k q q') s j) • quatGen j -
            (2 * (q ⬝ᵥ q)⁻¹ * linearMoment K uHat (fun k ↦ quatStrain k q q') s j) •
              vecOuter (quatStrainGradV j q) q)).coprod
          (mulVecCLM (K s j • vecOuter (quatStrainGradV j q) (quatStrainGradV j q)))) (q, q') :=
    fun j ↦ by
      refine ((hm j).smul (hasFDerivAt_quatStrainGradV j hq q')).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨dq, dq'⟩ ↦ ?_)
      ext a
      simp only [add_apply, smul_apply, coprod_apply, zero_apply, add_zero, dotProductCLM_apply,
        mulVecCLM_apply, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, vecOuter_mulVec,
        smul_eq_mul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smulRight_apply]
      ring
  have hsum := (hterm 0).add ((hterm 1).add (hterm 2))
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun uv ↦ ?_)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dq, dq'⟩ ↦ ?_)
  · simp [rodLagrangianGradV_def, Fin.sum_univ_three, add_assoc]
  · ext a
    simp only [add_apply, coprod_apply, mulVecCLM_apply, rodHessianQQPrime_transpose,
      rodStrainHessianQPrime_eq_sum_outer, Matrix.add_mulVec, Fin.sum_univ_three, Pi.add_apply]
    ring

/-- Fréchet derivative of `q ↦ rodTipPotentialQ F Δ q` for `q ≠ 0`. -/
theorem hasFDerivAt_rodTipPotentialQ (F Δ : Fin 3 → ℝ) {q : Fin 4 → ℝ} (hq : q ≠ 0) :
    HasFDerivAt (rodTipPotentialQ F Δ) (dotProductCLM (rodTipGradB F Δ q)) q := by
  have hfun : rodTipPotentialQ F Δ = fun x ↦ ∑ i : Fin 3, ((-Δ i) • F) ⬝ᵥ director i x :=
    funext fun x ↦ by
      simp [rodTipPotentialQ_def, leverArm_def, dotProduct_sum, dotProduct_smul, neg_smul,
        Finset.sum_neg_distrib]
  rw [hfun]
  have hterm : ∀ i : Fin 3,
      HasFDerivAt (fun x : Fin 4 → ℝ ↦ ((-Δ i) • F) ⬝ᵥ director i x)
        (dotProductCLM (dirGradVec i ((-Δ i) • F) q)) q :=
    fun i ↦ hasFDerivAt_dot_director i ((-Δ i) • F) hq
  refine (((hterm 0).add ((hterm 1).add (hterm 2))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ ?_)).congr_fderiv (ContinuousLinearMap.ext fun dq ↦ ?_)
  · simp [Fin.sum_univ_three]; ring
  · simp [rodTipGradB_def, add_dotProduct, Fin.sum_univ_three, add_assoc]

/-- Fréchet derivative of `q ↦ rodTipGradB F Δ q` for `q ≠ 0`. -/
theorem hasFDerivAt_rodTipGradB (F Δ : Fin 3 → ℝ) {q : Fin 4 → ℝ} (hq : q ≠ 0) :
    HasFDerivAt (rodTipGradB F Δ) (mulVecCLM (rodTipHessianB F Δ q)) q := by
  have hterm : ∀ i : Fin 3,
      HasFDerivAt (dirGradVec i ((-Δ i) • F)) (mulVecCLM (dirHessMat i ((-Δ i) • F) q)) q :=
    fun i ↦ hasFDerivAt_dirGradVec i ((-Δ i) • F) hq
  refine (((hterm 0).add ((hterm 1).add (hterm 2))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ ?_)).congr_fderiv (ContinuousLinearMap.ext fun dq ↦ ?_)
  · simp [rodTipGradB_def, Fin.sum_univ_three, add_assoc]
  · simp [rodTipHessianB_def, Matrix.add_mulVec, Fin.sum_univ_three, add_assoc]

end RodLagrangianHessians

/-! ### 2. Second Directional Derivative and Tangent Projection of `decoupledRodEnergy` -/

section SecondDirectionalEnergy

private lemma continuousOn_linearMoment_omega {K uHat : ℝ → Fin 3 → ℝ} {l : ℝ}
    (hK : ContinuousOn K (Icc 0 l)) (huHat : ContinuousOn uHat (Icc 0 l)) (j : Fin 3) :
    ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦
        linearMoment K uHat (fun k ↦ quatStrain k x.1.1 x.1.2) x.2 j)
      ({uv : (Fin 4 → ℝ) × (Fin 4 → ℝ) | uv.1 ≠ 0} ×ˢ Icc 0 l) := by
  let Ωs := ({uv : (Fin 4 → ℝ) × (Fin 4 → ℝ) | uv.1 ≠ 0} ×ˢ Icc (0 : ℝ) l)
  have hsnd : MapsTo Prod.snd Ωs (Icc 0 l) := fun _ hx ↦ hx.2
  have hKj : ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦ K x.2 j) Ωs :=
    ((continuousOn_pi.1 hK) j).comp continuousOn_snd hsnd
  have huj : ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦ uHat x.2 j) Ωs :=
    ((continuousOn_pi.1 huHat) j).comp continuousOn_snd hsnd
  rw [show (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦
      linearMoment K uHat (fun k ↦ quatStrain k x.1.1 x.1.2) x.2 j) =
      fun x ↦ K x.2 j * (quatStrain j x.1.1 x.1.2 - uHat x.2 j) from
    funext fun x ↦ linearMoment_apply K uHat _ x.2 j]
  exact hKj.mul ((continuousOn_quatStrain_omega l j).sub huj)

/-- **Second directional derivative of `decoupledRodEnergy`**: for any non-vanishing `C¹` reference
curve `q` on `[0, l]` (`0 < l`) with `C⁰` stiffness `K` and intrinsic curvature `uHat`, the
second derivative of `ε ↦ decoupledRodEnergy K uHat F Δ l (q + ε • δq)` at `ε = 0` equals
`2 * secondVariation l P_L C_L Q_L B_L δq`, where `P_L = rodStrainHessianQPrime`,
`C_L = rodHessianQQPrime`, `Q_L = rodHessianQQ`, and `B_L = rodTipHessianB`. -/
theorem hasDerivAt_second_decoupledRodEnergy {K uHat : ℝ → Fin 3 → ℝ} {F Δ : Fin 3 → ℝ}
    {l : ℝ} (hl : 0 < l) (hK : ContinuousOn K (Icc 0 l)) (huHat : ContinuousOn uHat (Icc 0 l))
    {q δq : ℝ → Fin 4 → ℝ} (hq : ContDiffOn ℝ 1 q (Icc 0 l))
    (hδq : ContDiffOn ℝ 1 δq (Icc 0 l)) (hq_ne : ∀ s ∈ Icc (0 : ℝ) l, q s ≠ 0) :
    let q' := derivWithin q (Icc 0 l)
    let P_L : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ rodStrainHessianQPrime K (q s) s
    let C_L : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ rodHessianQQPrime K uHat (q s) (q' s) s
    let Q_L : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ rodHessianQQ K uHat F (q s) (q' s) s
    let B_L : Matrix (Fin 4) (Fin 4) ℝ := rodTipHessianB F Δ (q l)
    ∃ φ' : ℝ → ℝ, (∀ᶠ ε in 𝓝 (0 : ℝ),
        HasDerivAt (fun τ : ℝ ↦ decoupledRodEnergy K uHat F Δ l (q + τ • δq)) (φ' ε) ε) ∧
      HasDerivAt φ' (2 * secondVariation l P_L C_L Q_L B_L δq) 0 := by
  let Ω : Set ((Fin 4 → ℝ) × (Fin 4 → ℝ)) := {uv | uv.1 ≠ 0}
  let Ωs := Ω ×ˢ Icc (0 : ℝ) l
  have hΩ : IsOpen Ω := isOpen_ne.preimage continuous_fst
  have hsnd : MapsTo Prod.snd Ωs (Icc 0 l) := fun _ hx ↦ hx.2
  have hfst : ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦ x.1.1) Ωs :=
    (continuous_fst.comp continuous_fst).continuousOn
  have hsnd1 : ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦ x.1.2) Ωs :=
    (continuous_snd.comp continuous_fst).continuousOn
  have hφ := continuousOn_inv_dot_omega l
  have hL_cont : ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦
      decoupledRodLagrangian K uHat F x.1.1 x.1.2 x.2) Ωs := by
    have hW : ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦
        linearStrainEnergy K uHat (fun j ↦ quatStrain j x.1.1 x.1.2) x.2) Ωs := by
      simp_rw [linearStrainEnergy_apply]
      refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
      have hKj := ((continuousOn_pi.1 hK) j).comp continuousOn_snd hsnd
      have huj := ((continuousOn_pi.1 huHat) j).comp continuousOn_snd hsnd
      exact (continuousOn_const.mul hKj).mul (((continuousOn_quatStrain_omega l j).sub huj).pow 2)
    have hd3 : ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦
        F ⬝ᵥ director 2 x.1.1) Ωs := by
      have hp : ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦
          F ⬝ᵥ directorPoly 2 x.1.1) Ωs := by
        simp_rw [dot_directorPoly_eq_half_quad]
        have hAq : ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦
            dirGradMat 2 F *ᵥ x.1.1) Ωs :=
          continuousOn_pi.2 fun a ↦ continuousOn_finsetSum Finset.univ fun b _ ↦
            continuousOn_const.mul ((continuousOn_pi.1 hfst) b)
        exact continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun a _ ↦
          ((continuousOn_pi.1 hfst) a).mul ((continuousOn_pi.1 hAq) a))
      rw [show (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦ F ⬝ᵥ director 2 x.1.1) =
          fun x ↦ (x.1.1 ⬝ᵥ x.1.1)⁻¹ * (F ⬝ᵥ directorPoly 2 x.1.1) from
        funext fun x ↦ by simp [director_def, dotProduct_smul, smul_eq_mul]]
      exact hφ.mul hp
    rw [show (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦
        decoupledRodLagrangian K uHat F x.1.1 x.1.2 x.2) =
        fun x ↦ linearStrainEnergy K uHat (fun j ↦ quatStrain j x.1.1 x.1.2) x.2 -
          F ⬝ᵥ director 2 x.1.1 from
      funext fun x ↦ decoupledRodLagrangian_apply K uHat F x.1.1 x.1.2 x.2]
    exact hW.sub hd3
  have hgradQ_cont : ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦
      rodLagrangianGradQ K uHat F x.1.1 x.1.2 x.2) Ωs := by
    rw [show (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦
        rodLagrangianGradQ K uHat F x.1.1 x.1.2 x.2) =
        fun x ↦ (∑ j : Fin 3, linearMoment K uHat (fun k ↦ quatStrain k x.1.1 x.1.2) x.2 j •
          quatStrainGradQ j x.1.1 x.1.2) - dirGradVec 2 F x.1.1 from
      funext fun x ↦ rodLagrangianGradQ_def K uHat F x.1.1 x.1.2 x.2]
    exact (continuousOn_finsetSum Finset.univ fun j _ ↦
      (continuousOn_linearMoment_omega hK huHat j).smul
        (continuousOn_quatStrainGradQ_omega l j)).sub (continuousOn_dirGradVec_omega l 2 F)
  have hgradV_cont : ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦
      rodLagrangianGradV K uHat x.1.1 x.1.2 x.2) Ωs := by
    rw [show (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦
        rodLagrangianGradV K uHat x.1.1 x.1.2 x.2) =
        fun x ↦ ∑ j : Fin 3, linearMoment K uHat (fun k ↦ quatStrain k x.1.1 x.1.2) x.2 j •
          quatStrainGradV j x.1.1 from
      funext fun x ↦ rodLagrangianGradV_def K uHat x.1.1 x.1.2 x.2]
    exact continuousOn_finsetSum Finset.univ fun j _ ↦
      (continuousOn_linearMoment_omega hK huHat j).smul (continuousOn_quatStrainGradV_omega l j)
  have hQhess_cont : ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦
      rodHessianQQ K uHat F x.1.1 x.1.2 x.2) Ωs := by
    have hqsh : ∀ j : Fin 3, ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦
        quatStrainHessianQQ j x.1.1 x.1.2) Ωs := fun j ↦ by
      have hBq' : ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦
          quatGen j *ᵥ x.1.2) Ωs :=
        continuousOn_pi.2 fun a ↦ continuousOn_finsetSum Finset.univ fun b _ ↦
          continuousOn_const.mul ((continuousOn_pi.1 hsnd1) b)
      have hu := continuousOn_quatStrain_omega l j
      rw [show (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦ quatStrainHessianQQ j x.1.1 x.1.2) =
          fun x ↦ (4 * (x.1.1 ⬝ᵥ x.1.1)⁻¹ ^ 2) •
            (vecOuter (quatGen j *ᵥ x.1.2) x.1.1 + vecOuter x.1.1 (quatGen j *ᵥ x.1.2)) +
            (8 * (x.1.1 ⬝ᵥ x.1.1)⁻¹ ^ 2 * quatStrain j x.1.1 x.1.2) •
              vecOuter x.1.1 x.1.1 -
            (2 * (x.1.1 ⬝ᵥ x.1.1)⁻¹ * quatStrain j x.1.1 x.1.2) •
              (1 : Matrix (Fin 4) (Fin 4) ℝ) from
        funext fun x ↦ quatStrainHessianQQ_def j x.1.1 x.1.2]
      exact (((continuousOn_const.mul (hφ.pow 2)).smul
        ((continuousOn_vecOuter hBq' hfst).add (continuousOn_vecOuter hfst hBq'))).add
        (((continuousOn_const.mul (hφ.pow 2)).mul hu).smul
          (continuousOn_vecOuter hfst hfst))).sub
        (((continuousOn_const.mul hφ).mul hu).smul continuousOn_const)
    rw [show (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦ rodHessianQQ K uHat F x.1.1 x.1.2 x.2) =
        fun x ↦ (∑ j : Fin 3, (K x.2 j • vecOuter (quatStrainGradQ j x.1.1 x.1.2)
            (quatStrainGradQ j x.1.1 x.1.2) +
          linearMoment K uHat (fun k ↦ quatStrain k x.1.1 x.1.2) x.2 j •
            quatStrainHessianQQ j x.1.1 x.1.2)) - dirHessMat 2 F x.1.1 from
      funext fun x ↦ rodHessianQQ_def K uHat F x.1.1 x.1.2 x.2]
    refine (continuousOn_finsetSum Finset.univ fun j _ ↦ ?_).sub
      (continuousOn_dirHessMat_omega l 2 F)
    have hKj := ((continuousOn_pi.1 hK) j).comp continuousOn_snd hsnd
    have hgQ := continuousOn_quatStrainGradQ_omega l j
    exact (hKj.smul (continuousOn_vecOuter hgQ hgQ)).add
      ((continuousOn_linearMoment_omega hK huHat j).smul (hqsh j))
  have hChess_cont : ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦
      rodHessianQQPrime K uHat x.1.1 x.1.2 x.2) Ωs := by
    rw [show (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦
        rodHessianQQPrime K uHat x.1.1 x.1.2 x.2) =
        fun x ↦ ∑ j : Fin 3,
          (K x.2 j • vecOuter (quatStrainGradQ j x.1.1 x.1.2) (quatStrainGradV j x.1.1) -
            (2 * (x.1.1 ⬝ᵥ x.1.1)⁻¹ *
              linearMoment K uHat (fun k ↦ quatStrain k x.1.1 x.1.2) x.2 j) • quatGen j -
            (2 * (x.1.1 ⬝ᵥ x.1.1)⁻¹ *
              linearMoment K uHat (fun k ↦ quatStrain k x.1.1 x.1.2) x.2 j) •
              vecOuter x.1.1 (quatStrainGradV j x.1.1)) from
      funext fun x ↦ rodHessianQQPrime_def K uHat x.1.1 x.1.2 x.2]
    exact continuousOn_finsetSum Finset.univ fun j _ ↦
      let hKj := ((continuousOn_pi.1 hK) j).comp continuousOn_snd hsnd
      let hm := continuousOn_linearMoment_omega hK huHat j
      let hgQ := continuousOn_quatStrainGradQ_omega l j
      let hgV := continuousOn_quatStrainGradV_omega l j
      ((hKj.smul (continuousOn_vecOuter hgQ hgV)).sub
        (((continuousOn_const.mul hφ).mul hm).smul continuousOn_const)).sub
        (((continuousOn_const.mul hφ).mul hm).smul (continuousOn_vecOuter hfst hgV))
  have hPhess_cont : ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦
      rodStrainHessianQPrime K x.1.1 x.2) Ωs := by
    simp_rw [rodStrainHessianQPrime_eq_sum_outer]
    exact continuousOn_finsetSum Finset.univ fun j _ ↦
      let hKj := ((continuousOn_pi.1 hK) j).comp continuousOn_snd hsnd
      let hgV := continuousOn_quatStrainGradV_omega l j
      hKj.smul (continuousOn_vecOuter hgV hgV)
  have hB1 : ∀ᶠ x in 𝓝 (q l),
      HasFDerivAt (rodTipPotentialQ F Δ) (dotProductCLM (rodTipGradB F Δ x)) x :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds (hq_ne l ⟨hl.le, le_rfl⟩)) fun x hx ↦
      hasFDerivAt_rodTipPotentialQ F Δ hx
  have hB2 : HasFDerivAt (rodTipGradB F Δ) (mulVecCLM (rodTipHessianB F Δ (q l))) (q l) :=
    hasFDerivAt_rodTipGradB F Δ (hq_ne l ⟨hl.le, le_rfl⟩)
  have hact := hasDerivAt_second_fixedFreeAction
    (L := decoupledRodLagrangian K uHat F) (gradQ := rodLagrangianGradQ K uHat F)
    (gradV := rodLagrangianGradV K uHat) (Qhess := rodHessianQQ K uHat F)
    (Chess := rodHessianQQPrime K uHat) (Phess := fun q _ s ↦ rodStrainHessianQPrime K q s)
    (Bterm := rodTipPotentialQ F Δ) (gradB := rodTipGradB F Δ) (B := rodTipHessianB F Δ (q l))
    hl hΩ hL_cont hgradQ_cont hgradV_cont hQhess_cont hChess_cont hPhess_cont
    (fun s _ uv huv ↦ hasFDerivAt_decoupledRodLagrangian K uHat F s huv uv.2)
    (fun s _ uv huv ↦ hasFDerivAt_rodLagrangianGradQ K uHat F s huv uv.2)
    (fun s _ uv huv ↦ hasFDerivAt_rodLagrangianGradV K uHat s huv uv.2)
    hq hδq (fun s hs ↦ hq_ne s hs) hB1 hB2
  have heq_fun : (fun τ : ℝ ↦ decoupledRodEnergy K uHat F Δ l (q + τ • δq)) =
      fun τ : ℝ ↦ fixedFreeAction (decoupledRodLagrangian K uHat F) (rodTipPotentialQ F Δ) l
        (q + τ • δq) := funext fun τ ↦ by
    rw [decoupledRodEnergy_def, fixedFreeAction_def, rodTipPotentialQ_def, sub_eq_add_neg]
  simpa only [heq_fun] using hact

/-- Projected second variation of `decoupledRodEnergy` onto tangent coordinates `δq = Π(q) *ᵥ Λ`
for a unit quaternion `C²` equilibrium reference curve `q` on `[0, l]`: the second variation equals
`secondVariation l P̄ C̄ Q̄ B̄ Λ` where `P̄(s) = 4 • diag(K s)` is positive definite and `Q̄(s), B̄`
are symmetric. -/
theorem secondVariation_decoupledRodEnergy_tangentProj {K uHat : ℝ → Fin 3 → ℝ}
    {F Δ : Fin 3 → ℝ} {l : ℝ} (hl : 0 < l) {q : ℝ → Fin 4 → ℝ} (hq : ContDiffOn ℝ 2 q (Icc 0 l))
    (hunit : ∀ s ∈ Icc (0 : ℝ) l, q s ⬝ᵥ q s = 1) (hK : ∀ s ∈ Icc (0 : ℝ) l, ∀ i, 0 < K s i)
    {Λ : ℝ → Fin 3 → ℝ} (hΛ : ContDiffOn ℝ 1 Λ (Icc 0 l)) :
    let q' := derivWithin q (Icc 0 l)
    let Proj : ℝ → Matrix (Fin 4) (Fin 3) ℝ := fun s ↦ tangentBasisMatrix (q s)
    let P_L : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ rodStrainHessianQPrime K (q s) s
    let C_L : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ rodHessianQQPrime K uHat (q s) (q' s) s
    let Q_L : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ rodHessianQQ K uHat F (q s) (q' s) s
    let B_L : Matrix (Fin 4) (Fin 4) ℝ := rodTipHessianB F Δ (q l)
    let Pbar := projectedPbar Proj P_L
    let Cbar := projectedCbar l Proj P_L C_L
    let Qbar := projectedQbar l Proj P_L C_L Q_L
    let Bbar := projectedBbar (Proj l) B_L
    secondVariation l P_L C_L Q_L B_L (fun s ↦ Proj s *ᵥ Λ s) =
        secondVariation l Pbar Cbar Qbar Bbar Λ ∧
      (∀ s ∈ Icc (0 : ℝ) l, Pbar s = (4 : ℝ) • Matrix.diagonal (K s) ∧ (Pbar s).PosDef) ∧
      (∀ s ∈ Icc (0 : ℝ) l, (Qbar s).IsSymm) ∧ Bbar.IsSymm := by
  intro q' Proj P_L C_L Q_L B_L Pbar Cbar Qbar Bbar
  have hProj : ContDiffOn ℝ 1 Proj (Icc 0 l) := by
    have hq1 : ContDiffOn ℝ 1 q (Icc 0 l) := hq.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    change ContDiffOn ℝ 1 (fun s (a : Fin 4) (j : Fin 3) ↦ tangentBasisMatrix (q s) a j) (Icc 0 l)
    rw [contDiffOn_pi]; intro a; rw [contDiffOn_pi]; intro j
    simp only [tangentBasisMatrix_apply, mulVec, dotProduct]
    exact ContDiffOn.sum fun c _ ↦ contDiffOn_const.mul ((contDiffOn_pi.1 hq1) c)
  have hP_symm : ∀ s ∈ Icc (0 : ℝ) l, (P_L s).IsSymm := fun s _ ↦ by
    rw [Matrix.IsSymm]; ext a b
    simp only [Matrix.transpose_apply, P_L, rodStrainHessianQPrime_apply]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hQ_symm : ∀ s ∈ Icc (0 : ℝ) l, (Q_L s).IsSymm := fun s _ ↦
    rodHessianQQ_isSymm K uHat F (q s) (q' s) s
  have hB_symm : B_L.IsSymm := rodTipHessianB_isSymm F Δ (q l)
  refine ⟨secondVariation_tangentProj_eq hl hProj hP_symm B_L hΛ,
    fun s hs ↦ ⟨?_, ?_⟩,
    fun s hs ↦ projectedQbar_isSymm l Proj (hP_symm s hs) (hQ_symm s hs),
    projectedBbar_isSymm (Proj l) hB_symm⟩
  · dsimp only [Pbar]; rw [projectedPbar_def]
    exact projected_strainHessian_eq_four_mul_diagonal K (hunit s hs) s
  · dsimp only [Pbar]; rw [projectedPbar_def]
    exact projected_strainHessian_posDef K (hunit s hs) s (hK s hs)

end SecondDirectionalEnergy

end Papers.arxiv_2407_07601
