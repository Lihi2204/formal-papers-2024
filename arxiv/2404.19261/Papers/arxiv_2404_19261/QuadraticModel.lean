module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atish Agarwala, Jeffrey Pennington, "High
   dimensional analysis reveals conservative sharpening and a stochastic edge of stability",
   arXiv:2404.19261 (v1), https://arxiv.org/abs/2404.19261. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2404_19261.Defs
public import Papers.arxiv_2404_19261.DefsAPI

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Quadratic Regression Model Dynamics and Step-0 Expansions

Formalizes Section 3.1, Appendix B.1, and the exact step-0 algebraic expansions for
Appendices B.2–B.3 of Atish Agarwala and Jeffrey Pennington, *High dimensional analysis reveals
conservative sharpening and a stochastic edge of stability* (`arXiv:2404.19261v1`), proved
under standard Lean axioms, together with Fréchet derivative (`HasFDerivAt`) bridges for
linearized and quadratic models, full-dataset and minibatch MSE losses, and SGD gradient steps.

## Main results

- `Papers.arxiv_2404_19261.curvatureBilin_symm`,
  `Papers.arxiv_2404_19261.curvatureLeft_mulVec`,
  `Papers.arxiv_2404_19261.vecMul_curvatureLeft_fromModes`,
  `Papers.arxiv_2404_19261.dotProduct_curvatureBilin_fromModes`: bilinear/partial-contraction
  curvature calculus and projections along left singular vectors.
- `Papers.arxiv_2404_19261.quadraticModel_add`,
  `Papers.arxiv_2404_19261.quadraticJacobian_add`,
  `Papers.arxiv_2404_19261.quadSgdParamSeq_state_closure`: quadratic Taylor expansion
  identities and closure of the $(\mathbf{z}_t, \mathbf{J}_t)$ SGD recurrence (Eq. (12)).
- `Papers.arxiv_2404_19261.discreteFirstDeriv_approxNtkEigenvalue_zero`,
  `Papers.arxiv_2404_19261.quadSgdState_secondDeriv_J`,
  `Papers.arxiv_2404_19261.discreteSecondDeriv_approxSingularValue_zero_poly`: exact step-0
  discrete first derivative of $\hat{\lambda}_{\alpha, 0}$ and degree-4 polynomial expansion in
  $\eta$ of $\Delta_2 \hat{\sigma}_{\alpha, 0}$.
- `Papers.arxiv_2404_19261.linearizedModel_hasFDerivAt`,
  `Papers.arxiv_2404_19261.quadraticModel_hasFDerivAt`,
  `Papers.arxiv_2404_19261.mseLoss_hasFDerivAt`,
  `Papers.arxiv_2404_19261.minibatchMseLoss_comp_hasFDerivAt`,
  `Papers.arxiv_2404_19261.quadraticModel_minibatchMseLoss_hasFDerivAt`: Fréchet derivative
  verification for `quadraticJacobian`, MSE/minibatch MSE gradients, and SGD parameter steps.

## Source correspondence

- Section 2.1 & Appendix B.1 (`sgd_eos.tex:426-439`, `sgd_eos.tex:2051-2064`): Fréchet
  derivative bridges for linearized/quadratic models, minibatch MSE loss, and SGD update steps.
- Section 3.1 & Appendix B.1 (`sgd_eos.tex:664-708`, `sgd_eos.tex:2019-2071`): curvature
  calculus and `quadSgdParamSeq_state_closure`.
- Section 3.2 & Appendices B.2–B.3 (`sgd_eos.tex:710-760`, `sgd_eos.tex:2083-2161`):
  `discreteFirstDeriv_approxNtkEigenvalue_zero`, `quadSgdState_secondDeriv_J`, and
  `discreteSecondDeriv_approxSingularValue_zero_poly`.
-/

public section

namespace Papers.arxiv_2404_19261

open Matrix
open scoped BigOperators

/-! ### 1. Bilinear and partial-contraction curvature calculus -/

section CurvatureCalculus

variable {D P r : ℕ}

theorem curvatureBilin_add_left (Q : Fin D → Matrix (Fin P) (Fin P) ℝ)
    (u₁ u₂ v : Fin P → ℝ) :
    curvatureBilin Q (u₁ + u₂) v = curvatureBilin Q u₁ v + curvatureBilin Q u₂ v := by
  ext β
  simp only [curvatureBilin_apply, Pi.add_apply, add_dotProduct]

theorem curvatureBilin_add_right (Q : Fin D → Matrix (Fin P) (Fin P) ℝ)
    (u v₁ v₂ : Fin P → ℝ) :
    curvatureBilin Q u (v₁ + v₂) = curvatureBilin Q u v₁ + curvatureBilin Q u v₂ := by
  ext β
  simp only [curvatureBilin_apply, Pi.add_apply, mulVec_add, dotProduct_add]

theorem curvatureBilin_smul_left (Q : Fin D → Matrix (Fin P) (Fin P) ℝ) (c : ℝ)
    (u v : Fin P → ℝ) :
    curvatureBilin Q (c • u) v = c • curvatureBilin Q u v := by
  ext β
  simp only [curvatureBilin_apply, Pi.smul_apply, smul_eq_mul, smul_dotProduct]

theorem curvatureBilin_smul_right (Q : Fin D → Matrix (Fin P) (Fin P) ℝ) (c : ℝ)
    (u v : Fin P → ℝ) :
    curvatureBilin Q u (c • v) = c • curvatureBilin Q u v := by
  ext β
  simp only [curvatureBilin_apply, Pi.smul_apply, smul_eq_mul, mulVec_smul, dotProduct_smul]

@[simp]
theorem curvatureBilin_zero_left (Q : Fin D → Matrix (Fin P) (Fin P) ℝ) (v : Fin P → ℝ) :
    curvatureBilin Q 0 v = 0 := by
  ext β
  simp [curvatureBilin_apply]

@[simp]
theorem curvatureBilin_zero_right (Q : Fin D → Matrix (Fin P) (Fin P) ℝ) (u : Fin P → ℝ) :
    curvatureBilin Q u 0 = 0 := by
  ext β
  simp [curvatureBilin_apply]

@[simp]
theorem curvatureBilin_neg_left (Q : Fin D → Matrix (Fin P) (Fin P) ℝ) (u v : Fin P → ℝ) :
    curvatureBilin Q (-u) v = -curvatureBilin Q u v := by
  ext β
  simp [curvatureBilin_apply]

@[simp]
theorem curvatureBilin_neg_right (Q : Fin D → Matrix (Fin P) (Fin P) ℝ) (u v : Fin P → ℝ) :
    curvatureBilin Q u (-v) = -curvatureBilin Q u v := by
  ext β
  simp [curvatureBilin_apply, mulVec_neg, dotProduct_neg]

theorem curvatureBilin_symm {Q : Fin D → Matrix (Fin P) (Fin P) ℝ}
    (hQ : ∀ β, (Q β).IsSymm) (u v : Fin P → ℝ) :
    curvatureBilin Q u v = curvatureBilin Q v u := by
  ext β
  simp only [curvatureBilin_apply]
  rw [dotProduct_mulVec, ← mulVec_transpose, (hQ β).eq, dotProduct_comm]

theorem curvatureLeft_add (Q : Fin D → Matrix (Fin P) (Fin P) ℝ) (u₁ u₂ : Fin P → ℝ) :
    curvatureLeft Q (u₁ + u₂) = curvatureLeft Q u₁ + curvatureLeft Q u₂ := by
  ext β j
  simp only [curvatureLeft_apply, Matrix.add_apply, add_vecMul, Pi.add_apply]

theorem curvatureLeft_smul (Q : Fin D → Matrix (Fin P) (Fin P) ℝ) (c : ℝ) (u : Fin P → ℝ) :
    curvatureLeft Q (c • u) = c • curvatureLeft Q u := by
  ext β j
  simp only [curvatureLeft_apply, Matrix.smul_apply, smul_vecMul, Pi.smul_apply]

@[simp]
theorem curvatureLeft_zero (Q : Fin D → Matrix (Fin P) (Fin P) ℝ) :
    curvatureLeft Q 0 = 0 := by
  ext β j
  simp [curvatureLeft_apply]

@[simp]
theorem curvatureLeft_neg (Q : Fin D → Matrix (Fin P) (Fin P) ℝ) (u : Fin P → ℝ) :
    curvatureLeft Q (-u) = -curvatureLeft Q u := by
  ext β j
  simp [curvatureLeft_apply, neg_vecMul]

private lemma curvatureLeft_sub (Q : Fin D → Matrix (Fin P) (Fin P) ℝ) (u₁ u₂ : Fin P → ℝ) :
    curvatureLeft Q (u₁ - u₂) = curvatureLeft Q u₁ - curvatureLeft Q u₂ := by
  rw [sub_eq_add_neg, curvatureLeft_add, curvatureLeft_neg, ← sub_eq_add_neg]

theorem curvatureLeft_mulVec (Q : Fin D → Matrix (Fin P) (Fin P) ℝ) (u v : Fin P → ℝ) :
    curvatureLeft Q u *ᵥ v = curvatureBilin Q u v := by
  ext β
  simp only [Matrix.mulVec, curvatureLeft_apply, curvatureBilin_apply, ← dotProduct_mulVec]

private lemma curvatureLeft_mulVec_comm {Q : Fin D → Matrix (Fin P) (Fin P) ℝ}
    (hQ : ∀ β, (Q β).IsSymm) (u v : Fin P → ℝ) :
    curvatureLeft Q u *ᵥ v = curvatureLeft Q v *ᵥ u := by
  rw [curvatureLeft_mulVec, curvatureLeft_mulVec, curvatureBilin_symm hQ]

theorem curvatureFromModes_isSymm (w : Fin r → Fin D → ℝ)
    {M : Fin r → Matrix (Fin P) (Fin P) ℝ} (hM : ∀ γ, (M γ).IsSymm) :
    ∀ β, (curvatureFromModes w M β).IsSymm := by
  intro β
  ext i j
  simp only [curvatureFromModes_apply, Matrix.transpose_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [← Matrix.transpose_apply (M γ) i j, (hM γ).eq]

theorem vecMul_curvatureLeft_fromModes {w : Fin r → Fin D → ℝ}
    (hw : ∀ γ₁ γ₂ : Fin r, w γ₁ ⬝ᵥ w γ₂ = if γ₁ = γ₂ then 1 else 0)
    (M : Fin r → Matrix (Fin P) (Fin P) ℝ) (α : Fin r) (u : Fin P → ℝ) :
    w α ᵥ* curvatureLeft (curvatureFromModes w M) u = u ᵥ* M α := by
  ext j
  simp only [vecMul, dotProduct, curvatureLeft_apply, curvatureFromModes_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  calc
    ∑ β : Fin D, ∑ i : Fin P, ∑ γ : Fin r, w α β * (u i * (w γ β * M γ i j))
        = ∑ γ : Fin r, (∑ β : Fin D, w α β * w γ β) * (∑ i : Fin P, u i * M γ i j) := by
          conv_lhs => arg 2; ext β; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ γ : Fin r, (w α ⬝ᵥ w γ) * (u ᵥ* M γ) j := rfl
    _ = ∑ γ : Fin r, (if α = γ then (1 : ℝ) else 0) * (u ᵥ* M γ) j := by
          refine Finset.sum_congr rfl fun γ _ ↦ by rw [hw α γ]
    _ = (u ᵥ* M α) j := by simp

private lemma vecMul_curvatureLeft_fromModes_of_isSymm {w : Fin r → Fin D → ℝ}
    (hw : ∀ γ₁ γ₂ : Fin r, w γ₁ ⬝ᵥ w γ₂ = if γ₁ = γ₂ then 1 else 0)
    {M : Fin r → Matrix (Fin P) (Fin P) ℝ} {α : Fin r} (hM : (M α).IsSymm)
    (u : Fin P → ℝ) :
    w α ᵥ* curvatureLeft (curvatureFromModes w M) u = M α *ᵥ u := by
  rw [vecMul_curvatureLeft_fromModes hw M α u, ← mulVec_transpose, hM.eq]

theorem dotProduct_curvatureBilin_fromModes {w : Fin r → Fin D → ℝ}
    (hw : ∀ γ₁ γ₂ : Fin r, w γ₁ ⬝ᵥ w γ₂ = if γ₁ = γ₂ then 1 else 0)
    (M : Fin r → Matrix (Fin P) (Fin P) ℝ) (α : Fin r) (u₁ u₂ : Fin P → ℝ) :
    w α ⬝ᵥ curvatureBilin (curvatureFromModes w M) u₁ u₂ = u₁ ⬝ᵥ (M α *ᵥ u₂) := by
  rw [← curvatureLeft_mulVec, dotProduct_mulVec, vecMul_curvatureLeft_fromModes hw M α u₁,
    ← dotProduct_mulVec]

theorem mulVec_transpose_curvatureLeft_fromModes_eq_sum (w : Fin r → Fin D → ℝ)
    (M : Fin r → Matrix (Fin P) (Fin P) ℝ) (u : Fin P → ℝ) (y : Fin D → ℝ) :
    (curvatureLeft (curvatureFromModes w M) u)ᵀ *ᵥ y =
      ∑ γ : Fin r, (w γ ⬝ᵥ y) • (u ᵥ* M γ) := by
  ext j
  rw [mulVec_transpose]
  simp only [vecMul, dotProduct, curvatureLeft_apply, curvatureFromModes_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.smul_apply,
    Finset.mul_sum]
  conv_lhs => arg 2; ext β; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun β _ ↦ by ring

theorem curvatureBilin_fromModes (w : Fin r → Fin D → ℝ)
    (M : Fin r → Matrix (Fin P) (Fin P) ℝ) (u₁ u₂ : Fin P → ℝ) :
    curvatureBilin (curvatureFromModes w M) u₁ u₂ =
      ∑ γ : Fin r, (u₁ ⬝ᵥ (M γ *ᵥ u₂)) • w γ := by
  ext β
  simp only [curvatureBilin_apply, curvatureFromModes_apply, sum_mulVec, smul_mulVec,
    dotProduct_sum, dotProduct_smul, smul_eq_mul, Finset.sum_apply, Pi.smul_apply]
  refine Finset.sum_congr rfl fun γ _ ↦ by ring

end CurvatureCalculus

/-! ### 2. Quadratic regression model expansions and SGD state closure -/

section QuadraticDynamics

variable {D P : ℕ}

private lemma quadraticModel_self (f₀ : Fin D → ℝ) (J₀ : Matrix (Fin D) (Fin P) ℝ)
    (Q : Fin D → Matrix (Fin P) (Fin P) ℝ) (θ₀ : Fin P → ℝ) :
    quadraticModel f₀ J₀ Q θ₀ θ₀ = f₀ := by
  simp [quadraticModel_apply]

private lemma quadraticJacobian_self (J₀ : Matrix (Fin D) (Fin P) ℝ)
    (Q : Fin D → Matrix (Fin P) (Fin P) ℝ) (θ₀ : Fin P → ℝ) :
    quadraticJacobian J₀ Q θ₀ θ₀ = J₀ := by
  simp [quadraticJacobian_apply]

theorem quadraticModel_eq_linearizedModel_of_Q_zero (f₀ : Fin D → ℝ)
    (J₀ : Matrix (Fin D) (Fin P) ℝ) (θ₀ θ : Fin P → ℝ) :
    quadraticModel f₀ J₀ 0 θ₀ θ = linearizedModel f₀ J₀ θ₀ θ := by
  have h0 : curvatureBilin (0 : Fin D → Matrix (Fin P) (Fin P) ℝ) (θ - θ₀) (θ - θ₀) = 0 := by
    ext β
    simp [curvatureBilin_apply]
  simp [quadraticModel_apply, linearizedModel_apply, h0]

theorem quadraticJacobian_add (J₀ : Matrix (Fin D) (Fin P) ℝ)
    (Q : Fin D → Matrix (Fin P) (Fin P) ℝ) (θ₀ θ δ : Fin P → ℝ) :
    quadraticJacobian J₀ Q θ₀ (θ + δ) - quadraticJacobian J₀ Q θ₀ θ = curvatureLeft Q δ := by
  simp only [quadraticJacobian_apply, add_sub_right_comm, curvatureLeft_add]
  abel

theorem quadraticModel_add (f₀ : Fin D → ℝ) (J₀ : Matrix (Fin D) (Fin P) ℝ)
    {Q : Fin D → Matrix (Fin P) (Fin P) ℝ} (hQ : ∀ β, (Q β).IsSymm)
    (θ₀ θ δ : Fin P → ℝ) :
    quadraticModel f₀ J₀ Q θ₀ (θ + δ) - quadraticModel f₀ J₀ Q θ₀ θ =
      quadraticJacobian J₀ Q θ₀ θ *ᵥ δ + (1 / 2 : ℝ) • curvatureBilin Q δ δ := by
  let d : Fin P → ℝ := θ - θ₀
  have hd : θ + δ - θ₀ = d + δ := by
    dsimp [d]
    abel
  have hlin : J₀ *ᵥ (d + δ) - J₀ *ᵥ d = J₀ *ᵥ δ := by
    rw [mulVec_add, add_sub_cancel_left]
  have hbil :
      curvatureBilin Q (d + δ) (d + δ) - curvatureBilin Q d d =
        (2 : ℝ) • curvatureBilin Q d δ + curvatureBilin Q δ δ := by
    rw [curvatureBilin_add_left, curvatureBilin_add_right, curvatureBilin_add_right,
      curvatureBilin_symm hQ δ d, two_smul]
    abel
  calc
    quadraticModel f₀ J₀ Q θ₀ (θ + δ) - quadraticModel f₀ J₀ Q θ₀ θ
        = (J₀ *ᵥ (d + δ) - J₀ *ᵥ d) +
            (1 / 2 : ℝ) • (curvatureBilin Q (d + δ) (d + δ) - curvatureBilin Q d d) := by
          simp only [quadraticModel_apply, hd, smul_sub]
          abel
    _ = J₀ *ᵥ δ + (1 / 2 : ℝ) • ((2 : ℝ) • curvatureBilin Q d δ + curvatureBilin Q δ δ) := by
          rw [hlin, hbil]
    _ = J₀ *ᵥ δ + curvatureBilin Q d δ + (1 / 2 : ℝ) • curvatureBilin Q δ δ := by
          rw [smul_add, smul_smul, one_div_mul_cancel (by norm_num), one_smul]
          abel
    _ = quadraticJacobian J₀ Q θ₀ θ *ᵥ δ + (1 / 2 : ℝ) • curvatureBilin Q δ δ := by
          rw [quadraticJacobian_apply, add_mulVec, curvatureLeft_mulVec]

theorem quadSgdParamSeq_state_closure (η : ℝ) (B : ℕ) (f₀ yTr : Fin D → ℝ)
    (J₀ : Matrix (Fin D) (Fin P) ℝ) {Q : Fin D → Matrix (Fin P) (Fin P) ℝ}
    (hQ : ∀ β, (Q β).IsSymm) (θ₀ : Fin P → ℝ)
    {Ω : Type*} (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (θInit : Fin P → ℝ)
    (t : ℕ) (ω : Ω) :
    (quadraticModel f₀ J₀ Q θ₀ (quadSgdParamSeq η B f₀ yTr J₀ Q θ₀ Pseq θInit t ω) - yTr,
      quadraticJacobian J₀ Q θ₀ (quadSgdParamSeq η B f₀ yTr J₀ Q θ₀ Pseq θInit t ω)) =
      quadSgdState η B Pseq (fun _ ↦ Q)
        (fun _ ↦ quadraticModel f₀ J₀ Q θ₀ θInit - yTr)
        (quadraticJacobian J₀ Q θ₀ θInit) t ω := by
  induction t with
  | zero =>
      simp [quadSgdParamSeq_zero, quadSgdState_zero]
  | succ t ih =>
      set θt := quadSgdParamSeq η B f₀ yTr J₀ Q θ₀ Pseq θInit t ω
      set zt := quadraticModel f₀ J₀ Q θ₀ θt - yTr
      set Jt := quadraticJacobian J₀ Q θ₀ θt
      set gt := Jtᵀ *ᵥ (Pseq t ω *ᵥ zt)
      have ih1 : zt = (quadSgdState η B Pseq (fun _ ↦ Q)
          (fun _ ↦ quadraticModel f₀ J₀ Q θ₀ θInit - yTr)
          (quadraticJacobian J₀ Q θ₀ θInit) t ω).1 := congrArg Prod.fst ih
      have ih2 : Jt = (quadSgdState η B Pseq (fun _ ↦ Q)
          (fun _ ↦ quadraticModel f₀ J₀ Q θ₀ θInit - yTr)
          (quadraticJacobian J₀ Q θ₀ θInit) t ω).2 := congrArg Prod.snd ih
      have hstep :
          quadSgdParamSeq η B f₀ yTr J₀ Q θ₀ Pseq θInit (t + 1) ω =
            θt + (-(η / (B : ℝ)) • gt) := by
        simp [quadSgdParamSeq_succ, θt, zt, Jt, gt, sub_eq_add_neg]
      have hz_eq :
          quadraticModel f₀ J₀ Q θ₀ (θt + (-(η / (B : ℝ)) • gt)) - yTr =
            zt - (η / (B : ℝ)) • ((Jt * Jtᵀ * Pseq t ω) *ᵥ zt) +
              (η ^ 2 / (2 * (B : ℝ) ^ 2)) • curvatureBilin Q gt gt := by
        have hdiff := quadraticModel_add f₀ J₀ hQ θ₀ θt (-(η / (B : ℝ)) • gt)
        have hz_sub :
            quadraticModel f₀ J₀ Q θ₀ (θt + (-(η / (B : ℝ)) • gt)) - yTr =
              zt + (quadraticModel f₀ J₀ Q θ₀ (θt + (-(η / (B : ℝ)) • gt)) -
                quadraticModel f₀ J₀ Q θ₀ θt) := by
          dsimp [zt]; abel
        rw [hz_sub, hdiff]
        have hJmul :
            Jt *ᵥ (-(η / (B : ℝ)) • gt) =
              -((η / (B : ℝ)) • ((Jt * Jtᵀ * Pseq t ω) *ᵥ zt)) := by
          rw [mulVec_smul, neg_smul]
          congr 1
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        have hbil_smul :
            (1 / 2 : ℝ) • curvatureBilin Q (-(η / (B : ℝ)) • gt) (-(η / (B : ℝ)) • gt) =
              (η ^ 2 / (2 * (B : ℝ) ^ 2)) • curvatureBilin Q gt gt := by
          rw [curvatureBilin_smul_left, curvatureBilin_smul_right, smul_smul, smul_smul]
          congr 1
          ring
        rw [hJmul, hbil_smul]
        abel
      have hJ_eq :
          quadraticJacobian J₀ Q θ₀ (θt + (-(η / (B : ℝ)) • gt)) =
            Jt - (η / (B : ℝ)) • curvatureLeft Q gt := by
        have hdiff := quadraticJacobian_add J₀ Q θ₀ θt (-(η / (B : ℝ)) • gt)
        have hJsub :
            quadraticJacobian J₀ Q θ₀ (θt + (-(η / (B : ℝ)) • gt)) =
              Jt + (quadraticJacobian J₀ Q θ₀ (θt + (-(η / (B : ℝ)) • gt)) - Jt) := by
          abel
        rw [hJsub, hdiff, curvatureLeft_smul, neg_smul, ← sub_eq_add_neg]
      rw [hstep]
      ext <;> simp only [quadSgdState_succ, ← ih1, ← ih2]
      · exact congrFun hz_eq _
      · exact congrFun (congrFun hJ_eq _) _

theorem quadSgdParamSeq_state_closure_self (η : ℝ) (B : ℕ) (f₀ yTr : Fin D → ℝ)
    (J₀ : Matrix (Fin D) (Fin P) ℝ) {Q : Fin D → Matrix (Fin P) (Fin P) ℝ}
    (hQ : ∀ β, (Q β).IsSymm) (θ₀ : Fin P → ℝ)
    {Ω : Type*} (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (t : ℕ) (ω : Ω) :
    (quadraticModel f₀ J₀ Q θ₀ (quadSgdParamSeq η B f₀ yTr J₀ Q θ₀ Pseq θ₀ t ω) - yTr,
      quadraticJacobian J₀ Q θ₀ (quadSgdParamSeq η B f₀ yTr J₀ Q θ₀ Pseq θ₀ t ω)) =
      quadSgdState η B Pseq (fun _ ↦ Q) (fun _ ↦ f₀ - yTr) J₀ t ω := by
  simpa only [quadraticModel_self, quadraticJacobian_self] using
    quadSgdParamSeq_state_closure η B f₀ yTr J₀ hQ θ₀ Pseq θ₀ t ω

end QuadraticDynamics

/-! ### 3. Spectral mode estimators and step-0 algebraic expansions -/

section StepZeroExpansions

variable {D P r : ℕ}

theorem approxSingularValue_zero {J₀ : Matrix (Fin D) (Fin P) ℝ}
    {w : Fin r → Fin D → ℝ} {v : Fin r → Fin P → ℝ} {σ : Fin r → ℝ}
    (hST : IsSingularTripleFamily J₀ w v σ) (α : Fin r) :
    approxSingularValue (w α) (v α) J₀ = σ α := by
  rw [isSingularTripleFamily_iff] at hST
  rcases hST with ⟨hw, _, hJv, _⟩
  simp only [approxSingularValue_apply, hJv α, dotProduct_smul, hw α α, ↓reduceIte,
    smul_eq_mul, mul_one]

theorem approxNtkEigenvalue_zero {J₀ : Matrix (Fin D) (Fin P) ℝ}
    {w : Fin r → Fin D → ℝ} {v : Fin r → Fin P → ℝ} {σ : Fin r → ℝ}
    (hST : IsSingularTripleFamily J₀ w v σ) (α : Fin r) :
    approxNtkEigenvalue (w α) J₀ = (σ α) ^ 2 := by
  rw [isSingularTripleFamily_iff] at hST
  rcases hST with ⟨_, hv, _, hJw⟩
  rw [approxNtkEigenvalue_apply, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hJw α]
  simp only [dotProduct_smul, smul_dotProduct, hv α α, ↓reduceIte, smul_eq_mul, mul_one, sq]

private lemma quadSgdState_one_z (η : ℝ) (B : ℕ) {Ω : Type*}
    (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ)
    (Q : Ω → Fin D → Matrix (Fin P) (Fin P) ℝ)
    (z₀ : Ω → Fin D → ℝ) (J₀ : Matrix (Fin D) (Fin P) ℝ) (ω : Ω) :
    (quadSgdState η B Pseq Q z₀ J₀ 1 ω).1 =
      z₀ ω - (η / (B : ℝ)) • ((J₀ * J₀ᵀ * Pseq 0 ω) *ᵥ z₀ ω) +
        (η ^ 2 / (2 * (B : ℝ) ^ 2)) •
          curvatureBilin (Q ω) (J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω)) (J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω)) := by
  simp [quadSgdState_succ, quadSgdState_zero]

private lemma quadSgdState_one_J (η : ℝ) (B : ℕ) {Ω : Type*}
    (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ)
    (Q : Ω → Fin D → Matrix (Fin P) (Fin P) ℝ)
    (z₀ : Ω → Fin D → ℝ) (J₀ : Matrix (Fin D) (Fin P) ℝ) (ω : Ω) :
    (quadSgdState η B Pseq Q z₀ J₀ 1 ω).2 =
      J₀ - (η / (B : ℝ)) • curvatureLeft (Q ω) (J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω)) := by
  simp [quadSgdState_succ, quadSgdState_zero]

theorem discreteFirstDeriv_approxNtkEigenvalue_zero (η : ℝ) (B : ℕ) {Ω : Type*}
    (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ)
    (Q : Ω → Fin D → Matrix (Fin P) (Fin P) ℝ)
    (z₀ : Ω → Fin D → ℝ) {J₀ : Matrix (Fin D) (Fin P) ℝ}
    {w : Fin r → Fin D → ℝ} {v : Fin r → Fin P → ℝ} {σ : Fin r → ℝ}
    (hST : IsSingularTripleFamily J₀ w v σ)
    {M : Fin r → Ω → Matrix (Fin P) (Fin P) ℝ} {ω : Ω}
    (hQ : Q ω = curvatureFromModes w (fun γ ↦ M γ ω))
    {α : Fin r} (hM : (M α ω).IsSymm) :
    let g₀ := J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω)
    discreteFirstDeriv
        (fun t ↦ approxNtkEigenvalue (w α) (quadSgdState η B Pseq Q z₀ J₀ t ω).2) 0 =
      -2 * (η / (B : ℝ)) * σ α * (g₀ ⬝ᵥ (M α ω *ᵥ v α)) +
        (η / (B : ℝ)) ^ 2 * ((M α ω *ᵥ g₀) ⬝ᵥ (M α ω *ᵥ g₀)) := by
  intro g₀
  have hST' := (isSingularTripleFamily_iff J₀ w v σ).mp hST
  have hJ1 :
      (quadSgdState η B Pseq Q z₀ J₀ 1 ω).2ᵀ *ᵥ w α =
        σ α • v α - (η / (B : ℝ)) • (M α ω *ᵥ g₀) := by
    rw [quadSgdState_one_J, transpose_sub, transpose_smul, sub_mulVec, smul_mulVec,
      hST'.2.2.2 α, Matrix.mulVec_transpose, hQ,
      vecMul_curvatureLeft_fromModes_of_isSymm hST'.1 hM g₀]
  have hlam1 :
      approxNtkEigenvalue (w α) (quadSgdState η B Pseq Q z₀ J₀ 1 ω).2 =
        ((quadSgdState η B Pseq Q z₀ J₀ 1 ω).2ᵀ *ᵥ w α) ⬝ᵥ
          ((quadSgdState η B Pseq Q z₀ J₀ 1 ω).2ᵀ *ᵥ w α) := by
    rw [approxNtkEigenvalue_apply, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
  have hmid₁ : v α ⬝ᵥ (M α ω *ᵥ g₀) = g₀ ⬝ᵥ (M α ω *ᵥ v α) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]
  have hmid₂ : (M α ω *ᵥ g₀) ⬝ᵥ v α = g₀ ⬝ᵥ (M α ω *ᵥ v α) := by
    rw [dotProduct_comm, hmid₁]
  rw [discreteFirstDeriv_apply, hlam1, hJ1, quadSgdState_zero, approxNtkEigenvalue_zero hST α]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    hST'.2.1 α α, ↓reduceIte, mul_one, hmid₁, hmid₂]
  ring

theorem quadSgdState_secondDeriv_J (η : ℝ) (B : ℕ) {Ω : Type*}
    (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ)
    (Q : Ω → Fin D → Matrix (Fin P) (Fin P) ℝ)
    (z₀ : Ω → Fin D → ℝ) (J₀ : Matrix (Fin D) (Fin P) ℝ) (ω : Ω) :
    let z₁ := (quadSgdState η B Pseq Q z₀ J₀ 1 ω).1
    let J₁ := (quadSgdState η B Pseq Q z₀ J₀ 1 ω).2
    (quadSgdState η B Pseq Q z₀ J₀ 2 ω).2 - 2 • J₁ + J₀ =
      -(η / (B : ℝ)) • (
        curvatureLeft (Q ω) ((J₁ - J₀)ᵀ *ᵥ (Pseq 1 ω *ᵥ z₀ ω)) +
        curvatureLeft (Q ω) (J₀ᵀ *ᵥ (Pseq 1 ω *ᵥ (z₁ - z₀ ω))) +
        curvatureLeft (Q ω) ((J₁ - J₀)ᵀ *ᵥ (Pseq 1 ω *ᵥ (z₁ - z₀ ω))) +
        curvatureLeft (Q ω) (J₀ᵀ *ᵥ ((Pseq 1 ω - Pseq 0 ω) *ᵥ z₀ ω))) := by
  intro z₁ J₁
  have hJ2 : (quadSgdState η B Pseq Q z₀ J₀ 2 ω).2 =
      J₁ - (η / (B : ℝ)) • curvatureLeft (Q ω) (J₁ᵀ *ᵥ (Pseq 1 ω *ᵥ z₁)) := by
    simp [quadSgdState_succ, z₁, J₁]
  have hJ1' : J₁ = J₀ - (η / (B : ℝ)) • curvatureLeft (Q ω) (J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω)) :=
    quadSgdState_one_J η B Pseq Q z₀ J₀ ω
  have hdiff :
      (quadSgdState η B Pseq Q z₀ J₀ 2 ω).2 - 2 • J₁ + J₀ =
        -(η / (B : ℝ)) • (
          curvatureLeft (Q ω) (J₁ᵀ *ᵥ (Pseq 1 ω *ᵥ z₁)) -
          curvatureLeft (Q ω) (J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω))) := by
    have h2 : J₁ - (η / (B : ℝ)) • curvatureLeft (Q ω) (J₁ᵀ *ᵥ (Pseq 1 ω *ᵥ z₁)) -
        2 • J₁ + J₀ =
        -((η / (B : ℝ)) • curvatureLeft (Q ω) (J₁ᵀ *ᵥ (Pseq 1 ω *ᵥ z₁))) - (J₁ - J₀) := by
      rw [two_smul]
      abel
    rw [hJ2, h2]
    conv_lhs => rhs; rw [hJ1']
    rw [sub_sub_cancel_left, neg_sub_neg, smul_sub, neg_smul, neg_smul]
    abel
  have hvec :
      J₁ᵀ *ᵥ (Pseq 1 ω *ᵥ z₁) - J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω) =
        (J₁ - J₀)ᵀ *ᵥ (Pseq 1 ω *ᵥ z₀ ω) +
        J₀ᵀ *ᵥ (Pseq 1 ω *ᵥ (z₁ - z₀ ω)) +
        (J₁ - J₀)ᵀ *ᵥ (Pseq 1 ω *ᵥ (z₁ - z₀ ω)) +
        J₀ᵀ *ᵥ ((Pseq 1 ω - Pseq 0 ω) *ᵥ z₀ ω) := by
    have hJsplit : J₁ = J₀ + (J₁ - J₀) := by abel
    have hzsplit : z₁ = z₀ ω + (z₁ - z₀ ω) := by abel
    conv_lhs => lhs; rw [hJsplit, hzsplit]
    simp only [transpose_add, add_mulVec, mulVec_add, sub_mulVec, mulVec_sub]
    abel
  rw [hdiff, ← curvatureLeft_sub, hvec, curvatureLeft_add, curvatureLeft_add, curvatureLeft_add]

theorem quadSgdState_secondDeriv_J_poly (η : ℝ) (B : ℕ) {Ω : Type*}
    (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ)
    (Q : Ω → Fin D → Matrix (Fin P) (Fin P) ℝ)
    (z₀ : Ω → Fin D → ℝ) (J₀ : Matrix (Fin D) (Fin P) ℝ) (ω : Ω) :
    let g₀ := J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω)
    let P₀ := Pseq 0 ω
    let P₁ := Pseq 1 ω
    let Qω := Q ω
    (quadSgdState η B Pseq Q z₀ J₀ 2 ω).2 -
        2 • (quadSgdState η B Pseq Q z₀ J₀ 1 ω).2 + J₀ =
      (-(η / (B : ℝ))) • curvatureLeft Qω (J₀ᵀ *ᵥ ((P₁ - P₀) *ᵥ z₀ ω)) +
      (η / (B : ℝ)) ^ 2 •
        (curvatureLeft Qω ((curvatureLeft Qω g₀)ᵀ *ᵥ (P₁ *ᵥ z₀ ω)) +
         curvatureLeft Qω (J₀ᵀ *ᵥ (P₁ *ᵥ (J₀ *ᵥ g₀)))) -
      (η / (B : ℝ)) ^ 3 •
        (curvatureLeft Qω ((curvatureLeft Qω g₀)ᵀ *ᵥ (P₁ *ᵥ (J₀ *ᵥ g₀))) +
         (1 / 2 : ℝ) • curvatureLeft Qω (J₀ᵀ *ᵥ (P₁ *ᵥ curvatureBilin Qω g₀ g₀))) +
      ((η / (B : ℝ)) ^ 4 / 2) •
        curvatureLeft Qω ((curvatureLeft Qω g₀)ᵀ *ᵥ (P₁ *ᵥ curvatureBilin Qω g₀ g₀)) := by
  intro g₀ P₀ P₁ Qω
  set c : ℝ := η / (B : ℝ)
  set z₁ := (quadSgdState η B Pseq Q z₀ J₀ 1 ω).1
  set J₁ := (quadSgdState η B Pseq Q z₀ J₀ 1 ω).2
  have hJ : J₁ - J₀ = (-c) • curvatureLeft Qω g₀ := by
    dsimp [J₁, c]
    rw [sub_sub_cancel_left, neg_smul]
  have hz : z₁ - z₀ ω =
      (-c) • (J₀ *ᵥ g₀) + (c ^ 2 / 2) • curvatureBilin Qω g₀ g₀ := by
    dsimp [z₁, c]
    have h1 : (J₀ * J₀ᵀ * P₀) *ᵥ z₀ ω = J₀ *ᵥ g₀ := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have h2 : η ^ 2 / (2 * (B : ℝ) ^ 2) = c ^ 2 / 2 := by
      dsimp [c]; ring
    rw [h1, h2, neg_smul]
    dsimp [g₀, Qω]
    abel
  have hT1 :
      curvatureLeft Qω ((J₁ - J₀)ᵀ *ᵥ (P₁ *ᵥ z₀ ω)) =
        (-c) • curvatureLeft Qω ((curvatureLeft Qω g₀)ᵀ *ᵥ (P₁ *ᵥ z₀ ω)) := by
    rw [hJ, transpose_smul, smul_mulVec, curvatureLeft_smul]
  have hT2 :
      curvatureLeft Qω (J₀ᵀ *ᵥ (P₁ *ᵥ (z₁ - z₀ ω))) =
        (-c) • curvatureLeft Qω (J₀ᵀ *ᵥ (P₁ *ᵥ (J₀ *ᵥ g₀))) +
          (c ^ 2 / 2) • curvatureLeft Qω (J₀ᵀ *ᵥ (P₁ *ᵥ curvatureBilin Qω g₀ g₀)) := by
    rw [hz, mulVec_add, mulVec_smul, mulVec_smul, mulVec_add, mulVec_smul, mulVec_smul,
      curvatureLeft_add, curvatureLeft_smul, curvatureLeft_smul]
  have hT3 :
      curvatureLeft Qω ((J₁ - J₀)ᵀ *ᵥ (P₁ *ᵥ (z₁ - z₀ ω))) =
        c ^ 2 • curvatureLeft Qω ((curvatureLeft Qω g₀)ᵀ *ᵥ (P₁ *ᵥ (J₀ *ᵥ g₀))) +
          (-(c ^ 3 / 2)) •
            curvatureLeft Qω ((curvatureLeft Qω g₀)ᵀ *ᵥ (P₁ *ᵥ curvatureBilin Qω g₀ g₀)) := by
    rw [hJ, hz, transpose_smul, mulVec_add, mulVec_smul, mulVec_smul,
      smul_mulVec, mulVec_add, mulVec_smul, mulVec_smul, smul_add, smul_smul, smul_smul,
      curvatureLeft_add, curvatureLeft_smul, curvatureLeft_smul]
    congr 2 <;> ring
  rw [quadSgdState_secondDeriv_J, show (Q ω) = Qω from rfl, hT1, hT2, hT3]
  simp only [smul_add, smul_smul]
  have hpow2 : (-c) * (-c) = c ^ 2 := by ring
  have hpow3a : (-c) * (c ^ 2 / 2) = -(c ^ 3 * (1 / 2 : ℝ)) := by ring
  have hpow3b : (-c) * c ^ 2 = -(c ^ 3) := by ring
  have hpow4 : (-c) * -(c ^ 3 / 2) = c ^ 4 / 2 := by ring
  rw [hpow2, hpow3a, hpow3b, hpow4, neg_smul, neg_smul]
  abel

theorem discreteSecondDeriv_approxSingularValue_zero_poly (η : ℝ) (B : ℕ) {Ω : Type*}
    (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ)
    (Q : Ω → Fin D → Matrix (Fin P) (Fin P) ℝ)
    (z₀ : Ω → Fin D → ℝ) (J₀ : Matrix (Fin D) (Fin P) ℝ)
    (w' : Fin D → ℝ) (v' : Fin P → ℝ) (ω : Ω) :
    let g₀ := J₀ᵀ *ᵥ (Pseq 0 ω *ᵥ z₀ ω)
    let P₀ := Pseq 0 ω
    let P₁ := Pseq 1 ω
    let Qω := Q ω
    let φ : (Fin P → ℝ) → ℝ := fun u ↦ w' ⬝ᵥ curvatureBilin Qω u v'
    let c₁ : ℝ := -(B : ℝ)⁻¹ * φ (J₀ᵀ *ᵥ ((P₁ - P₀) *ᵥ z₀ ω))
    let c₂ : ℝ := ((B : ℝ) ^ 2)⁻¹ *
      (φ ((curvatureLeft Qω g₀)ᵀ *ᵥ (P₁ *ᵥ z₀ ω)) + φ (J₀ᵀ *ᵥ (P₁ *ᵥ (J₀ *ᵥ g₀))))
    let c₃ : ℝ := -((B : ℝ) ^ 3)⁻¹ *
      (φ ((curvatureLeft Qω g₀)ᵀ *ᵥ (P₁ *ᵥ (J₀ *ᵥ g₀))) +
        (1 / 2 : ℝ) * φ (J₀ᵀ *ᵥ (P₁ *ᵥ curvatureBilin Qω g₀ g₀)))
    let c₄ : ℝ := (2 * (B : ℝ) ^ 4)⁻¹ *
      φ ((curvatureLeft Qω g₀)ᵀ *ᵥ (P₁ *ᵥ curvatureBilin Qω g₀ g₀))
    discreteSecondDeriv
      (fun t ↦ approxSingularValue w' v' (quadSgdState η B Pseq Q z₀ J₀ t ω).2) 0 =
      c₁ * η + c₂ * η ^ 2 + c₃ * η ^ 3 + c₄ * η ^ 4 := by
  intro g₀ P₀ P₁ Qω φ c₁ c₂ c₃ c₄
  have hderiv :
      discreteSecondDeriv
          (fun t ↦ approxSingularValue w' v' (quadSgdState η B Pseq Q z₀ J₀ t ω).2) 0 =
        w' ⬝ᵥ (((quadSgdState η B Pseq Q z₀ J₀ 2 ω).2 -
          2 • (quadSgdState η B Pseq Q z₀ J₀ 1 ω).2 + J₀) *ᵥ v') := by
    simp only [discreteSecondDeriv_apply, approxSingularValue_apply, quadSgdState_zero,
      add_mulVec, sub_mulVec, two_smul, dotProduct_add, dotProduct_sub]
    ring
  rw [hderiv, quadSgdState_secondDeriv_J_poly]
  dsimp only [g₀, P₀, P₁, Qω, φ, c₁, c₂, c₃, c₄]
  simp only [add_mulVec, sub_mulVec, smul_mulVec, curvatureLeft_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  ring

end StepZeroExpansions

/-! ### 4. Fréchet derivative bridges for linearized, quadratic, and MSE objectives -/

section FrechetDerivatives

private lemma isLittleO_nhds_zero_of_norm_le_mul_sq {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f : E → F} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x : E, ‖f x‖ ≤ C * ‖x‖ ^ 2) :
    f =o[nhds (0 : E)] fun x ↦ x := by
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  refine Metric.eventually_nhds_iff.mpr ⟨c / (C + 1), by positivity, fun {x} hx ↦ ?_⟩
  rw [dist_zero_right] at hx
  have hx' : C * ‖x‖ ≤ c := by
    calc
      C * ‖x‖ ≤ (C + 1) * ‖x‖ := by gcongr; linarith
      _ ≤ (C + 1) * (c / (C + 1)) := by gcongr
      _ = c := mul_div_cancel₀ c (by positivity)
  calc
    ‖f x‖ ≤ C * ‖x‖ ^ 2 := hf x
    _ = C * ‖x‖ * ‖x‖ := by ring
    _ ≤ c * ‖x‖ := by gcongr

private lemma abs_dotProduct_mulVec_self_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    |v ⬝ᵥ (M *ᵥ v)| ≤ (∑ i : Fin n, ∑ j : Fin n, |M i j|) * ‖v‖ ^ 2 := by
  calc
    |v ⬝ᵥ (M *ᵥ v)| = |∑ i : Fin n, ∑ j : Fin n, v i * (M i j * v j)| := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, |v i * (M i j * v j)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
        Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, |M i j| * ‖v‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_mul, abs_mul, sq, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_le_pi_norm v i) (norm_le_pi_norm v j)
        (abs_nonneg _) (norm_nonneg v)) (abs_nonneg _)
    _ = (∑ i : Fin n, ∑ j : Fin n, |M i j|) * ‖v‖ ^ 2 := by simp only [← Finset.sum_mul]

/-- Fréchet derivative of the first-order linearized model
$\mathbf{f}_0 + \mathbf{J}(\boldsymbol{\theta} - \boldsymbol{\theta}_0)$. -/
theorem linearizedModel_hasFDerivAt {D P : ℕ} (f₀ : Fin D → ℝ) (J : Matrix (Fin D) (Fin P) ℝ)
    (θ₀ θ : Fin P → ℝ) :
    HasFDerivAt (linearizedModel f₀ J θ₀) (Matrix.toLin' J).toContinuousLinearMap θ := by
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
  have hzero :
      (fun δ : Fin P → ℝ ↦
        linearizedModel f₀ J θ₀ (θ + δ) - linearizedModel f₀ J θ₀ θ -
          (Matrix.toLin' J).toContinuousLinearMap δ) = fun _ ↦ 0 := by
    ext δ β
    have hlin : J *ᵥ (θ + δ - θ₀) = J *ᵥ (θ - θ₀) + J *ᵥ δ := by
      rw [show θ + δ - θ₀ = (θ - θ₀) + δ by abel, mulVec_add]
    simp [linearizedModel_apply, hlin]
  rw [hzero]
  exact Asymptotics.isLittleO_zero _ _

/-- Fréchet derivative of the quadratic regression model when each curvature slice
$\mathbf{Q}_\beta$ is symmetric, identifying
$\mathrm{D}\mathbf{f}_{\mathrm{quad}}(\boldsymbol{\theta}) = \mathbf{J}(\boldsymbol{\theta})$. -/
theorem quadraticModel_hasFDerivAt {D P : ℕ} (f₀ : Fin D → ℝ) (J₀ : Matrix (Fin D) (Fin P) ℝ)
    {Q : Fin D → Matrix (Fin P) (Fin P) ℝ} (hQ : ∀ β, (Q β).IsSymm) (θ₀ θ : Fin P → ℝ) :
    HasFDerivAt (quadraticModel f₀ J₀ Q θ₀)
      (Matrix.toLin' (quadraticJacobian J₀ Q θ₀ θ)).toContinuousLinearMap θ := by
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
  have hrem :
      (fun δ : Fin P → ℝ ↦
        quadraticModel f₀ J₀ Q θ₀ (θ + δ) - quadraticModel f₀ J₀ Q θ₀ θ -
          (Matrix.toLin' (quadraticJacobian J₀ Q θ₀ θ)).toContinuousLinearMap δ) =
        fun δ ↦ (1 / 2 : ℝ) • curvatureBilin Q δ δ := by
    funext δ
    rw [quadraticModel_add f₀ J₀ hQ θ₀ θ δ]
    ext β
    simp [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, add_mulVec]
  rw [hrem]
  set C : ℝ := (1 / 2 : ℝ) * ∑ β : Fin D, ∑ i : Fin P, ∑ j : Fin P, |Q β i j|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine isLittleO_nhds_zero_of_norm_le_mul_sq hC fun δ ↦ ?_
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro β
  rw [Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul, curvatureBilin_apply, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hsum :
      ∑ i : Fin P, ∑ j : Fin P, |Q β i j| ≤
        ∑ β' : Fin D, ∑ i : Fin P, ∑ j : Fin P, |Q β' i j| :=
    Finset.single_le_sum (f := fun β' ↦ ∑ i : Fin P, ∑ j : Fin P, |Q β' i j|)
      (fun β' _ ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
      (Finset.mem_univ β)
  calc
    (1 / 2 : ℝ) * |δ ⬝ᵥ (Q β *ᵥ δ)|
        ≤ ((1 / 2 : ℝ) * ∑ i : Fin P, ∑ j : Fin P, |Q β i j|) * ‖δ‖ ^ 2 := by
          linarith [mul_le_mul_of_nonneg_left (abs_dotProduct_mulVec_self_le (Q β) δ)
            (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    _ ≤ C * ‖δ‖ ^ 2 := by dsimp [C]; gcongr

private lemma minibatchMseLoss_hasFDerivAt {D : ℕ} (B : ℕ)
    {Pmat : Matrix (Fin D) (Fin D) ℝ} (hPmat : Pmat.IsSymm) (z : Fin D → ℝ) :
    HasFDerivAt (minibatchMseLoss B Pmat)
      ((1 / (B : ℝ)) • (dotProductBilin ℝ ℝ z ∘ₗ Matrix.toLin' Pmat)).toContinuousLinearMap
      z := by
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
  have hcoeff : (1 / (2 * (B : ℝ))) * 2 = 1 / (B : ℝ) := by
    by_cases hB : (B : ℝ) = 0 <;> [simp [hB]; field_simp]
  have hrem :
      (fun h : Fin D → ℝ ↦
        minibatchMseLoss B Pmat (z + h) - minibatchMseLoss B Pmat z -
          ((1 / (B : ℝ)) •
            (dotProductBilin ℝ ℝ z ∘ₗ Matrix.toLin' Pmat)).toContinuousLinearMap h) =
        fun h ↦ (1 / (2 * (B : ℝ))) * (h ⬝ᵥ (Pmat *ᵥ h)) := by
    ext h
    have hsymm : h ⬝ᵥ (Pmat *ᵥ z) = z ⬝ᵥ (Pmat *ᵥ h) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hPmat.eq, dotProduct_comm]
    simp only [minibatchMseLoss_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply,
      LinearMap.comp_apply, dotProductBilin_apply_apply, Matrix.toLin'_apply, smul_eq_mul,
      add_dotProduct, dotProduct_add, mulVec_add, hsymm]
    linear_combination (z ⬝ᵥ (Pmat *ᵥ h)) * hcoeff
  rw [hrem]
  set C : ℝ := |1 / (2 * (B : ℝ))| * ∑ i : Fin D, ∑ j : Fin D, |Pmat i j|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine isLittleO_nhds_zero_of_norm_le_mul_sq hC fun h ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  dsimp [C]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_dotProduct_mulVec_self_le Pmat h) (abs_nonneg _)

/-- Fréchet derivative of the full-dataset MSE loss
$\mathcal{L}(\boldsymbol{\theta}) = \frac{1}{2D}\|\mathbf{f}(\boldsymbol{\theta}) -
\mathbf{y}_{\mathrm{tr}}\|_2^2$ via the chain rule. -/
theorem mseLoss_hasFDerivAt {D P : ℕ} {f : (Fin P → ℝ) → (Fin D → ℝ)}
    {L : (Fin P → ℝ) →L[ℝ] (Fin D → ℝ)} {θ : Fin P → ℝ}
    (hf : HasFDerivAt f L θ) (yTr : Fin D → ℝ) :
    HasFDerivAt (mseLoss f yTr)
      ((1 / (D : ℝ)) •
        (dotProductBilin ℝ ℝ (f θ - yTr) ∘ₗ L.toLinearMap)).toContinuousLinearMap
      θ := by
  have hcomp := (minibatchMseLoss_hasFDerivAt D (Matrix.isSymm_one : (1 : Matrix _ _ ℝ).IsSymm)
    (f θ - yTr)).comp θ (hf.sub_const yTr)
  have heq :
      mseLoss f yTr =ᶠ[nhds θ] fun θ' ↦ minibatchMseLoss D (1 : Matrix (Fin D) (Fin D) ℝ)
        (f θ' - yTr) :=
    Filter.Eventually.of_forall fun θ' ↦ by simp [mseLoss_apply, minibatchMseLoss_apply]
  refine (hcomp.congr_of_eventuallyEq heq).congr_fderiv ?_
  ext δ
  simp

/-- Fréchet derivative of the minibatch MSE loss
$\boldsymbol{\theta}' \mapsto \mathcal{L}_{\mathrm{mb}}(\mathbf{f}(\boldsymbol{\theta}') -
\mathbf{y}_{\mathrm{tr}})$ for a symmetric minibatch matrix $\mathbf{P}$. -/
theorem minibatchMseLoss_comp_hasFDerivAt {D P : ℕ} (B : ℕ)
    {Pmat : Matrix (Fin D) (Fin D) ℝ} (hPmat : Pmat.IsSymm)
    {f : (Fin P → ℝ) → (Fin D → ℝ)} {L : (Fin P → ℝ) →L[ℝ] (Fin D → ℝ)} {θ : Fin P → ℝ}
    (hf : HasFDerivAt f L θ) (yTr : Fin D → ℝ) :
    HasFDerivAt (fun θ' ↦ minibatchMseLoss B Pmat (f θ' - yTr))
      ((1 / (B : ℝ)) •
        (dotProductBilin ℝ ℝ (f θ - yTr) ∘ₗ Matrix.toLin' Pmat ∘ₗ
          L.toLinearMap)).toContinuousLinearMap
      θ := by
  have hcomp := (minibatchMseLoss_hasFDerivAt B hPmat (f θ - yTr)).comp θ (hf.sub_const yTr)
  refine hcomp.congr_fderiv ?_
  ext δ
  rfl

/-- Fréchet derivative of the minibatch MSE loss on the quadratic regression model, matching the
SGD update gradient $\frac{1}{B}\mathbf{J}(\boldsymbol{\theta})^\top \mathbf{P}
(\mathbf{f}_{\mathrm{quad}}(\boldsymbol{\theta}) - \mathbf{y}_{\mathrm{tr}})$. -/
theorem quadraticModel_minibatchMseLoss_hasFDerivAt {D P : ℕ} (B : ℕ)
    (f₀ yTr : Fin D → ℝ) (J₀ : Matrix (Fin D) (Fin P) ℝ)
    {Q : Fin D → Matrix (Fin P) (Fin P) ℝ} (hQ : ∀ β, (Q β).IsSymm)
    {Pmat : Matrix (Fin D) (Fin D) ℝ} (hPmat : Pmat.IsSymm) (θ₀ θ : Fin P → ℝ) :
    HasFDerivAt (fun θ' ↦ minibatchMseLoss B Pmat (quadraticModel f₀ J₀ Q θ₀ θ' - yTr))
      (dotProductBilin ℝ ℝ
        ((1 / (B : ℝ)) •
          ((quadraticJacobian J₀ Q θ₀ θ)ᵀ *ᵥ
            (Pmat *ᵥ (quadraticModel f₀ J₀ Q θ₀ θ - yTr))))).toContinuousLinearMap
      θ := by
  have hcomp := minibatchMseLoss_comp_hasFDerivAt B hPmat
    (quadraticModel_hasFDerivAt f₀ J₀ hQ θ₀ θ) yTr
  refine hcomp.congr_fderiv ?_
  ext δ
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply, LinearMap.comp_apply,
    dotProductBilin_apply_apply, Matrix.toLin'_apply, ContinuousLinearMap.coe_coe,
    smul_eq_mul, smul_dotProduct]
  congr 1
  rw [dotProduct_mulVec, ← mulVec_transpose, hPmat.eq, dotProduct_mulVec, ← mulVec_transpose]

end FrechetDerivatives

end Papers.arxiv_2404_19261
