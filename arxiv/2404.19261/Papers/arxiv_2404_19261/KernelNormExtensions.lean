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

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2404_19261.Defs
public import Papers.arxiv_2404_19261.MinibatchMoments
public import Papers.arxiv_2404_19261.KernelNormSpectral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Extensions of the Noise Kernel Norm: Momentum, $L^2$ Regularization, and Non-MSE Losses

Formalizes Appendices A.5 (`app:s_eos_mom`), A.6 (`app:s_eos_l2`), and A.7 (`app:non_mse_loss`)
of Agarwala–Pennington (`arXiv:2404.19261v1`, `sgd_eos.tex:1689-2014`), proved under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2404_19261

open Matrix MeasureTheory ProbabilityTheory Filter Polynomial
open scoped BigOperators MatrixOrder

/-! ### Appendix A.5: Momentum (`app:s_eos_mom`) -/

/-- Parameter-space Heavy-Ball momentum SGD trajectory $(\boldsymbol{\theta}_t, \mathbf{v}_t)$.
Note: `sgd_eos.tex:1702` prints $\mathbf{v}_t$ while `L1714–1774` use $\mathbf{v}_{t+1}$, and
`L1706` writes $-\mathbf{J}\mathbf{J}^\top\mathbf{P}_t\mathbf{z}_t$ matching
$\mathbf{u}_t = \mathbf{J}\mathbf{v}_t$. -/
noncomputable def momentumSgdParamSeq {D P : ℕ} (μ η : ℝ) (f₀ yTr : Fin D → ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) (θ₀ : Fin P → ℝ) {Ω : Type*}
    (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (θInit vInit : Fin P → ℝ) :
    ℕ → Ω → (Fin P → ℝ) × (Fin P → ℝ)
  | 0, _ => (θInit, vInit)
  | t + 1, ω =>
      let st := momentumSgdParamSeq μ η f₀ yTr J θ₀ Pseq θInit vInit t ω
      let vNext := μ • st.2 - Jᵀ *ᵥ (Pseq t ω *ᵥ (linearizedModel f₀ J θ₀ st.1 - yTr))
      (st.1 + η • vNext, vNext)

@[simp] theorem momentumSgdParamSeq_zero {D P : ℕ} (μ η : ℝ) (f₀ yTr : Fin D → ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) (θ₀ : Fin P → ℝ) {Ω : Type*}
    (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (θInit vInit : Fin P → ℝ) (ω : Ω) :
    momentumSgdParamSeq μ η f₀ yTr J θ₀ Pseq θInit vInit 0 ω = (θInit, vInit) := by rfl

@[simp] theorem momentumSgdParamSeq_succ {D P : ℕ} (μ η : ℝ) (f₀ yTr : Fin D → ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) (θ₀ : Fin P → ℝ) {Ω : Type*}
    (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (θInit vInit : Fin P → ℝ) (t : ℕ) (ω : Ω) :
    momentumSgdParamSeq μ η f₀ yTr J θ₀ Pseq θInit vInit (t + 1) ω =
      let st := momentumSgdParamSeq μ η f₀ yTr J θ₀ Pseq θInit vInit t ω
      let vNext := μ • st.2 - Jᵀ *ᵥ (Pseq t ω *ᵥ (linearizedModel f₀ J θ₀ st.1 - yTr))
      (st.1 + η • vNext, vNext) := by rfl

/-- Closed function-space momentum SGD state $(\mathbf{z}_t, \mathbf{u}_t)$. -/
noncomputable def momentumSgdState {D P : ℕ} (μ η : ℝ) (J : Matrix (Fin D) (Fin P) ℝ)
    {Ω : Type*} (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (z₀ u₀ : Fin D → ℝ) :
    ℕ → Ω → (Fin D → ℝ) × (Fin D → ℝ)
  | 0, _ => (z₀, u₀)
  | t + 1, ω =>
      let st := momentumSgdState μ η J Pseq z₀ u₀ t ω
      let uNext := μ • st.2 - J *ᵥ (Jᵀ *ᵥ (Pseq t ω *ᵥ st.1))
      (st.1 + η • uNext, uNext)

@[simp] theorem momentumSgdState_zero {D P : ℕ} (μ η : ℝ) (J : Matrix (Fin D) (Fin P) ℝ)
    {Ω : Type*} (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (z₀ u₀ : Fin D → ℝ) (ω : Ω) :
    momentumSgdState μ η J Pseq z₀ u₀ 0 ω = (z₀, u₀) := by rfl

@[simp] theorem momentumSgdState_succ {D P : ℕ} (μ η : ℝ) (J : Matrix (Fin D) (Fin P) ℝ)
    {Ω : Type*} (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (z₀ u₀ : Fin D → ℝ) (t : ℕ) (ω : Ω) :
    momentumSgdState μ η J Pseq z₀ u₀ (t + 1) ω =
      let st := momentumSgdState μ η J Pseq z₀ u₀ t ω
      let uNext := μ • st.2 - J *ᵥ (Jᵀ *ᵥ (Pseq t ω *ᵥ st.1))
      (st.1 + η • uNext, uNext) := by rfl

/-- Function-space closure of `momentumSgdParamSeq` onto `momentumSgdState`. -/
theorem momentumSgdParamSeq_residual_closure {D P : ℕ} (μ η : ℝ) (f₀ yTr : Fin D → ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) (θ₀ : Fin P → ℝ) {Ω : Type*}
    (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (θInit vInit : Fin P → ℝ) (t : ℕ) (ω : Ω) :
    let st := momentumSgdParamSeq μ η f₀ yTr J θ₀ Pseq θInit vInit t ω
    (linearizedModel f₀ J θ₀ st.1 - yTr, J *ᵥ st.2) =
      momentumSgdState μ η J Pseq
        (linearizedModel f₀ J θ₀ θInit - yTr) (J *ᵥ vInit) t ω := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨hz, hu⟩ := Prod.mk.inj ih
    simp only [momentumSgdParamSeq_succ, momentumSgdState_succ, Prod.mk.injEq]
    set stP := momentumSgdParamSeq μ η f₀ yTr J θ₀ Pseq θInit vInit t ω
    set stS := momentumSgdState μ η J Pseq
      (linearizedModel f₀ J θ₀ θInit - yTr) (J *ᵥ vInit) t ω
    have hv : J *ᵥ (μ • stP.2 - Jᵀ *ᵥ (Pseq t ω *ᵥ (linearizedModel f₀ J θ₀ stP.1 - yTr))) =
        μ • stS.2 - J *ᵥ (Jᵀ *ᵥ (Pseq t ω *ᵥ stS.1)) := by
      rw [← hz, Matrix.mulVec_sub, Matrix.mulVec_smul, hu]
    refine ⟨?_, hv⟩
    simp only [linearizedModel_apply] at hz hv ⊢
    rw [add_sub_right_comm _ _ θ₀, Matrix.mulVec_add, Matrix.mulVec_smul, hv]
    ext i; have hzi := congrFun hz i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hzi ⊢; linarith

/-- Second-order residual recurrence $\mathbf{z}_{t+2} = (1+\mu)\mathbf{z}_{t+1} -
\mu\mathbf{z}_t - \eta\mathbf{J}\mathbf{J}^\top\mathbf{P}_{t+1}\mathbf{z}_{t+1}$. -/
theorem momentumSgdState_second_order {D P : ℕ} (μ η : ℝ) (J : Matrix (Fin D) (Fin P) ℝ)
    {Ω : Type*} (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (z₀ u₀ : Fin D → ℝ) (t : ℕ) (ω : Ω) :
    let z := fun k ↦ (momentumSgdState μ η J Pseq z₀ u₀ k ω).1
    z (t + 2) = (1 + μ) • z (t + 1) - μ • z t -
      η • ((J * Jᵀ) *ᵥ (Pseq (t + 1) ω *ᵥ z (t + 1))) := by
  intro z; dsimp only [z]
  rw [momentumSgdState_succ, momentumSgdState_succ (t := t),
    ← Matrix.mulVec_mulVec (Pseq (t + 1) ω *ᵥ _) J Jᵀ]
  ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Momentum trace coefficient $\Omega_\alpha = 1 - \beta\eta\lambda_\alpha + \mu$
(`sgd_eos.tex:1716`). -/
def momentumOmega (β η lam μ : ℝ) : ℝ := 1 - β * η * lam + μ

@[simp] theorem momentumOmega_apply (β η lam μ : ℝ) :
    momentumOmega β η lam μ = 1 - β * η * lam + μ := by rfl

/-- Upper characteristic root $\nu_{+, \alpha}$ (`sgd_eos.tex:1718`). -/
noncomputable def momentumNuPlus (β η lam μ : ℝ) : ℝ :=
  (-2 * μ + (momentumOmega β η lam μ) ^ 2 +
    Real.sqrt ((momentumOmega β η lam μ) ^ 2 * ((momentumOmega β η lam μ) ^ 2 - 4 * μ))) / 2

theorem momentumNuPlus_def (β η lam μ : ℝ) :
    momentumNuPlus β η lam μ = (-2 * μ + (momentumOmega β η lam μ) ^ 2 +
      Real.sqrt ((momentumOmega β η lam μ) ^ 2 * ((momentumOmega β η lam μ) ^ 2 - 4 * μ))) /
        2 := by rfl

/-- Lower characteristic root $\nu_{-, \alpha}$ (`sgd_eos.tex:1718`). -/
noncomputable def momentumNuMinus (β η lam μ : ℝ) : ℝ :=
  (-2 * μ + (momentumOmega β η lam μ) ^ 2 -
    Real.sqrt ((momentumOmega β η lam μ) ^ 2 * ((momentumOmega β η lam μ) ^ 2 - 4 * μ))) / 2

theorem momentumNuMinus_def (β η lam μ : ℝ) :
    momentumNuMinus β η lam μ = (-2 * μ + (momentumOmega β η lam μ) ^ 2 -
      Real.sqrt ((momentumOmega β η lam μ) ^ 2 * ((momentumOmega β η lam μ) ^ 2 - 4 * μ))) /
        2 := by rfl

/-- $3 \times 3$ second-moment transfer matrix for $(z_t^2, z_t z_{t-1}, z_{t-1}^2)$. -/
def momentumModeMatrix (β η lam μ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![(1 + μ - β * η * lam) ^ 2, -2 * μ * (1 + μ - β * η * lam), μ ^ 2],
    ![1 + μ - β * η * lam, -μ, 0], ![1, 0, 0]]

theorem momentumModeMatrix_def (β η lam μ : ℝ) :
    momentumModeMatrix β η lam μ =
      ![![(1 + μ - β * η * lam) ^ 2, -2 * μ * (1 + μ - β * η * lam), μ ^ 2],
        ![1 + μ - β * η * lam, -μ, 0], ![1, 0, 0]] := by rfl

/-- `momentumModeMatrix` maps $(z_t^2, z_t z_{t-1}, z_{t-1}^2)$ to
$(z_{t+1}^2, z_{t+1} z_t, z_t^2)$ under $z_{t+1} = \Omega z_t - \mu z_{t-1}$. -/
theorem momentumModeMatrix_mulVec_sq_pair (β η lam μ z₁ z₀ : ℝ) :
    momentumModeMatrix β η lam μ *ᵥ ![z₁ ^ 2, z₁ * z₀, z₀ ^ 2] =
      ![(momentumOmega β η lam μ * z₁ - μ * z₀) ^ 2,
        (momentumOmega β η lam μ * z₁ - μ * z₀) * z₁, z₁ ^ 2] := by
  ext i; fin_cases i <;>
    simp [momentumModeMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Unconditional quadratic factorization of `(momentumModeMatrix β η lam μ).charpoly`. -/
theorem momentumModeMatrix_charpoly_factor (β η lam μ : ℝ) :
    (momentumModeMatrix β η lam μ).charpoly =
      (X - C μ) * (X ^ 2 - C ((momentumOmega β η lam μ) ^ 2 - 2 * μ) * X + C (μ ^ 2)) := by
  rw [Matrix.charpoly, Matrix.det_fin_three, Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ 0 1 (by decide), Matrix.charmatrix_apply_ne _ 0 2 (by decide),
    Matrix.charmatrix_apply_ne _ 1 0 (by decide), Matrix.charmatrix_apply_ne _ 1 2 (by decide),
    Matrix.charmatrix_apply_ne _ 2 0 (by decide), Matrix.charmatrix_apply_ne _ 2 1 (by decide)]
  simp [momentumModeMatrix_def, momentumOmega_apply, map_ofNat]; ring

private lemma momentum_nu_sum_prod (β η lam μ : ℝ)
    (hdisc : 0 ≤ (momentumOmega β η lam μ) ^ 2 - 4 * μ) :
    momentumNuPlus β η lam μ + momentumNuMinus β η lam μ = (momentumOmega β η lam μ) ^ 2 - 2 * μ ∧
    momentumNuPlus β η lam μ * momentumNuMinus β η lam μ = μ ^ 2 := by
  set Ω := momentumOmega β η lam μ
  have hsq := Real.sq_sqrt (mul_nonneg (sq_nonneg Ω) hdisc)
  rw [momentumNuPlus_def, momentumNuMinus_def]
  refine ⟨by ring, ?_⟩
  rw [show ((-2 * μ + Ω ^ 2 + Real.sqrt (Ω ^ 2 * (Ω ^ 2 - 4 * μ))) / 2) *
      ((-2 * μ + Ω ^ 2 - Real.sqrt (Ω ^ 2 * (Ω ^ 2 - 4 * μ))) / 2) =
      ((-2 * μ + Ω ^ 2) ^ 2 - (Real.sqrt (Ω ^ 2 * (Ω ^ 2 - 4 * μ))) ^ 2) / 4 by ring, hsq]
  ring

/-- Characteristic polynomial of `momentumModeMatrix` splits into linear factors with eigenvalues
$\mu$, $\nu_+$, and $\nu_-$ whenever $\Omega^2 - 4\mu \ge 0$. -/
theorem momentumModeMatrix_charpoly (β η lam μ : ℝ)
    (hdisc : 0 ≤ (momentumOmega β η lam μ) ^ 2 - 4 * μ) :
    (momentumModeMatrix β η lam μ).charpoly =
      (X - C μ) * (X - C (momentumNuPlus β η lam μ)) * (X - C (momentumNuMinus β η lam μ)) := by
  rw [momentumModeMatrix_charpoly_factor, mul_assoc]; congr 1
  obtain ⟨hsum, hprod⟩ := momentum_nu_sum_prod β η lam μ hdisc
  rw [← hsum, ← hprod]; simp only [map_add, map_mul]; ring

/-- Exact $(0, 0)$ entry of the $3 \times 3$ resolvent $(I - M)^{-1}$ (`sgd_eos.tex:1752`). -/
theorem one_sub_momentumModeMatrix_inv_zero_zero (β η lam μ : ℝ)
    (hdet : (1 - μ) * (2 * (1 + μ) * (β * η * lam) - (β * η * lam) ^ 2) ≠ 0) :
    ((1 - momentumModeMatrix β η lam μ)⁻¹) 0 0 =
      (1 + μ) / ((1 - μ) * (2 * (1 + μ) * (β * η * lam) - (β * η * lam) ^ 2)) := by
  set Ω := 1 + μ - β * η * lam
  set d := (1 - μ) * (2 * (1 + μ) * (β * η * lam) - (β * η * lam) ^ 2)
  let R₀ : Matrix (Fin 3) (Fin 3) ℝ :=
    ![![1 + μ, -2 * μ * Ω, μ ^ 2 * (1 + μ)], ![Ω, 1 - Ω ^ 2 - μ ^ 2, μ ^ 2 * Ω],
      ![1 + μ, -2 * μ * Ω, (1 + μ) - (1 - μ) * Ω ^ 2]]
  have hmul : (1 - momentumModeMatrix β η lam μ) * R₀ = d • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j; simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [momentumModeMatrix_def, R₀, Ω, d] <;> ring
  have hinv : (1 - momentumModeMatrix β η lam μ)⁻¹ = d⁻¹ • R₀ := Matrix.inv_eq_right_inv (by
    rw [Matrix.mul_smul, hmul, smul_smul, inv_mul_cancel₀ hdet, one_smul])
  rw [hinv, Matrix.smul_apply, smul_eq_mul]; simp [R₀, div_eq_mul_inv, mul_comm]

/-- Geometric-series representation of the momentum noise kernel norm (`sgd_eos.tex:1714`) with
the corrected $-\mu^{t+1}$ sign. -/
noncomputable def momentumKernelNormSeries (β η μ : ℝ) {D : ℕ} (lam : Fin D → ℝ) : ℝ :=
  β * (1 - β) / (D : ℝ) * ∑' t : ℕ, ∑ i : Fin D,
    (2 * η ^ 2 * (lam i) ^ 2 / ((momentumOmega β η (lam i) μ) ^ 2 - 4 * μ)) *
      (-(μ ^ (t + 1)) + (momentumNuPlus β η (lam i) μ) ^ (t + 1) / 2 +
        (momentumNuMinus β η (lam i) μ) ^ (t + 1) / 2)

theorem momentumKernelNormSeries_def (β η μ : ℝ) {D : ℕ} (lam : Fin D → ℝ) :
    momentumKernelNormSeries β η μ lam = β * (1 - β) / (D : ℝ) * ∑' t : ℕ, ∑ i : Fin D,
      (2 * η ^ 2 * (lam i) ^ 2 / ((momentumOmega β η (lam i) μ) ^ 2 - 4 * μ)) *
        (-(μ ^ (t + 1)) + (momentumNuPlus β η (lam i) μ) ^ (t + 1) / 2 +
          (momentumNuMinus β η (lam i) μ) ^ (t + 1) / 2) := by rfl

/-- Closed-form momentum noise kernel norm (`sgd_eos.tex:1752`). -/
noncomputable def momentumKernelNormClosed (β η μ : ℝ) {D : ℕ} (lam : Fin D → ℝ) : ℝ :=
  β * (1 - β) / (2 * (D : ℝ)) * ∑ i : Fin D,
    (2 * η ^ 2 * (lam i) ^ 2 /
        ((1 - μ) ^ 2 - 2 * (1 + μ) * (β * η * lam i) + (β * η * lam i) ^ 2)) *
      (-(2 * μ / (1 - μ)) + ((1 - β * η * lam i) ^ 2 - 2 * μ * (β * η * lam i) - μ ^ 2) /
        (2 * (1 + μ) * (β * η * lam i) - (β * η * lam i) ^ 2))

theorem momentumKernelNormClosed_def (β η μ : ℝ) {D : ℕ} (lam : Fin D → ℝ) :
    momentumKernelNormClosed β η μ lam = β * (1 - β) / (2 * (D : ℝ)) * ∑ i : Fin D,
      (2 * η ^ 2 * (lam i) ^ 2 /
          ((1 - μ) ^ 2 - 2 * (1 + μ) * (β * η * lam i) + (β * η * lam i) ^ 2)) *
        (-(2 * μ / (1 - μ)) + ((1 - β * η * lam i) ^ 2 - 2 * μ * (β * η * lam i) - μ ^ 2) /
          (2 * (1 + μ) * (β * η * lam i) - (β * η * lam i) ^ 2)) := by rfl

/-- Momentum noise kernel norm parametrized by $\alpha = 1 - \mu$ (`sgd_eos.tex:1774`, with the
corrected $-4\beta\eta\lambda_\alpha$ linear term replacing `L1774`'s typo
$-2\beta\eta\lambda_\alpha$). -/
noncomputable def momentumKernelNormAlpha (β η α : ℝ) {D : ℕ} (lam : Fin D → ℝ) : ℝ :=
  β * (1 - β) / (D : ℝ) * ∑ i : Fin D,
    (η ^ 2 * (lam i) ^ 2 /
        (-4 * (β * η * lam i) + 2 * α * (β * η * lam i) + α ^ 2 + (β * η * lam i) ^ 2)) *
      (-(2 * (1 - α) / α) +
        (-4 * (β * η * lam i) + (β * η * lam i) ^ 2 + 2 * α * (1 + β * η * lam i) - α ^ 2) /
          (2 * (2 - α) * (β * η * lam i) - (β * η * lam i) ^ 2))

theorem momentumKernelNormAlpha_def (β η α : ℝ) {D : ℕ} (lam : Fin D → ℝ) :
    momentumKernelNormAlpha β η α lam = β * (1 - β) / (D : ℝ) * ∑ i : Fin D,
      (η ^ 2 * (lam i) ^ 2 /
          (-4 * (β * η * lam i) + 2 * α * (β * η * lam i) + α ^ 2 + (β * η * lam i) ^ 2)) *
        (-(2 * (1 - α) / α) +
          (-4 * (β * η * lam i) + (β * η * lam i) ^ 2 + 2 * α * (1 + β * η * lam i) - α ^ 2) /
            (2 * (2 - α) * (β * η * lam i) - (β * η * lam i) ^ 2)) := by rfl

/-- Literal `sgd_eos.tex:1714` series with the paper's $+\mu^{t+1}$ sign. -/
noncomputable def momentumKernelNormSeriesLiteral (β η μ : ℝ) {D : ℕ} (lam : Fin D → ℝ) : ℝ :=
  β * (1 - β) / (D : ℝ) * ∑' t : ℕ, ∑ i : Fin D,
    (2 * η ^ 2 * (lam i) ^ 2 / ((momentumOmega β η (lam i) μ) ^ 2 - 4 * μ)) *
      (μ ^ (t + 1) + (momentumNuPlus β η (lam i) μ) ^ (t + 1) / 2 +
        (momentumNuMinus β η (lam i) μ) ^ (t + 1) / 2)

/-- Literal `sgd_eos.tex:1722` summed series with the paper's $+\mu/(1-\mu)$ sign. -/
noncomputable def momentumKernelNormMidLiteral (β η μ : ℝ) {D : ℕ} (lam : Fin D → ℝ) : ℝ :=
  β * (1 - β) / (D : ℝ) * ∑ i : Fin D,
    (2 * η ^ 2 * (lam i) ^ 2 / ((momentumOmega β η (lam i) μ) ^ 2 - 4 * μ)) *
      (μ / (1 - μ) + (momentumNuPlus β η (lam i) μ / (1 - momentumNuPlus β η (lam i) μ) +
        momentumNuMinus β η (lam i) μ / (1 - momentumNuMinus β η (lam i) μ)) / 2)

/-- Literal `sgd_eos.tex:1774` expression with `-2 * β * η * lam α` in the outer denominator. -/
noncomputable def momentumKernelNormAlphaLiteral (β η α : ℝ) {D : ℕ} (lam : Fin D → ℝ) : ℝ :=
  β * (1 - β) / (D : ℝ) * ∑ i : Fin D,
    (η ^ 2 * (lam i) ^ 2 /
        (-2 * (β * η * lam i) + 2 * α * (β * η * lam i) + α ^ 2 + (β * η * lam i) ^ 2)) *
      (-(2 * (1 - α) / α) +
        (-4 * (β * η * lam i) + (β * η * lam i) ^ 2 + 2 * α * (1 + β * η * lam i) - α ^ 2) /
          (2 * (2 - α) * (β * η * lam i) - (β * η * lam i) ^ 2))

private lemma mul_sum_congr {D : ℕ} (a b k : ℝ) (hk : a * k = b) (f g : Fin D → ℝ)
    (h : ∀ i, f i = k * g i) : a * ∑ i, f i = b * ∑ i, g i := by
  simp_rw [h, ← Finset.mul_sum, ← mul_assoc, hk]

private lemma summable_pow_add_one {r : ℝ} (hr : |r| < 1) : Summable fun t : ℕ ↦ r ^ (t + 1) := by
  simpa only [pow_succ'] using (hasSum_geometric_of_abs_lt_one hr).summable.mul_left r

private lemma hasSum_pow_add_one {r : ℝ} (hr : |r| < 1) :
    HasSum (fun t : ℕ ↦ r ^ (t + 1)) (r / (1 - r)) := by
  simpa only [pow_succ', div_eq_mul_inv] using (hasSum_geometric_of_abs_lt_one hr).mul_left r

private lemma momentum_nu_denom_identity (β η lam μ : ℝ)
    (hdisc : 0 ≤ (momentumOmega β η lam μ) ^ 2 - 4 * μ)
    (h1p : 1 - momentumNuPlus β η lam μ ≠ 0) (h1m : 1 - momentumNuMinus β η lam μ ≠ 0) :
    momentumNuPlus β η lam μ / (1 - momentumNuPlus β η lam μ) +
        momentumNuMinus β η lam μ / (1 - momentumNuMinus β η lam μ) =
      ((1 - β * η * lam) ^ 2 - 2 * μ * (β * η * lam) - μ ^ 2) /
        (2 * (1 + μ) * (β * η * lam) - (β * η * lam) ^ 2) := by
  obtain ⟨hsum, hprod⟩ := momentum_nu_sum_prod β η lam μ hdisc
  set np := momentumNuPlus β η lam μ; set nm := momentumNuMinus β η lam μ
  have hden : (1 - np) * (1 - nm) = 2 * (1 + μ) * (β * η * lam) - (β * η * lam) ^ 2 := by
    rw [show (1 - np) * (1 - nm) = 1 - (np + nm) + np * nm by ring, hsum, hprod]
    simp [momentumOmega_apply]; ring
  have hnum : np * (1 - nm) + nm * (1 - np) =
      (1 - β * η * lam) ^ 2 - 2 * μ * (β * η * lam) - μ ^ 2 := by
    rw [show np * (1 - nm) + nm * (1 - np) = (np + nm) - 2 * (np * nm) by ring, hsum, hprod]
    simp [momentumOmega_apply]; ring
  rw [← hden, ← hnum]; field_simp [h1p, h1m]

private lemma momentum_series_eval (sgn β η μ : ℝ) {D : ℕ} (lam : Fin D → ℝ)
    (hμ : |μ| < 1) (hνp : ∀ i, |momentumNuPlus β η (lam i) μ| < 1)
    (hνm : ∀ i, |momentumNuMinus β η (lam i) μ| < 1) :
    (∑' t : ℕ, ∑ i : Fin D,
      (2 * η ^ 2 * (lam i) ^ 2 / ((momentumOmega β η (lam i) μ) ^ 2 - 4 * μ)) *
        (sgn * μ ^ (t + 1) + (momentumNuPlus β η (lam i) μ) ^ (t + 1) / 2 +
          (momentumNuMinus β η (lam i) μ) ^ (t + 1) / 2)) =
      ∑ i : Fin D, (2 * η ^ 2 * (lam i) ^ 2 / ((momentumOmega β η (lam i) μ) ^ 2 - 4 * μ)) *
        (sgn * (μ / (1 - μ)) +
          (momentumNuPlus β η (lam i) μ / (1 - momentumNuPlus β η (lam i) μ) +
           momentumNuMinus β η (lam i) μ / (1 - momentumNuMinus β η (lam i) μ)) / 2) := by
  rw [Summable.tsum_finsetSum fun i _ ↦ ((((summable_pow_add_one hμ).mul_left sgn).add
    ((summable_pow_add_one (hνp i)).div_const 2)).add
    ((summable_pow_add_one (hνm i)).div_const 2)).mul_left _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tsum_mul_left, ((((hasSum_pow_add_one hμ).mul_left sgn).add
    ((hasSum_pow_add_one (hνp i)).div_const 2)).add
    ((hasSum_pow_add_one (hνm i)).div_const 2)).tsum_eq, add_assoc, ← add_div]

/-- Exact connection between `momentumKernelNormClosed` (`L1752`) and the $(0, 0)$ entry of the
$3 \times 3$ resolvent `(1 - momentumModeMatrix β η (lam i) μ)⁻¹`. -/
theorem momentumKernelNormClosed_eq_resolvent (β η μ : ℝ) {D : ℕ} (lam : Fin D → ℝ)
    (hμ : 1 - μ ≠ 0) (hΩ : ∀ i, (momentumOmega β η (lam i) μ) ^ 2 - 4 * μ ≠ 0)
    (hden : ∀ i, 2 * (1 + μ) * (β * η * lam i) - (β * η * lam i) ^ 2 ≠ 0) :
    momentumKernelNormClosed β η μ lam =
      β * (1 - β) / (D : ℝ) * ∑ i : Fin D,
        η ^ 2 * (lam i) ^ 2 * ((1 - momentumModeMatrix β η (lam i) μ)⁻¹ 0 0) := by
  rw [momentumKernelNormClosed_def]
  refine mul_sum_congr _ _ 2 (by by_cases hD : (D : ℝ) = 0 <;> [simp [hD]; field_simp [hD]]) _ _
    fun i ↦ ?_
  rw [one_sub_momentumModeMatrix_inv_zero_zero _ _ _ _ (mul_ne_zero hμ (hden i))]
  have hΩi : (1 - μ) ^ 2 - 2 * (1 + μ) * (β * η * lam i) + (β * η * lam i) ^ 2 ≠ 0 := by
    convert hΩ i using 1; simp [momentumOmega_apply]; ring
  have hdi := hden i; generalize hs : β * η * lam i = s at hΩi hdi ⊢
  have hsc : (2 / ((1 - μ) ^ 2 - 2 * (1 + μ) * s + s ^ 2)) *
      (-(2 * μ / (1 - μ)) + ((1 - s) ^ 2 - 2 * μ * s - μ ^ 2) / (2 * (1 + μ) * s - s ^ 2)) =
      2 * ((1 + μ) / ((1 - μ) * (2 * (1 + μ) * s - s ^ 2))) := by
    rw [← neg_div, div_add_div _ _ hμ hdi, div_mul_div_comm, ← mul_div_assoc,
      show 2 * (-(2 * μ) * (2 * (1 + μ) * s - s ^ 2) +
          (1 - μ) * ((1 - s) ^ 2 - 2 * μ * s - μ ^ 2)) =
        2 * (1 + μ) * ((1 - μ) ^ 2 - 2 * (1 + μ) * s + s ^ 2) by ring,
      div_eq_div_iff (mul_ne_zero hΩi (mul_ne_zero hμ hdi)) (mul_ne_zero hμ hdi)]; ring
  linear_combination (η ^ 2 * (lam i) ^ 2) * hsc

/-- Exact geometric-series derivation `L1714 -> L1722 -> L1752` of `momentumKernelNormClosed`. -/
theorem momentumKernelNormSeries_eq_closed (β η μ : ℝ) {D : ℕ} (lam : Fin D → ℝ)
    (hμ : |μ| < 1) (hνp : ∀ i, |momentumNuPlus β η (lam i) μ| < 1)
    (hνm : ∀ i, |momentumNuMinus β η (lam i) μ| < 1)
    (hdisc : ∀ i, 0 < (momentumOmega β η (lam i) μ) ^ 2 - 4 * μ) :
    momentumKernelNormSeries β η μ lam = momentumKernelNormClosed β η μ lam := by
  rw [momentumKernelNormSeries_def, momentumKernelNormClosed_def]
  have hev := momentum_series_eval (-1) β η μ lam hμ hνp hνm
  simp only [neg_one_mul] at hev; rw [hev]
  refine (mul_sum_congr _ _ 2 (by by_cases hD : (D : ℝ) = 0 <;> [simp [hD]; field_simp [hD]]) _ _
    fun i ↦ ?_).symm
  rw [momentum_nu_denom_identity β η (lam i) μ (hdisc i).le
    (sub_pos.mpr (abs_lt.mp (hνp i)).2).ne' (sub_pos.mpr (abs_lt.mp (hνm i)).2).ne',
    show (momentumOmega β η (lam i) μ) ^ 2 - 4 * μ =
      (1 - μ) ^ 2 - 2 * (1 + μ) * (β * η * lam i) + (β * η * lam i) ^ 2 by
      simp [momentumOmega_apply]; ring]; ring

/-- Equivalence between `momentumKernelNormClosed` (`L1752`) and `momentumKernelNormAlpha`
(`L1774` with corrected `-4 * β * η * lam i`) under $\mu = 1 - \alpha$. -/
theorem momentumKernelNormClosed_eq_alpha (β η α : ℝ) {D : ℕ} (lam : Fin D → ℝ) :
    momentumKernelNormClosed β η (1 - α) lam = momentumKernelNormAlpha β η α lam := by
  rw [momentumKernelNormClosed_def, momentumKernelNormAlpha_def]
  refine mul_sum_congr _ _ 2 (by by_cases hD : (D : ℝ) = 0 <;> [simp [hD]; field_simp [hD]]) _ _
    fun i ↦ ?_
  rw [show (1 - (1 - α)) ^ 2 - 2 * (1 + (1 - α)) * (β * η * lam i) + (β * η * lam i) ^ 2 =
      -4 * (β * η * lam i) + 2 * α * (β * η * lam i) + α ^ 2 + (β * η * lam i) ^ 2 by ring,
    show 2 * (1 + (1 - α)) * (β * η * lam i) - (β * η * lam i) ^ 2 =
      2 * (2 - α) * (β * η * lam i) - (β * η * lam i) ^ 2 by ring,
    show (1 - β * η * lam i) ^ 2 - 2 * (1 - α) * (β * η * lam i) - (1 - α) ^ 2 =
      -4 * (β * η * lam i) + (β * η * lam i) ^ 2 + 2 * α * (1 + β * η * lam i) - α ^ 2 by ring,
    show 1 - (1 - α) = α by ring]; ring

/-- At $\mu = 0$ (no momentum), `momentumKernelNormClosed` simplifies to the unregularized
high-dimensional formula (`sgd_eos.tex:1761`). -/
theorem momentumKernelNormClosed_zero (β η : ℝ) {D : ℕ} (lam : Fin D → ℝ)
    (hβ : β ≠ 0) (h1 : ∀ i, lam i ≠ 0 → 1 - β * η * lam i ≠ 0) :
    momentumKernelNormClosed β η 0 lam =
      (1 - β) * (D : ℝ)⁻¹ * ∑ i : Fin D, η * lam i / (2 - β * η * lam i) := by
  rw [momentumKernelNormClosed_def]
  refine mul_sum_congr _ _ (2 / β)
    (by by_cases hD : (D : ℝ) = 0 <;> [simp [hD]; field_simp [hβ, hD]]) _ _ fun i ↦ ?_
  by_cases hlam : lam i = 0; · simp [hlam]
  by_cases hη : η = 0; · simp [hη]
  have hs : β * η * lam i ≠ 0 := mul_ne_zero (mul_ne_zero hβ hη) hlam
  rw [show (1 - (0 : ℝ)) ^ 2 - 2 * (1 + 0) * (β * η * lam i) + (β * η * lam i) ^ 2 =
      (1 - β * η * lam i) ^ 2 by ring,
    show 2 * (1 + (0 : ℝ)) * (β * η * lam i) - (β * η * lam i) ^ 2 =
      (β * η * lam i) * (2 - β * η * lam i) by ring]
  by_cases h2 : 2 - β * η * lam i = 0; · simp [h2]
  simp only [mul_zero, zero_div, sub_zero, neg_zero, zero_add]
  rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff
    (mul_ne_zero (pow_ne_zero 2 (h1 i hlam)) (mul_ne_zero hs h2)) (mul_ne_zero hβ h2)]; ring

/-- Exact decomposition of `momentumKernelNormAlpha` into its leading $O(\alpha^{-1})$ term and
rational remainder. -/
theorem momentumKernelNormAlpha_eq_leading_add_rem (β η α : ℝ) {D : ℕ} (lam : Fin D → ℝ)
    (hβ : β ≠ 0) (hα : α ≠ 0)
    (hΩ : ∀ i, lam i ≠ 0 →
      -4 * (β * η * lam i) + 2 * α * (β * η * lam i) + α ^ 2 + (β * η * lam i) ^ 2 ≠ 0)
    (hden : ∀ i, lam i ≠ 0 → 2 * (2 - α) - β * η * lam i ≠ 0) :
    momentumKernelNormAlpha β η α lam =
      (1 - β) * (D : ℝ)⁻¹ * ∑ i : Fin D, (η * lam i) / (2 * α) +
      (1 - β) * (D : ℝ)⁻¹ * ∑ i : Fin D,
        (η * lam i * (β * η * lam i)) / (2 * α * (2 * (2 - α) - β * η * lam i)) := by
  rw [momentumKernelNormAlpha_def, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_sum_congr _ _ β⁻¹
    (by by_cases hD : (D : ℝ) = 0 <;> [simp [hD]; field_simp [hβ, hD]]) _ _ fun i ↦ ?_
  by_cases hlam : lam i = 0; · simp [hlam]
  by_cases hη : η = 0; · simp [hη]
  have hs : β * η * lam i ≠ 0 := mul_ne_zero (mul_ne_zero hβ hη) hlam
  have hΩi := hΩ i hlam; have hdi := hden i hlam
  rw [show 2 * (2 - α) * (β * η * lam i) - (β * η * lam i) ^ 2 =
    (β * η * lam i) * (2 * (2 - α) - β * η * lam i) by ring]
  generalize hs_var : β * η * lam i = s at hs hΩi hdi ⊢
  have hsc : (s / (-4 * s + 2 * α * s + α ^ 2 + s ^ 2)) * (-(2 * (1 - α) / α) +
        (-4 * s + s ^ 2 + 2 * α * (1 + s) - α ^ 2) / (s * (2 * (2 - α) - s))) =
      1 / (2 * α) + s / (2 * α * (2 * (2 - α) - s)) := by
    rw [← neg_div, div_add_div _ _ hα (mul_ne_zero hs hdi), div_mul_div_comm,
      div_add_div _ _ (mul_ne_zero two_ne_zero hα)
        (mul_ne_zero (mul_ne_zero two_ne_zero hα) hdi),
      div_eq_div_iff (mul_ne_zero hΩi (mul_ne_zero hα (mul_ne_zero hs hdi)))
        (mul_ne_zero (mul_ne_zero two_ne_zero hα)
          (mul_ne_zero (mul_ne_zero two_ne_zero hα) hdi))]; ring
  rw [show η ^ 2 * (lam i) ^ 2 = β⁻¹ * (η * lam i) * s by rw [← hs_var]; field_simp [hβ]]
  linear_combination (β⁻¹ * (η * lam i)) * hsc

/-- Small-$\alpha$ leading-order approximation relating `momentumKernelNormAlpha` to
`noiseKernelNormMomentum` (`sgd_eos.tex:1780-1797`) with quantitative error bound. -/
theorem momentumKernelNormAlpha_small_alpha_approx {B D : ℕ} (hB : 1 ≤ B) (hBD : B ≤ D)
    {η₀ α : ℝ} (hη₀ : 0 ≤ η₀) (hα0 : 0 < α) {lamNew : Fin D → ℝ}
    (hlam : ∀ i, 0 ≤ lamNew i) (hstep : ∀ i, η₀ * lamNew i < 2 * (2 - α))
    (hΩ : ∀ i, lamNew i ≠ 0 →
      -4 * (η₀ * lamNew i) + 2 * α * (η₀ * lamNew i) + α ^ 2 + (η₀ * lamNew i) ^ 2 ≠ 0) :
    let β := batchFraction B D; let η := η₀ / (B : ℝ)
    let lamOld : Fin D → ℝ := fun i ↦ (D : ℝ) * lamNew i
    let lead := (1 - β) * noiseKernelNormMomentum η₀ α B (Matrix.diagonal lamNew)
    lead = (1 - β) * (D : ℝ)⁻¹ * ∑ i : Fin D, (η * lamOld i) / (2 * α) ∧
    |momentumKernelNormAlpha β η α lamOld - lead| ≤
      (1 - β) * (D : ℝ)⁻¹ * ∑ i : Fin D,
        (η * lamOld i * (η₀ * lamNew i)) / (2 * α * (2 * (2 - α) - η₀ * lamNew i)) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (le_trans hB hBD)
  have hβpos : 0 < batchFraction B D := by rw [batchFraction_def]; exact div_pos hBpos hDpos
  have hβle : batchFraction B D ≤ 1 := by
    rw [batchFraction_def, div_le_one hDpos]; exact_mod_cast hBD
  have hs_eq : ∀ i, batchFraction B D * (η₀ / (B : ℝ)) * ((D : ℝ) * lamNew i) = η₀ * lamNew i :=
    fun i ↦ by rw [batchFraction_def]; field_simp [hBpos.ne', hDpos.ne']
  have hlead : (1 - batchFraction B D) * noiseKernelNormMomentum η₀ α B (Matrix.diagonal lamNew) =
      (1 - batchFraction B D) * (D : ℝ)⁻¹ * ∑ i : Fin D,
        ((η₀ / (B : ℝ)) * ((D : ℝ) * lamNew i)) / (2 * α) := by
    rw [noiseKernelNormMomentum_apply, Matrix.trace_diagonal, ← mul_assoc,
      Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hBpos.ne', hDpos.ne', hα0.ne']
  refine ⟨hlead, ?_⟩
  rw [hlead, momentumKernelNormAlpha_eq_leading_add_rem (batchFraction B D) (η₀ / (B : ℝ)) α
    (fun i ↦ (D : ℝ) * lamNew i) hβpos.ne' hα0.ne'
    (fun i hi ↦ by simpa only [mul_assoc, hs_eq i] using hΩ i (fun h ↦ hi (by simp [h])))
    (fun i _ ↦ by simpa only [mul_assoc, hs_eq i] using (sub_pos.mpr (hstep i)).ne'),
    add_sub_cancel_left]
  simpa only [mul_assoc, hs_eq] using (abs_of_nonneg (mul_nonneg
    (mul_nonneg (sub_nonneg.mpr hβle) (inv_nonneg.mpr hDpos.le))
    (Finset.sum_nonneg fun i _ ↦ div_nonneg (mul_nonneg (mul_nonneg (div_nonneg hη₀ hBpos.le)
      (mul_nonneg hDpos.le (hlam i))) (mul_nonneg hη₀ (hlam i)))
      (mul_nonneg (mul_nonneg (by positivity) hα0.le) (sub_pos.mpr (hstep i)).le)))).le

/-- Concrete witness (`μ = 1/2, β = 1/4, η = 1, lam = 1/5`) proving that `L1714`/`L1722`'s
$+\mu$ term disagrees with `L1752`, `L1774`, the corrected series, and the $3 \times 3$ resolvent.
-/
theorem momentum_sign_discrepancy_witness :
    let μ : ℝ := 1 / 2; let β : ℝ := 1 / 4; let η : ℝ := 1; let lam : Fin 1 → ℝ := fun _ ↦ 1 / 5
    momentumKernelNormSeries β η μ lam = momentumKernelNormClosed β η μ lam ∧
    momentumKernelNormClosed β η μ lam = momentumKernelNormAlpha β η (1 - μ) lam ∧
    momentumKernelNormClosed β η μ lam =
      β * (1 - β) / 1 * (η ^ 2 * (lam 0) ^ 2 * ((1 - momentumModeMatrix β η (lam 0) μ)⁻¹ 0 0)) ∧
    momentumKernelNormSeriesLiteral β η μ lam = momentumKernelNormMidLiteral β η μ lam ∧
    momentumKernelNormClosed β η μ lam < momentumKernelNormSeriesLiteral β η μ lam := by
  intro μ β η lam
  have hΩval : momentumOmega β η (lam 0) μ = 29 / 20 := by
    norm_num [momentumOmega_apply, β, η, lam, μ]
  have hdisc : ∀ i : Fin 1, 0 < (momentumOmega β η (lam i) μ) ^ 2 - 4 * μ := fun i ↦ by
    fin_cases i; rw [hΩval]; norm_num [μ]
  have hsqrt : Real.sqrt ((29 / 20 : ℝ) ^ 2 * ((29 / 20) ^ 2 - 4 * (1 / 2))) < 29 * 7 / 400 := by
    rw [show (29 / 20 : ℝ) ^ 2 * ((29 / 20) ^ 2 - 4 * (1 / 2)) = (29 / 20) ^ 2 * (41 / 400) by
      norm_num, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    linarith [(Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (41 / 400 : ℝ) < (7 / 20) ^ 2)]
  have hsq_nn := Real.sqrt_nonneg ((29 / 20 : ℝ) ^ 2 * ((29 / 20) ^ 2 - 4 * (1 / 2)))
  have hνp : ∀ i : Fin 1, |momentumNuPlus β η (lam i) μ| < 1 := fun i ↦ by
    fin_cases i; rw [momentumNuPlus_def, abs_lt, hΩval]; dsimp only [μ]; constructor <;> linarith
  have hνm : ∀ i : Fin 1, |momentumNuMinus β η (lam i) μ| < 1 := fun i ↦ by
    fin_cases i; rw [momentumNuMinus_def, abs_lt, hΩval]; dsimp only [μ]; constructor <;> linarith
  have hμ : |μ| < 1 := by norm_num [μ]
  have hser := momentumKernelNormSeries_eq_closed β η μ lam hμ hνp hνm hdisc
  have hres := momentumKernelNormClosed_eq_resolvent β η μ lam (by norm_num [μ])
    (fun i ↦ (hdisc i).ne') (fun i ↦ by fin_cases i; norm_num [β, η, lam, μ])
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one] at hres
  have hlit : momentumKernelNormSeriesLiteral β η μ lam =
      momentumKernelNormMidLiteral β η μ lam := by
    rw [momentumKernelNormSeriesLiteral, momentumKernelNormMidLiteral]
    have hev := momentum_series_eval 1 β η μ lam hμ hνp hνm
    simp only [one_mul] at hev; rw [hev]
  have hdiff : momentumKernelNormSeriesLiteral β η μ lam - momentumKernelNormSeries β η μ lam =
      β * (1 - β) / 1 *
        ((2 * η ^ 2 * (lam 0) ^ 2 / ((momentumOmega β η (lam 0) μ) ^ 2 - 4 * μ)) *
          (2 * μ / (1 - μ))) := by
    rw [hlit, hser, momentumKernelNormMidLiteral, momentumKernelNormClosed_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one]
    rw [momentum_nu_denom_identity β η (lam 0) μ (hdisc 0).le
      (sub_pos.mpr (abs_lt.mp (hνp 0)).2).ne' (sub_pos.mpr (abs_lt.mp (hνm 0)).2).ne',
      show (1 - μ) ^ 2 - 2 * (1 + μ) * (β * η * lam 0) + (β * η * lam 0) ^ 2 =
        (momentumOmega β η (lam 0) μ) ^ 2 - 4 * μ by simp [momentumOmega_apply]; ring]; ring
  have hpos : 0 < momentumKernelNormSeriesLiteral β η μ lam -
      momentumKernelNormSeries β η μ lam := by rw [hdiff, hΩval]; norm_num [β, η, lam, μ]
  exact ⟨hser,
    by simpa only [sub_sub_cancel] using momentumKernelNormClosed_eq_alpha β η (1 - μ) lam,
    hres, hlit, by rw [← hser]; exact sub_pos.mp hpos⟩

/-- Concrete discrepancy showing literal `sgd_eos.tex:1774` (`-2 * β * η * lam`) disagrees with
`L1752` at $\alpha = 1/2, \beta = 1/4, \eta = 1, \lambda = 1/5$. -/
theorem momentumKernelNormAlpha_literal_discrepancy_witness :
    momentumKernelNormAlphaLiteral (1 / 4) 1 (1 / 2) (fun _ : Fin 1 ↦ 1 / 5) ≠
      momentumKernelNormClosed (1 / 4) 1 (1 - 1 / 2) (fun _ : Fin 1 ↦ 1 / 5) := by
  rw [momentumKernelNormAlphaLiteral, momentumKernelNormClosed_def]; norm_num

/-! ### Shared generic minibatch linear-step second-moment helper -/

private noncomputable def detMinibatchStepSeq {D : ℕ}
    (step : Matrix (Fin D) (Fin D) ℝ → (Fin D → ℝ) → (Fin D → ℝ)) (z₀ : Fin D → ℝ) :
    (t : ℕ) → (Fin t → Finset (Fin D)) → (Fin D → ℝ)
  | 0, _ => z₀
  | t + 1, seq => step (minibatchDiagMatrix (seq (Fin.last t)))
      (detMinibatchStepSeq step z₀ t fun k : Fin t ↦ seq k.castSucc)

private lemma minibatchStep_measurable_memLp_indep {D B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}
    (hP : IsUniformMinibatchSeq B μ Pseq)
    (step : Matrix (Fin D) (Fin D) ℝ → (Fin D → ℝ) → (Fin D → ℝ))
    (z : ℕ → Ω → (Fin D → ℝ)) (z₀ : Fin D → ℝ)
    (hz0 : ∀ ω, z 0 ω = z₀) (hzs : ∀ t ω, z (t + 1) ω = step (Pseq t ω) (z t ω)) (t : ℕ) :
    Measurable (z t) ∧ (∀ i, MemLp (fun ω ↦ z t ω i) 2 μ) ∧ IndepFun (Pseq t) (z t) μ := by
  have := isUniformMinibatchSeq_isProbabilityMeasure hP
  rcases (isUniformMinibatchSeq_iff _ _ _).mp hP with ⟨S, hPS, _, hS_meas, hS_indep, _⟩
  have hdet : ∀ k ω, z k ω = detMinibatchStepSeq step z₀ k fun j : Fin k ↦ S j ω := by
    intro k ω; induction k with
    | zero => exact hz0 ω
    | succ k ih =>
      rw [hzs k ω, detMinibatchStepSeq]
      change step (Pseq k ω) (z k ω) = step (minibatchDiagMatrix (S k ω))
        (detMinibatchStepSeq step z₀ k fun j : Fin k ↦ S j ω)
      rw [ih, ← hPS k ω]
  have hmeas : Measurable (z t) := by
    rw [show z t = (detMinibatchStepSeq step z₀ t) ∘ fun ω (k : Fin t) ↦ S k ω from
      funext fun ω ↦ hdet t ω]
    exact (measurable_of_countable _).comp (measurable_pi_iff.mpr fun k ↦ hS_meas k.1)
  have hmem : ∀ i, MemLp (fun ω ↦ z t ω i) 2 μ := fun i ↦ by
    refine MemLp.of_bound hmeas.eval.aestronglyMeasurable
      (∑ seq : Fin t → Finset (Fin D), ‖detMinibatchStepSeq step z₀ t seq i‖)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [hdet t ω]
    exact Finset.single_le_sum (f := fun seq ↦ ‖detMinibatchStepSeq step z₀ t seq i‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _)
  have hind : IndepFun (Pseq t) (z t) μ := by
    let φ : (↥({t} : Finset ℕ) → Finset (Fin D)) → Matrix (Fin D) (Fin D) ℝ :=
      fun g ↦ minibatchDiagMatrix (g ⟨t, Finset.mem_singleton_self t⟩)
    let ψ : (↥(Finset.range t) → Finset (Fin D)) → (Fin D → ℝ) :=
      fun g ↦ detMinibatchStepSeq step z₀ t fun k : Fin t ↦ g ⟨k.1, Finset.mem_range.mpr k.2⟩
    have hcomp := (hS_indep.indepFun_finset {t} (Finset.range t) (by simp) hS_meas).comp
      (measurable_of_countable φ) (measurable_of_countable ψ)
    rw [show (φ ∘ fun ω (k : ↥({t} : Finset ℕ)) ↦ S k.1 ω) = Pseq t from
        funext fun ω ↦ (hPS t ω).symm,
      show (ψ ∘ fun ω (k : ↥(Finset.range t)) ↦ S k.1 ω) = z t from
        funext fun ω ↦ (hdet t ω).symm] at hcomp
    exact hcomp
  exact ⟨hmeas, hmem, hind⟩

private lemma vecMulVec_sandwich_stats {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ} (t : ℕ) {z : Ω → Fin D → ℝ}
    (hz : ∀ i, MemLp (fun ω ↦ z ω i) 2 μ) (hInd : IndepFun (Pseq t) z μ)
    (B₁ B₂ : Matrix (Fin D) (Fin D) ℝ) :
    let covt : Matrix (Fin D) (Fin D) ℝ := Matrix.of fun i j ↦ ∫ ω, z ω i * z ω j ∂μ
    (∀ a b, AEStronglyMeasurable (fun ω ↦ (B₁ * Matrix.vecMulVec (z ω) (z ω) * B₂) a b) μ) ∧
    (∀ a b, Integrable (fun ω ↦ (B₁ * Matrix.vecMulVec (z ω) (z ω) * B₂) a b) μ) ∧
    IndepFun (Pseq t) (fun ω ↦ B₁ * Matrix.vecMulVec (z ω) (z ω) * B₂) μ ∧
    (Matrix.of fun a b ↦ ∫ ω, (B₁ * Matrix.vecMulVec (z ω) (z ω) * B₂) a b ∂μ) =
      B₁ * covt * B₂ := by
  intro covt
  have hZ_int : ∀ x y, Integrable (fun ω ↦ z ω x * z ω y) μ :=
    fun x y ↦ (hz x).integrable_mul (hz y)
  have hW_entry : ∀ ω a b, (B₁ * Matrix.vecMulVec (z ω) (z ω) * B₂) a b =
      ∑ x, ∑ y, B₁ a x * (z ω x * z ω y) * B₂ y b := fun ω a b ↦ by
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  have hW_meas : ∀ a b,
      AEStronglyMeasurable (fun ω ↦ (B₁ * Matrix.vecMulVec (z ω) (z ω) * B₂) a b) μ :=
    fun a b ↦ by
      simp_rw [hW_entry _ a b]
      exact Finset.aestronglyMeasurable_fun_sum _ fun x _ ↦
        Finset.aestronglyMeasurable_fun_sum _ fun y _ ↦
          (((hz x).aestronglyMeasurable.mul (hz y).aestronglyMeasurable).const_mul _).mul_const _
  have hW_int : ∀ a b,
      Integrable (fun ω ↦ (B₁ * Matrix.vecMulVec (z ω) (z ω) * B₂) a b) μ := fun a b ↦ by
    simp_rw [hW_entry _ a b]
    exact integrable_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦
      ((hZ_int x y).const_mul _).mul_const _
  have hInd_W : IndepFun (Pseq t) (fun ω ↦ B₁ * Matrix.vecMulVec (z ω) (z ω) * B₂) μ := by
    let ψ : (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ := fun v ↦ B₁ * Matrix.vecMulVec v v * B₂
    have hψ : Measurable ψ := measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦ by
      rw [show (fun v ↦ ψ v a b) = fun v ↦ ∑ x, ∑ y, B₁ a x * (v x * v y) * B₂ y b from by
        ext v; simp only [ψ, Matrix.mul_apply, Matrix.vecMulVec_apply, Finset.sum_mul]
        rw [Finset.sum_comm]]
      exact Finset.measurable_sum _ fun x _ ↦ Finset.measurable_sum _ fun y _ ↦
        (((measurable_pi_apply x).mul (measurable_pi_apply y)).const_mul _).mul_const _
    exact hInd.comp measurable_id hψ
  have hEW : (Matrix.of fun a b ↦ ∫ ω, (B₁ * Matrix.vecMulVec (z ω) (z ω) * B₂) a b ∂μ) =
      B₁ * covt * B₂ := by
    ext a b; simp_rw [Matrix.of_apply, hW_entry _ a b]
    rw [integral_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦
      ((hZ_int x y).const_mul _).mul_const _]
    have hx : ∀ x, (∫ ω, ∑ y, B₁ a x * (z ω x * z ω y) * B₂ y b ∂μ) =
        ∑ y, B₁ a x * covt x y * B₂ y b := fun x ↦ by
      rw [integral_finsetSum _ fun y _ ↦ ((hZ_int x y).const_mul _).mul_const _]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [integral_mul_const, integral_const_mul]; rfl
    simp_rw [hx, Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  exact ⟨hW_meas, hW_int, hInd_W, hEW⟩

private lemma pseq_transpose_eq {D B : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ} (hP : IsUniformMinibatchSeq B μ Pseq) (t : ℕ)
    (ω : Ω) : (Pseq t ω)ᵀ = Pseq t ω := by
  rcases (isUniformMinibatchSeq_iff _ _ _).mp hP with ⟨S, hPS, _⟩
  rw [hPS t ω, minibatchDiagMatrix_def, Matrix.diagonal_transpose]

private lemma integral_matrix_mul_left {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (K : Matrix (Fin D) (Fin D) ℝ) (F : Ω → Matrix (Fin D) (Fin D) ℝ)
    (hF : ∀ a b, Integrable (fun ω ↦ F ω a b) μ) (r s : Fin D) :
    ∫ ω, (K * F ω) r s ∂μ = ∑ a, K r a * ∫ ω, F ω a s ∂μ := by
  rw [show (fun ω ↦ (K * F ω) r s) = fun ω ↦ ∑ a, K r a * F ω a s from
    funext fun ω ↦ Matrix.mul_apply, integral_finsetSum _ fun a _ ↦ (hF a s).const_mul _]
  exact Finset.sum_congr rfl fun a _ ↦ integral_const_mul _ _

private lemma integral_matrix_mul_right {D : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (F : Ω → Matrix (Fin D) (Fin D) ℝ) (K : Matrix (Fin D) (Fin D) ℝ)
    (hF : ∀ a b, Integrable (fun ω ↦ F ω a b) μ) (r s : Fin D) :
    ∫ ω, (F ω * K) r s ∂μ = ∑ b, (∫ ω, F ω r b ∂μ) * K b s := by
  rw [show (fun ω ↦ (F ω * K) r s) = fun ω ↦ ∑ b, F ω r b * K b s from
    funext fun ω ↦ Matrix.mul_apply, integral_finsetSum _ fun b _ ↦ (hF r b).mul_const _]
  exact Finset.sum_congr rfl fun b _ ↦ integral_mul_const _ _

private lemma outer_step_diff_linear_update {D B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}
    (hP : IsUniformMinibatchSeq B μ Pseq) (A₀ K H₀ : Matrix (Fin D) (Fin D) ℝ)
    (hAT : A₀ᵀ = A₀) (hKT : Kᵀ = K) (hHT : H₀ᵀ = H₀) (c : ℝ)
    (z : ℕ → Ω → Fin D → ℝ) (z₀ : Fin D → ℝ) (hz0 : ∀ ω, z 0 ω = z₀)
    (hzs : ∀ t ω, z (t + 1) ω = A₀ *ᵥ z t ω - c • (K *ᵥ (Pseq t ω *ᵥ (H₀ *ᵥ z t ω))))
    (t : ℕ) :
    let covt : Matrix (Fin D) (Fin D) ℝ := Matrix.of fun i j ↦ ∫ ω, z t ω i * z t ω j ∂μ
    (Matrix.of fun i j ↦ ∫ ω, (z (t + 1) ω i * z (t + 1) ω j - z t ω i * z t ω j) ∂μ) =
      A₀ * covt * A₀ - (c * batchFraction B D) • (K * H₀ * covt * A₀ + A₀ * covt * H₀ * K) +
        (c ^ 2 * batchFraction B D * pairBatchFraction B D) • (K * H₀ * covt * H₀ * K) +
        (c ^ 2 * batchFraction B D * (1 - pairBatchFraction B D)) •
          (K * diagPart (H₀ * covt * H₀) * K) - covt := by
  intro covt
  let step := fun (Pm : Matrix (Fin D) (Fin D) ℝ) (zv : Fin D → ℝ) ↦
    A₀ *ᵥ zv - c • (K *ᵥ (Pm *ᵥ (H₀ *ᵥ zv)))
  have hinfo := minibatchStep_measurable_memLp_indep hP step z z₀ hz0 hzs t
  have hinfo1 := minibatchStep_measurable_memLp_indep hP step z z₀ hz0 hzs (t + 1)
  obtain ⟨_, hA_int, _, hEA⟩ := vecMulVec_sandwich_stats t hinfo.2.1 hinfo.2.2 A₀ A₀
  obtain ⟨hQ_meas, hQ_int, hInd_Q, hEQ⟩ := vecMulVec_sandwich_stats t hinfo.2.1 hinfo.2.2 H₀ A₀
  obtain ⟨hM_meas, hM_int, hInd_M, hEM⟩ := vecMulVec_sandwich_stats t hinfo.2.1 hinfo.2.2 H₀ H₀
  let Q := fun ω ↦ H₀ * Matrix.vecMulVec (z t ω) (z t ω) * A₀
  let M := fun ω ↦ H₀ * Matrix.vecMulVec (z t ω) (z t ω) * H₀
  have hPQ := integral_minibatchDiagMatrix_mul_of_indep hP t hQ_meas hInd_Q
  have hPMP := integral_minibatchDiagMatrix_mul_self_of_indep hP t hM_meas hInd_M
  have hPQ_int : ∀ a b, Integrable (fun ω ↦ (Pseq t ω * Q ω) a b) μ :=
    fun a b ↦ integrable_minibatchDiagMatrix_mul_entry hP t hQ_int a b
  have hPMP_int : ∀ a b, Integrable (fun ω ↦ (Pseq t ω * M ω * Pseq t ω) a b) μ :=
    fun a b ↦ integrable_minibatchDiagMatrix_mul_mul_entry hP t t hM_int a b
  have hKPQ_int : ∀ r s, Integrable (fun ω ↦ (K * (Pseq t ω * Q ω)) r s) μ := fun r s ↦ by
    simp only [Matrix.mul_apply]; exact integrable_finsetSum _ fun a _ ↦ (hPQ_int a s).const_mul _
  have h_pt : ∀ ω i j, z (t + 1) ω i * z (t + 1) ω j =
      (A₀ * Matrix.vecMulVec (z t ω) (z t ω) * A₀) i j -
        c * ((K * (Pseq t ω * Q ω)) i j + (K * (Pseq t ω * Q ω)) j i) +
        c ^ 2 * (K * (Pseq t ω * M ω * Pseq t ω) * K) i j := fun ω i j ↦ by
    set zt := z t ω
    have h1 : Matrix.vecMulVec (A₀ *ᵥ zt) (A₀ *ᵥ zt) = A₀ * Matrix.vecMulVec zt zt * A₀ := by
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, hAT]
    have h2 : Matrix.vecMulVec (K *ᵥ (Pseq t ω *ᵥ (H₀ *ᵥ zt))) (A₀ *ᵥ zt) =
        K * (Pseq t ω * Q ω) := by
      dsimp only [Q]; rw [Matrix.mul_assoc H₀, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose,
        hAT, Matrix.mul_vecMulVec, Matrix.mul_vecMulVec, Matrix.mul_vecMulVec]
    have h3 : Matrix.vecMulVec (K *ᵥ (Pseq t ω *ᵥ (H₀ *ᵥ zt)))
        (K *ᵥ (Pseq t ω *ᵥ (H₀ *ᵥ zt))) = K * (Pseq t ω * M ω * Pseq t ω) * K := by
      symm; dsimp only [M]
      rw [show K * (Pseq t ω * (H₀ * Matrix.vecMulVec zt zt * H₀) * Pseq t ω) * K =
          ((K * Pseq t ω * H₀) * Matrix.vecMulVec zt zt) * (H₀ * Pseq t ω * K) by
        simp only [Matrix.mul_assoc], Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
        ← Matrix.mulVec_transpose, Matrix.transpose_mul, Matrix.transpose_mul, hKT,
        pseq_transpose_eq hP t ω, hHT, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hu := congrFun (congrFun h1 i) j; have hv := congrFun (congrFun h2 i) j
    have hw := congrFun (congrFun h2 j) i; have hk := congrFun (congrFun h3 i) j
    simp only [Matrix.vecMulVec_apply] at hu hv hw hk
    simp only [hzs t ω, zt, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination hu - c * (hv + hw) + c ^ 2 * hk
  have e2 : ∀ r s, ∫ ω, (K * (Pseq t ω * Q ω)) r s ∂μ =
      batchFraction B D * (K * H₀ * covt * A₀) r s := fun r s ↦ by
    rw [integral_matrix_mul_left K (fun ω ↦ Pseq t ω * Q ω) hPQ_int r s]
    have ha (a : Fin D) :
        ∫ ω, (Pseq t ω * Q ω) a s ∂μ = batchFraction B D * (H₀ * covt * A₀) a s := by
      have h' := congrFun (congrFun hEQ a) s; simp only [Matrix.of_apply] at h'; rw [hPQ a s, h']
    rw [Finset.sum_congr rfl fun a _ ↦ congrArg (K r a * ·) (ha a)]
    simp_rw [← mul_assoc, mul_comm (K r _), mul_assoc]; rw [← Finset.mul_sum, ← Matrix.mul_apply]
  have e3 : ∀ i j, ∫ ω, (K * (Pseq t ω * M ω * Pseq t ω) * K) i j ∂μ =
      (batchFraction B D * pairBatchFraction B D) * (K * H₀ * covt * H₀ * K) i j +
        (batchFraction B D * (1 - pairBatchFraction B D)) *
          (K * diagPart (H₀ * covt * H₀) * K) i j := fun i j ↦ by
    have hKM_int (a b) : Integrable (fun ω ↦ (K * (Pseq t ω * M ω * Pseq t ω)) a b) μ := by
      simp only [Matrix.mul_apply]
      exact integrable_finsetSum _ fun x _ ↦ (hPMP_int x b).const_mul _
    rw [integral_matrix_mul_right (fun ω ↦ K * (Pseq t ω * M ω * Pseq t ω)) K hKM_int i j]
    have hb : ∀ b, ∫ ω, (K * (Pseq t ω * M ω * Pseq t ω)) i b ∂μ =
        ∑ a, K i a * ((batchFraction B D * pairBatchFraction B D) * (H₀ * covt * H₀) a b +
          (batchFraction B D * (1 - pairBatchFraction B D)) *
            diagPart (H₀ * covt * H₀) a b) := fun b ↦ by
      rw [integral_matrix_mul_left K (fun ω ↦ Pseq t ω * M ω * Pseq t ω) hPMP_int i b]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have h := congrFun (congrFun hPMP a) b
      simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h
      rw [h, ← hEM]; rfl
    rw [Finset.sum_congr rfl fun b _ ↦ congrArg (· * K b j) (hb b)]
    rw [show (∑ b, (∑ a, K i a * ((batchFraction B D * pairBatchFraction B D) *
          (H₀ * covt * H₀) a b + (batchFraction B D * (1 - pairBatchFraction B D)) *
          diagPart (H₀ * covt * H₀) a b)) * K b j) =
        (batchFraction B D * pairBatchFraction B D) *
            ∑ b, (∑ a, K i a * (H₀ * covt * H₀) a b) * K b j +
          (batchFraction B D * (1 - pairBatchFraction B D)) *
            ∑ b, (∑ a, K i a * diagPart (H₀ * covt * H₀) a b) * K b j by
      simp only [mul_add, Finset.sum_add_distrib, add_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    congr 1; congr 1
    rw [show K * H₀ * covt * H₀ * K = K * (H₀ * covt * H₀) * K by simp only [Matrix.mul_assoc]]
    rfl
  have hT_eq : ∀ i j, (K * H₀ * covt * A₀) j i = (A₀ * covt * H₀ * K) i j := fun i j ↦ by
    have hcovT : covtᵀ = covt := by ext a b; simp [covt, mul_comm]
    simpa [Matrix.mul_assoc, hAT, hKT, hHT, hcovT] using congrFun (congrFun
      (show (K * H₀ * covt * A₀)ᵀ = A₀ * covt * H₀ * K by
        simp [Matrix.mul_assoc, hAT, hKT, hHT, hcovT]) i) j
  have hz_int : ∀ i j, Integrable (fun ω ↦ z t ω i * z t ω j) μ :=
    fun i j ↦ (hinfo.2.1 i).integrable_mul (hinfo.2.1 j)
  have hzn_int : ∀ i j, Integrable (fun ω ↦ z (t + 1) ω i * z (t + 1) ω j) μ :=
    fun i j ↦ (hinfo1.2.1 i).integrable_mul (hinfo1.2.1 j)
  ext i j; rw [Matrix.of_apply, integral_sub (hzn_int i j) (hz_int i j)]
  have i2 : Integrable (fun ω ↦ c * ((K * (Pseq t ω * Q ω)) i j +
      (K * (Pseq t ω * Q ω)) j i)) μ := ((hKPQ_int i j).add (hKPQ_int j i)).const_mul c
  have i3 : Integrable (fun ω ↦ c ^ 2 * (K * (Pseq t ω * M ω * Pseq t ω) * K) i j) μ := by
    simp only [Matrix.mul_apply]
    exact (integrable_finsetSum _ fun b _ ↦ (integrable_finsetSum _ fun a _ ↦
      (hPMP_int a b).const_mul _).mul_const _).const_mul _
  have i12 : Integrable (fun ω ↦ (A₀ * Matrix.vecMulVec (z t ω) (z t ω) * A₀) i j -
      c * ((K * (Pseq t ω * Q ω)) i j + (K * (Pseq t ω * Q ω)) j i)) μ :=
    (hA_int i j).sub i2
  rw [show (∫ ω, z (t + 1) ω i * z (t + 1) ω j ∂μ) = (A₀ * covt * A₀) i j -
      c * (batchFraction B D * (K * H₀ * covt * A₀) i j +
        batchFraction B D * (A₀ * covt * H₀ * K) i j) + c ^ 2 *
          ((batchFraction B D * pairBatchFraction B D) * (K * H₀ * covt * H₀ * K) i j +
            (batchFraction B D * (1 - pairBatchFraction B D)) *
              (K * diagPart (H₀ * covt * H₀) * K) i j) by
    simp_rw [h_pt]
    rw [integral_add i12 i3, integral_sub (hA_int i j) i2, integral_const_mul,
      integral_const_mul, integral_add (hKPQ_int i j) (hKPQ_int j i), e2 i j, e2 j i, hT_eq i j,
      e3 i j, ← congrFun (congrFun hEA i) j]; rfl]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, covt,
    Matrix.of_apply]; ring

/-! ### Appendix A.6: $L^2$ Regularization (`app:s_eos_l2`) -/

/-- Parameter trajectory $\boldsymbol{\theta}_t$ under $L^2$-regularized linearized SGD. -/
noncomputable def l2SgdParamSeq {D P : ℕ} (η ρ : ℝ) (J : Matrix (Fin D) (Fin P) ℝ) {Ω : Type*}
    (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (θInit : Fin P → ℝ) : ℕ → Ω → (Fin P → ℝ)
  | 0, _ => θInit
  | t + 1, ω =>
      let θt := l2SgdParamSeq η ρ J Pseq θInit t ω
      θt - η • (Jᵀ *ᵥ (Pseq t ω *ᵥ (J *ᵥ θt)) + ρ • θt)

@[simp] theorem l2SgdParamSeq_zero {D P : ℕ} (η ρ : ℝ) (J : Matrix (Fin D) (Fin P) ℝ)
    {Ω : Type*} (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (θInit : Fin P → ℝ) (ω : Ω) :
    l2SgdParamSeq η ρ J Pseq θInit 0 ω = θInit := by rfl

@[simp] theorem l2SgdParamSeq_succ {D P : ℕ} (η ρ : ℝ) (J : Matrix (Fin D) (Fin P) ℝ)
    {Ω : Type*} (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (θInit : Fin P → ℝ) (t : ℕ) (ω : Ω) :
    l2SgdParamSeq η ρ J Pseq θInit (t + 1) ω =
      let θt := l2SgdParamSeq η ρ J Pseq θInit t ω
      θt - η • (Jᵀ *ᵥ (Pseq t ω *ᵥ (J *ᵥ θt)) + ρ • θt) := by rfl

/-- Residual trajectory $\mathbf{z}_t$ under $L^2$-regularized linearized SGD. Note:
`sgd_eos.tex:1813` prints $\rho\mathbf{J}^\top\boldsymbol{\theta}_t$ as a typo for
$\rho\mathbf{J}\boldsymbol{\theta}_t = \rho\mathbf{z}_t$ (matching `L1817`). -/
noncomputable def l2SgdResidualSeq {D P : ℕ} (η ρ : ℝ) (J : Matrix (Fin D) (Fin P) ℝ)
    {Ω : Type*} (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (z₀ : Fin D → ℝ) :
    ℕ → Ω → (Fin D → ℝ)
  | 0, _ => z₀
  | t + 1, ω =>
      let zt := l2SgdResidualSeq η ρ J Pseq z₀ t ω
      zt - η • ((J * Jᵀ) *ᵥ (Pseq t ω *ᵥ zt) + ρ • zt)

@[simp] theorem l2SgdResidualSeq_zero {D P : ℕ} (η ρ : ℝ) (J : Matrix (Fin D) (Fin P) ℝ)
    {Ω : Type*} (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (z₀ : Fin D → ℝ) (ω : Ω) :
    l2SgdResidualSeq η ρ J Pseq z₀ 0 ω = z₀ := by rfl

@[simp] theorem l2SgdResidualSeq_succ {D P : ℕ} (η ρ : ℝ) (J : Matrix (Fin D) (Fin P) ℝ)
    {Ω : Type*} (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (z₀ : Fin D → ℝ) (t : ℕ) (ω : Ω) :
    l2SgdResidualSeq η ρ J Pseq z₀ (t + 1) ω =
      let zt := l2SgdResidualSeq η ρ J Pseq z₀ t ω
      zt - η • ((J * Jᵀ) *ᵥ (Pseq t ω *ᵥ zt) + ρ • zt) := by rfl

/-- Function-space closure `J *ᵥ l2SgdParamSeq ... = l2SgdResidualSeq ...`. -/
theorem l2SgdParamSeq_residual_closure {D P : ℕ} (η ρ : ℝ) (J : Matrix (Fin D) (Fin P) ℝ)
    {Ω : Type*} (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (θInit : Fin P → ℝ) (t : ℕ) (ω : Ω) :
    J *ᵥ l2SgdParamSeq η ρ J Pseq θInit t ω =
      l2SgdResidualSeq η ρ J Pseq (J *ᵥ θInit) t ω := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [l2SgdParamSeq_succ, l2SgdResidualSeq_succ]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, ih]

/-- Exact finite-$D$ second-moment operator for $L^2$-regularized linearized SGD. -/
noncomputable def l2CovDynamicsOp (η ρ : ℝ) (B D : ℕ)
    (K covMat : Matrix (Fin D) (Fin D) ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  let β := batchFraction B D; let βt := pairBatchFraction B D; let Dmat := β • K + ρ • 1
  covMat - η • (Dmat * covMat + covMat * Dmat) + η ^ 2 • (Dmat * covMat * Dmat) +
    (β * (βt - β) * η ^ 2) • (K * covMat * K) +
    (β * (1 - βt) * η ^ 2) • (K * diagPart covMat * K)

theorem l2CovDynamicsOp_def (η ρ : ℝ) (B D : ℕ) (K covMat : Matrix (Fin D) (Fin D) ℝ) :
    l2CovDynamicsOp η ρ B D K covMat =
      let β := batchFraction B D; let βt := pairBatchFraction B D; let Dmat := β • K + ρ • 1
      covMat - η • (Dmat * covMat + covMat * Dmat) + η ^ 2 • (Dmat * covMat * Dmat) +
        (β * (βt - β) * η ^ 2) • (K * covMat * K) +
        (β * (1 - βt) * η ^ 2) • (K * diagPart covMat * K) := by rfl

/-- With-replacement ($\tilde{\beta} = \beta$) second-moment operator (`sgd_eos.tex:1826`). -/
noncomputable def l2CovDynamicsOpWR (η ρ : ℝ) (B D : ℕ)
    (K covMat : Matrix (Fin D) (Fin D) ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  let β := batchFraction B D; let Dmat := β • K + ρ • 1
  covMat - η • (Dmat * covMat + covMat * Dmat) + η ^ 2 • (Dmat * covMat * Dmat) +
    (β * (1 - β) * η ^ 2) • (K * diagPart covMat * K)

theorem l2CovDynamicsOpWR_def (η ρ : ℝ) (B D : ℕ) (K covMat : Matrix (Fin D) (Fin D) ℝ) :
    l2CovDynamicsOpWR η ρ B D K covMat =
      let β := batchFraction B D; let Dmat := β • K + ρ • 1
      covMat - η • (Dmat * covMat + covMat * Dmat) + η ^ 2 • (Dmat * covMat * Dmat) +
        (β * (1 - β) * η ^ 2) • (K * diagPart covMat * K) := by rfl

/-- When $\tilde{\beta} = \beta$, `l2CovDynamicsOp` coincides with `l2CovDynamicsOpWR`. -/
theorem l2CovDynamicsOp_eq_WR_of_pairBatchFraction_eq (η ρ : ℝ) (B D : ℕ)
    (K covMat : Matrix (Fin D) (Fin D) ℝ) (hβ : pairBatchFraction B D = batchFraction B D) :
    l2CovDynamicsOp η ρ B D K covMat = l2CovDynamicsOpWR η ρ B D K covMat := by
  simp [l2CovDynamicsOp_def, l2CovDynamicsOpWR_def, hβ]

/-- Exact trajectory second-moment expectation (`sgd_eos.tex:1826-1827`) for
`l2SgdResidualSeq`. -/
theorem l2SgdResidualSeq_outer_step {D P B : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ} (hP : IsUniformMinibatchSeq B μ Pseq) (η ρ : ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) (z₀ : Fin D → ℝ) (t : ℕ) :
    let z := l2SgdResidualSeq η ρ J Pseq z₀
    let covt : Matrix (Fin D) (Fin D) ℝ := Matrix.of fun i j ↦ ∫ ω, z t ω i * z t ω j ∂μ
    (Matrix.of fun i j ↦ ∫ ω, (z (t + 1) ω i * z (t + 1) ω j - z t ω i * z t ω j) ∂μ) =
      l2CovDynamicsOp η ρ B D (J * Jᵀ) covt - covt := by
  intro z covt
  have hstep := outer_step_diff_linear_update hP ((1 - η * ρ) • 1) (J * Jᵀ) 1
    (by simp) (by simp) (by simp) η z z₀ (fun _ ↦ rfl) (fun k ω ↦ by
      simp only [z, l2SgdResidualSeq_succ, Matrix.one_mulVec]
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul, one_smul, smul_add, smul_smul]; abel) t
  rw [hstep]; ext i j
  simp only [l2CovDynamicsOp_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, smul_mul_assoc,
    Matrix.one_mul, Matrix.mul_one]; ring

/-- With-replacement specialization of `l2SgdResidualSeq_outer_step` (`sgd_eos.tex:1826`). -/
theorem l2SgdResidualSeq_outer_step_WR {D P B : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ} (hP : IsUniformMinibatchSeq B μ Pseq) (η ρ : ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) (z₀ : Fin D → ℝ) (t : ℕ)
    (hβ : pairBatchFraction B D = batchFraction B D) :
    let z := l2SgdResidualSeq η ρ J Pseq z₀
    let covt : Matrix (Fin D) (Fin D) ℝ := Matrix.of fun i j ↦ ∫ ω, z t ω i * z t ω j ∂μ
    (Matrix.of fun i j ↦ ∫ ω, (z (t + 1) ω i * z (t + 1) ω j - z t ω i * z t ω j) ∂μ) =
      l2CovDynamicsOpWR η ρ B D (J * Jᵀ) covt - covt := by
  intro z covt
  rw [l2SgdResidualSeq_outer_step hP η ρ J z₀ t,
    l2CovDynamicsOp_eq_WR_of_pairBatchFraction_eq η ρ B D _ _ hβ]

/-- Diagonal covariance evolution operator under $L^2$ regularization (`sgd_eos.tex:1833`). -/
def l2DiagCovOperator (η ρ β : ℝ) {n : Type*} [Fintype n] [DecidableEq n]
    (Λ C : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 - (β * η) • Λ - (η * ρ) • 1) ^ 2 + (β * (1 - β) * η ^ 2) • (Λ ^ 2 * C)

theorem l2DiagCovOperator_def (η ρ β : ℝ) {n : Type*} [Fintype n] [DecidableEq n]
    (Λ C : Matrix n n ℝ) :
    l2DiagCovOperator η ρ β Λ C =
      (1 - (β * η) • Λ - (η * ρ) • 1) ^ 2 + (β * (1 - β) * η ^ 2) • (Λ ^ 2 * C) := by rfl

/-- Projection of `l2CovDynamicsOpWR` onto the diagonal eigenprojection vector $\mathbf{p}$
recovers `l2DiagCovOperator` (`sgd_eos.tex:1833`). -/
theorem diag_l2CovDynamicsOpWR_eq_l2DiagCovOperator_mulVec {D : ℕ} (η ρ : ℝ) (B : ℕ)
    {V : Matrix (Fin D) (Fin D) ℝ} (hVT : Vᵀ * V = 1) (hVV : V * Vᵀ = 1)
    (lam p : Fin D → ℝ) :
    let Λ := Matrix.diagonal lam; let K := V * Λ * Vᵀ; let cov := V * Matrix.diagonal p * Vᵀ
    Matrix.diag (Vᵀ * l2CovDynamicsOpWR η ρ B D K cov * V) =
      l2DiagCovOperator η ρ (batchFraction B D) Λ (modeCouplingMatrix V) *ᵥ p := by
  intro Λ K cov
  have hconj : ∀ d : Fin D → ℝ, Vᵀ * (V * Matrix.diagonal d * Vᵀ) * V = Matrix.diagonal d :=
    fun d ↦ by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ V, hVT, Matrix.one_mul, Matrix.mul_one]
  have hΛ : Vᵀ * K * V = Λ := hconj lam
  have hS : Vᵀ * cov * V = Matrix.diagonal p := hconj p
  have conj_mul : ∀ A C : Matrix (Fin D) (Fin D) ℝ,
      Vᵀ * (A * C) * V = (Vᵀ * A * V) * (Vᵀ * C * V) := fun A C ↦ by
    rw [show Vᵀ * (A * C) * V = Vᵀ * A * (V * Vᵀ) * C * V by
      rw [hVV, Matrix.mul_one]; simp only [Matrix.mul_assoc]]; simp only [Matrix.mul_assoc]
  set β := batchFraction B D; set Dmat := β • K + ρ • 1; set M := β • Λ + ρ • 1
  have hM : Vᵀ * Dmat * V = M := by simp [Dmat, M, Matrix.mul_add, Matrix.add_mul, hΛ, hVT]
  have hV_conj : Vᵀ * l2CovDynamicsOpWR η ρ B D K cov * V =
      Matrix.diagonal p - η • (M * Matrix.diagonal p + Matrix.diagonal p * M) +
        η ^ 2 • (M * Matrix.diagonal p * M) +
        (β * (1 - β) * η ^ 2) • (Λ * (Vᵀ * diagPart cov * V) * Λ) := by
    rw [l2CovDynamicsOpWR_def]; dsimp only
    change Vᵀ * (cov - η • (Dmat * cov + cov * Dmat) + η ^ 2 • (Dmat * cov * Dmat) +
      (β * (1 - β) * η ^ 2) • (K * diagPart cov * K)) * V = _
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, smul_mul_assoc, hS, conj_mul, hM, hΛ]
  rw [hV_conj]; ext bt
  have hdiag_S : ∀ α : Fin D, cov α α = ∑ γ : Fin D, (V α γ) ^ 2 * p γ := fun α ↦ by
    simp only [cov, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hC : (Vᵀ * diagPart cov * V) bt bt = (modeCouplingMatrix V *ᵥ p) bt := by
    simp only [Matrix.mul_apply, diagPart_def, Matrix.diagonal_apply, Matrix.diag_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply,
      Matrix.mulVec, dotProduct, modeCouplingMatrix_apply]
    simp_rw [hdiag_S, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hM_diag : M = Matrix.diagonal fun i ↦ β * lam i + ρ := by
    ext i j; by_cases hij : i = j <;> simp [M, Λ, hij]
  have hD_diag : 1 - (β * η) • Λ - (η * ρ) • 1 =
      Matrix.diagonal fun i ↦ 1 - β * η * lam i - η * ρ := by
    ext i j; by_cases hij : i = j <;> simp [Λ, hij]
  have hΛC : (Λ * (Vᵀ * diagPart cov * V) * Λ) bt bt =
      lam bt ^ 2 * (modeCouplingMatrix V *ᵥ p) bt := by
    dsimp only [Λ]; rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal, hC]; ring
  have hD_sq : (((1 - (β * η) • Λ - (η * ρ) • 1) ^ 2) *ᵥ p) bt =
      (1 - β * η * lam bt - η * ρ) ^ 2 * p bt := by
    rw [hD_diag, Matrix.diagonal_pow, Matrix.mulVec_diagonal]; simp
  have hΛ2C : ((Λ ^ 2 * modeCouplingMatrix V) *ᵥ p) bt =
      lam bt ^ 2 * (modeCouplingMatrix V *ᵥ p) bt := by
    dsimp only [Λ]; rw [← Matrix.mulVec_mulVec, Matrix.diagonal_pow, Matrix.mulVec_diagonal]; simp
  simp only [Matrix.diag_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, l2DiagCovOperator_def, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.smul_apply]
  rw [hΛC, hD_sq, hΛ2C, hM_diag]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_apply_eq]; ring

/-- High-dimensional noise kernel norm under $L^2$ regularization (`sgd_eos.tex:1838`). -/
noncomputable def noiseKernelNormL2HD (β η ρ : ℝ) {n : Type*} [Fintype n] (lam : n → ℝ) : ℝ :=
  β * (1 - β) * ∑ α : n, η ^ 2 * (lam α) ^ 2 / (1 - (1 - β * η * lam α - η * ρ) ^ 2)

theorem noiseKernelNormL2HD_def (β η ρ : ℝ) {n : Type*} [Fintype n] (lam : n → ℝ) :
    noiseKernelNormL2HD β η ρ lam = β * (1 - β) *
      ∑ α : n, η ^ 2 * (lam α) ^ 2 / (1 - (1 - β * η * lam α - η * ρ) ^ 2) := by rfl

/-- Algebraic equivalence of `noiseKernelNormL2HD` (`L1838`) to `sgd_eos.tex:1848`. -/
theorem noiseKernelNormL2HD_eq_L1848 (β η ρ : ℝ) {n : Type*} [Fintype n] (lam : n → ℝ)
    (hβ : β ≠ 0) :
    noiseKernelNormL2HD β η ρ lam =
      (β⁻¹ - 1) * ∑ α : n, (β ^ 2 * η ^ 2 * (lam α) ^ 2) /
        (2 * (β * η * lam α + η * ρ) - (β * η * lam α + η * ρ) ^ 2) := by
  rw [noiseKernelNormL2HD_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [show 1 - (1 - β * η * lam α - η * ρ) ^ 2 =
    2 * (β * η * lam α + η * ρ) - (β * η * lam α + η * ρ) ^ 2 by ring]; field_simp [hβ]

/-- Algebraic equivalence of `noiseKernelNormL2HD` (`L1838`) to the corrected `sgd_eos.tex:1852`
form (with $2\rho/(\beta\lambda_\alpha)$ and $\eta\rho^2/(\beta\lambda_\alpha)$). -/
theorem noiseKernelNormL2HD_eq_L1852 (β η ρ : ℝ) {n : Type*} [Fintype n] (lam : n → ℝ)
    (hβ : β ≠ 0) (hη : η ≠ 0) (hlam : ∀ α, lam α ≠ 0) :
    noiseKernelNormL2HD β η ρ lam =
      (β⁻¹ - 1) * ∑ α : n, (β * η * lam α) /
        (2 - β * η * lam α + 2 * ρ / (β * lam α) - 2 * η * ρ - η * ρ ^ 2 / (β * lam α)) := by
  rw [noiseKernelNormL2HD_eq_L1848 β η ρ lam hβ, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hα := hlam α
  rw [show 2 - β * η * lam α + 2 * ρ / (β * lam α) - 2 * η * ρ - η * ρ ^ 2 / (β * lam α) =
      (2 * (β * η * lam α + η * ρ) - (β * η * lam α + η * ρ) ^ 2) / (β * η * lam α) by
    field_simp [hβ, hη, hα]; ring]
  by_cases hd : 2 * (β * η * lam α + η * ρ) - (β * η * lam α + η * ρ) ^ 2 = 0
  · simp [hd]
  · field_simp [hβ, hη, hα, hd]

/-- Concrete witness showing literal `sgd_eos.tex:1852` differs from `L1838` and `L1848`. -/
theorem noiseKernelNormL2HD_L1852_literal_discrepancy :
    let β : ℝ := 1 / 2; let η : ℝ := 1; let ρ : ℝ := 1 / 4; let lam : Fin 1 → ℝ := fun _ ↦ 1
    noiseKernelNormL2HD β η ρ lam ≠
      (β⁻¹ - 1) * ∑ α : Fin 1, (β * η * lam α) /
        (2 - β * η * lam α + ρ / lam α - 2 * η * ρ - η * ρ ^ 2 / lam α) := by
  intro β η ρ lam; rw [noiseKernelNormL2HD_def]; norm_num [β, η, ρ, lam]

/-- Monotonicity of `noiseKernelNormL2HD` with respect to $L^2$ regularization $\rho \ge 0$
(`sgd_eos.tex:1842`) under $2\beta\eta\lambda_\alpha + \eta\rho \le 2$. -/
theorem noiseKernelNormL2HD_le_zero (β η ρ : ℝ) {n : Type*} [Fintype n] (lam : n → ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    (hlam0 : ∀ α, 0 ≤ β * η * lam α) (hstab : ∀ α, 2 * (β * η * lam α) + η * ρ ≤ 2) :
    noiseKernelNormL2HD β η ρ lam ≤ noiseKernelNormL2HD β η 0 lam := by
  by_cases hβz : β = 0; · simp [noiseKernelNormL2HD_def, hβz]
  rw [noiseKernelNormL2HD_def, noiseKernelNormL2HD_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ ↦ ?_)
    (mul_nonneg hβ0 (sub_nonneg.mpr hβ1))
  set s := β * η * lam α; set r := η * ρ; have hr : 0 ≤ r := mul_nonneg hη hρ
  by_cases hs0 : s = 0
  · rcases mul_eq_zero.mp hs0 with h | hlam'
    · simp [(mul_eq_zero.mp h).resolve_left hβz]
    · simp [hlam']
  · have hs_pos : 0 < s := lt_of_le_of_ne (hlam0 α) (Ne.symm hs0)
    have hs_lt : s < 2 := by linarith [hstab α]
    have hd_ge : 1 - (1 - s) ^ 2 ≤ 1 - (1 - s - r) ^ 2 := by
      have : (1 - (1 - s - r) ^ 2) - (1 - (1 - s) ^ 2) = r * (2 - 2 * s - r) := by ring
      have : 0 ≤ r * (2 - 2 * s - r) := mul_nonneg hr (by linarith [hstab α]); linarith
    simp only [mul_zero, sub_zero]
    exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg η) (sq_nonneg _)) (by nlinarith) hd_ge

/-- Concrete counterexample showing `sgd_eos.tex:1842` fails without
$2\beta\eta\lambda_\alpha + \eta\rho \le 2$. -/
theorem noiseKernelNormL2HD_counterexample :
    noiseKernelNormL2HD (1 / 2) 1 0 (fun _ : Fin 1 ↦ 3) <
      noiseKernelNormL2HD (1 / 2) 1 (1 / 4) (fun _ : Fin 1 ↦ 3) := by
  rw [noiseKernelNormL2HD_def, noiseKernelNormL2HD_def]; norm_num

/-! ### Appendix A.7: Beyond MSE Loss (`app:non_mse_loss`) -/

/-- Linearized residual trajectory near a minimum $\mathbf{z}^*$ (`sgd_eos.tex:1920`). -/
noncomputable def nonMseLinResidualSeq {D P : ℕ} (η : ℝ) (B : ℕ)
    (J : Matrix (Fin D) (Fin P) ℝ) (H : Matrix (Fin D) (Fin D) ℝ) {Ω : Type*}
    (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (z₀ : Fin D → ℝ) : ℕ → Ω → (Fin D → ℝ)
  | 0, _ => z₀
  | t + 1, ω =>
      let zt := nonMseLinResidualSeq η B J H Pseq z₀ t ω
      zt - (η / (B : ℝ)) • ((J * Jᵀ * Pseq t ω * H) *ᵥ zt)

@[simp] theorem nonMseLinResidualSeq_zero {D P : ℕ} (η : ℝ) (B : ℕ)
    (J : Matrix (Fin D) (Fin P) ℝ) (H : Matrix (Fin D) (Fin D) ℝ) {Ω : Type*}
    (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (z₀ : Fin D → ℝ) (ω : Ω) :
    nonMseLinResidualSeq η B J H Pseq z₀ 0 ω = z₀ := by rfl

@[simp] theorem nonMseLinResidualSeq_succ {D P : ℕ} (η : ℝ) (B : ℕ)
    (J : Matrix (Fin D) (Fin P) ℝ) (H : Matrix (Fin D) (Fin D) ℝ) {Ω : Type*}
    (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (z₀ : Fin D → ℝ) (t : ℕ) (ω : Ω) :
    nonMseLinResidualSeq η B J H Pseq z₀ (t + 1) ω =
      let zt := nonMseLinResidualSeq η B J H Pseq z₀ t ω
      zt - (η / (B : ℝ)) • ((J * Jᵀ * Pseq t ω * H) *ᵥ zt) := by rfl

/-- Exact finite-$D$ second-moment operator for `nonMseLinResidualSeq` (`sgd_eos.tex:1920`). -/
noncomputable def nonMseCovDynamicsOp (η : ℝ) (B D : ℕ) {P : ℕ} (H : Matrix (Fin D) (Fin D) ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) (covMat : Matrix (Fin D) (Fin D) ℝ) :
    Matrix (Fin D) (Fin D) ℝ :=
  let K := J * Jᵀ; let β := batchFraction B D; let βt := pairBatchFraction B D
  covMat - (η / (D : ℝ)) • (K * H * covMat + covMat * H * K) +
    (βt * β⁻¹ * η ^ 2 / (D : ℝ) ^ 2) • (K * H * covMat * H * K) +
    ((β⁻¹ - βt * β⁻¹) * η ^ 2 / (D : ℝ) ^ 2) • (K * diagPart (H * covMat * H) * K)

theorem nonMseCovDynamicsOp_def (η : ℝ) (B D : ℕ) {P : ℕ} (H : Matrix (Fin D) (Fin D) ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) (covMat : Matrix (Fin D) (Fin D) ℝ) :
    nonMseCovDynamicsOp η B D H J covMat =
      let K := J * Jᵀ; let β := batchFraction B D; let βt := pairBatchFraction B D
      covMat - (η / (D : ℝ)) • (K * H * covMat + covMat * H * K) +
        (βt * β⁻¹ * η ^ 2 / (D : ℝ) ^ 2) • (K * H * covMat * H * K) +
        ((β⁻¹ - βt * β⁻¹) * η ^ 2 / (D : ℝ) ^ 2) • (K * diagPart (H * covMat * H) * K) := by rfl

/-- With-replacement operator (`sgd_eos.tex:1928-1929`, exact when $\mathbf{H}$ is diagonal). -/
noncomputable def nonMseCovDynamicsOpWR (η : ℝ) (B D : ℕ) {P : ℕ} (H : Matrix (Fin D) (Fin D) ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) (covMat : Matrix (Fin D) (Fin D) ℝ) :
    Matrix (Fin D) (Fin D) ℝ :=
  let K := J * Jᵀ; let β := batchFraction B D
  covMat - (η / (D : ℝ)) • (K * H * covMat + covMat * H * K) +
    (η ^ 2 / (D : ℝ) ^ 2) • (K * H * covMat * H * K) +
    ((β⁻¹ - 1) * η ^ 2 / (D : ℝ) ^ 2) • (K * H * diagPart covMat * H * K)

theorem nonMseCovDynamicsOpWR_def (η : ℝ) (B D : ℕ) {P : ℕ} (H : Matrix (Fin D) (Fin D) ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) (covMat : Matrix (Fin D) (Fin D) ℝ) :
    nonMseCovDynamicsOpWR η B D H J covMat =
      let K := J * Jᵀ; let β := batchFraction B D
      covMat - (η / (D : ℝ)) • (K * H * covMat + covMat * H * K) +
        (η ^ 2 / (D : ℝ) ^ 2) • (K * H * covMat * H * K) +
        ((β⁻¹ - 1) * η ^ 2 / (D : ℝ) ^ 2) • (K * H * diagPart covMat * H * K) := by rfl

/-- When `H` is diagonal and $\tilde{\beta} = \beta$, `nonMseCovDynamicsOp` coincides with
`nonMseCovDynamicsOpWR` (`sgd_eos.tex:1928-1929`). -/
theorem nonMseCovDynamicsOp_eq_WR_of_isDiag (η : ℝ) (B D : ℕ) (hB : 1 ≤ B) (hD : 1 ≤ D) {P : ℕ}
    {H : Matrix (Fin D) (Fin D) ℝ} (hH : H.IsDiag) (J : Matrix (Fin D) (Fin P) ℝ)
    (covMat : Matrix (Fin D) (Fin D) ℝ) (hβ : pairBatchFraction B D = batchFraction B D) :
    nonMseCovDynamicsOp η B D H J covMat = nonMseCovDynamicsOpWR η B D H J covMat := by
  have hβ0 : batchFraction B D ≠ 0 := by
    rw [batchFraction_def]
    exact div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
  have hdiag : diagPart (H * covMat * H) = H * diagPart covMat * H := by
    rw [← hH.diagonal_diag]; ext i j; by_cases hij : i = j
    · subst hij; simp [diagPart_def, Matrix.diagonal_mul, Matrix.mul_diagonal]
    · simp [diagPart_def, Matrix.mul_diagonal, hij]
  simp only [nonMseCovDynamicsOp_def, nonMseCovDynamicsOpWR_def, hβ, hdiag]
  rw [mul_inv_cancel₀ hβ0, one_mul]; simp [Matrix.mul_assoc]

/-- Exact finite-$D$ second-moment step expectation for `nonMseLinResidualSeq`
(`sgd_eos.tex:1928-1929`). -/
theorem nonMseLinResidualSeq_outer_step {D P B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}
    (hP : IsUniformMinibatchSeq B μ Pseq) (hB : 1 ≤ B) (η : ℝ) (J : Matrix (Fin D) (Fin P) ℝ)
    {H : Matrix (Fin D) (Fin D) ℝ} (hH : H.IsHermitian) (z₀ : Fin D → ℝ) (t : ℕ) :
    let z := nonMseLinResidualSeq η B J H Pseq z₀
    let covt : Matrix (Fin D) (Fin D) ℝ := Matrix.of fun i j ↦ ∫ ω, z t ω i * z t ω j ∂μ
    (Matrix.of fun i j ↦ ∫ ω, (z (t + 1) ω i * z (t + 1) ω j - z t ω i * z t ω j) ∂μ) =
      nonMseCovDynamicsOp η B D H J covt - covt := by
  intro z covt
  have hBD := isUniformMinibatchSeq_le_dim hP
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hstep := outer_step_diff_linear_update hP 1 (J * Jᵀ) H (by simp) (by simp) hH.eq
    (η / (B : ℝ)) z z₀ (fun _ ↦ rfl) (fun k ω ↦ by
      simp only [z, nonMseLinResidualSeq_succ, Matrix.one_mulVec, Matrix.mul_assoc,
        Matrix.mulVec_mulVec]) t
  have c1 : (η / (B : ℝ)) * batchFraction B D = η / (D : ℝ) := by
    rw [batchFraction_def]; field_simp [hBne, hDne]
  have c2 : (η / (B : ℝ)) ^ 2 * batchFraction B D * pairBatchFraction B D =
      pairBatchFraction B D * (batchFraction B D)⁻¹ * η ^ 2 / (D : ℝ) ^ 2 := by
    rw [batchFraction_def]; field_simp [hBne, hDne]
  have c3 : (η / (B : ℝ)) ^ 2 * batchFraction B D * (1 - pairBatchFraction B D) =
      ((batchFraction B D)⁻¹ - pairBatchFraction B D * (batchFraction B D)⁻¹) *
        η ^ 2 / (D : ℝ) ^ 2 := by rw [batchFraction_def]; field_simp [hBne, hDne]
  rw [hstep, c1, c2, c3]; ext i j
  simp only [nonMseCovDynamicsOp_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]; ring

/-- With-replacement specialization of `nonMseLinResidualSeq_outer_step` when $\mathbf{H}$ is
diagonal (`sgd_eos.tex:1928-1929`). -/
theorem nonMseLinResidualSeq_outer_step_WR {D P B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}
    (hP : IsUniformMinibatchSeq B μ Pseq) (hB : 1 ≤ B) (η : ℝ) (J : Matrix (Fin D) (Fin P) ℝ)
    {H : Matrix (Fin D) (Fin D) ℝ} (hH : H.IsDiag) (z₀ : Fin D → ℝ) (t : ℕ)
    (hβ : pairBatchFraction B D = batchFraction B D) :
    let z := nonMseLinResidualSeq η B J H Pseq z₀
    let covt : Matrix (Fin D) (Fin D) ℝ := Matrix.of fun i j ↦ ∫ ω, z t ω i * z t ω j ∂μ
    (Matrix.of fun i j ↦ ∫ ω, (z (t + 1) ω i * z (t + 1) ω j - z t ω i * z t ω j) ∂μ) =
      nonMseCovDynamicsOpWR η B D H J covt - covt := by
  intro z covt
  have hD : 1 ≤ D := le_trans hB (isUniformMinibatchSeq_le_dim hP)
  have hHerm : H.IsHermitian := by rw [← hH.diagonal_diag]; exact Matrix.isHermitian_diagonal _
  rw [nonMseLinResidualSeq_outer_step hP hB η J hHerm z₀ t,
    nonMseCovDynamicsOp_eq_WR_of_isDiag η B D hB hD hH J _ hβ]

/-- Modified NTK $\tilde{\boldsymbol{\Theta}} =
\frac{1}{D}\mathbf{H}^{1/2}\mathbf{J}\mathbf{J}^\top\mathbf{H}^{1/2}$ (`sgd_eos.tex:1942`). -/
noncomputable def modifiedNTK (D : ℕ) {P : ℕ} (H : Matrix (Fin D) (Fin D) ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  (1 / (D : ℝ)) • (CFC.sqrt H * (J * Jᵀ) * CFC.sqrt H)

theorem modifiedNTK_def (D : ℕ) {P : ℕ} (H : Matrix (Fin D) (Fin D) ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) :
    modifiedNTK D H J = (1 / (D : ℝ)) • (CFC.sqrt H * (J * Jᵀ) * CFC.sqrt H) := by rfl

/-- Modified covariance $\tilde{\boldsymbol{\Sigma}} = \mathbf{H}^{1/2}\boldsymbol{\Sigma}
\mathbf{H}^{1/2}$ (`sgd_eos.tex:1935`). -/
noncomputable def modifiedCov {D : ℕ} (H covMat : Matrix (Fin D) (Fin D) ℝ) :
    Matrix (Fin D) (Fin D) ℝ := CFC.sqrt H * covMat * CFC.sqrt H

theorem modifiedCov_def {D : ℕ} (H covMat : Matrix (Fin D) (Fin D) ℝ) :
    modifiedCov H covMat = CFC.sqrt H * covMat * CFC.sqrt H := by rfl

/-- Conjugated second-moment dynamics for `modifiedCov` (`sgd_eos.tex:1938-1939`) when
`H.PosDef`. -/
theorem modifiedCov_step_eq (η : ℝ) (B D : ℕ) {P : ℕ} {H : Matrix (Fin D) (Fin D) ℝ}
    (hH : H.PosDef) (J : Matrix (Fin D) (Fin P) ℝ) (covMat : Matrix (Fin D) (Fin D) ℝ) :
    let S := CFC.sqrt H; let Θt := modifiedNTK D H J; let covt := modifiedCov H covMat
    let β := batchFraction B D
    modifiedCov H (nonMseCovDynamicsOpWR η B D H J covMat) - covt =
      -η • (Θt * covt + covt * Θt) +
        η ^ 2 • (Θt * covt * Θt +
          (β⁻¹ - 1) • (Θt * S * diagPart (S⁻¹ * covt * S⁻¹) * S * Θt)) := by
  intro S Θt covt β
  rcases Nat.eq_zero_or_pos D with rfl | hDpos
  · exact Subsingleton.elim _ _
  have hD : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
  obtain ⟨hS_unit, hH_eq⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_isUnit_sqrt_and_eq_sqrt_mul_sqrt.mp
      (Matrix.isStrictlyPositive_iff_posDef.mpr hH)
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_unit
  have hcov_eq : covMat = S⁻¹ * covt * S⁻¹ := by
    rw [show covMat = (S⁻¹ * S) * covMat * (S * S⁻¹) by
        rw [Matrix.nonsing_inv_mul S hS_det, Matrix.mul_nonsing_inv S hS_det,
          Matrix.one_mul, Matrix.mul_one]]
    simp [covt, modifiedCov_def, S, Matrix.mul_assoc]
  have hD_smul : (D : ℝ) • Θt = S * (J * Jᵀ) * S := by
    simp [Θt, modifiedNTK_def, S, smul_smul, mul_inv_cancel₀ hD]
  have hSS : S * S = H := hH_eq.symm
  have hcovt : covt = S * covMat * S := rfl
  have h1 : S * (J * Jᵀ * H * covMat) * S = (D : ℝ) • (Θt * covt) := by
    rw [← smul_mul_assoc, hD_smul, hcovt, ← hSS]; simp only [Matrix.mul_assoc]
  have h2 : S * (covMat * H * (J * Jᵀ)) * S = (D : ℝ) • (covt * Θt) := by
    rw [← Matrix.mul_smul, hD_smul, hcovt, ← hSS]; simp only [Matrix.mul_assoc]
  have h3 : S * (J * Jᵀ * H * covMat * H * (J * Jᵀ)) * S = (D : ℝ) ^ 2 • (Θt * covt * Θt) := by
    rw [sq, ← smul_smul, ← Matrix.mul_smul, hD_smul, ← smul_mul_assoc, ← smul_mul_assoc, hD_smul,
      hcovt, ← hSS]; simp only [Matrix.mul_assoc]
  have h4 : S * (J * Jᵀ * H * diagPart covMat * H * (J * Jᵀ)) * S =
      (D : ℝ) ^ 2 • (Θt * S * diagPart (S⁻¹ * covt * S⁻¹) * S * Θt) := by
    rw [sq, ← smul_smul, ← Matrix.mul_smul, hD_smul, ← smul_mul_assoc, ← smul_mul_assoc,
      ← smul_mul_assoc, ← smul_mul_assoc, hD_smul, ← hcov_eq, ← hSS]; simp only [Matrix.mul_assoc]
  rw [modifiedCov_def, nonMseCovDynamicsOpWR_def]; dsimp only
  change S * (covMat - (η / (D : ℝ)) • (J * Jᵀ * H * covMat + covMat * H * (J * Jᵀ)) +
    (η ^ 2 / (D : ℝ) ^ 2) • (J * Jᵀ * H * covMat * H * (J * Jᵀ)) +
    ((β⁻¹ - 1) * η ^ 2 / (D : ℝ) ^ 2) • (J * Jᵀ * H * diagPart covMat * H * (J * Jᵀ))) * S -
    covt = _
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, smul_mul_assoc]
  rw [show S * covMat * S = covt from rfl, h1, h2, h3, h4]
  simp only [smul_add, smul_smul, show (η / (D : ℝ)) * (D : ℝ) = η by field_simp [hD],
    show (η ^ 2 / (D : ℝ) ^ 2) * (D : ℝ) ^ 2 = η ^ 2 by field_simp [hD],
    show ((β⁻¹ - 1) * η ^ 2 / (D : ℝ) ^ 2) * (D : ℝ) ^ 2 = η ^ 2 * (β⁻¹ - 1) by field_simp [hD]]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- $4$-index eigenbasis covariance evolution tensor $\tilde{\mathbf{T}}_{\mu\nu,\beta\gamma}$
(`sgd_eos.tex:1963-1965`). -/
noncomputable def nonMseEigenCovTensor (β η : ℝ) {D : ℕ} (lam : Fin D → ℝ)
    (H V : Matrix (Fin D) (Fin D) ℝ) (μ ν bt gm : Fin D) : ℝ :=
  (if μ = bt ∧ ν = gm then 1 - η * (lam μ + lam ν) + η ^ 2 * lam μ * lam ν else 0) +
    (β⁻¹ - 1) * η ^ 2 * lam μ * lam ν *
      ∑ α : Fin D, ∑ dl : Fin D, ∑ ep : Fin D, ∑ ph : Fin D, ∑ ps : Fin D,
        V ph μ * CFC.sqrt H α ph * (CFC.sqrt H)⁻¹ dl α * V dl bt *
          V ep gm * (CFC.sqrt H)⁻¹ α ep * CFC.sqrt H α ps * V ps ν

theorem nonMseEigenCovTensor_apply (β η : ℝ) {D : ℕ} (lam : Fin D → ℝ)
    (H V : Matrix (Fin D) (Fin D) ℝ) (μ ν bt gm : Fin D) :
    nonMseEigenCovTensor β η lam H V μ ν bt gm =
      (if μ = bt ∧ ν = gm then 1 - η * (lam μ + lam ν) + η ^ 2 * lam μ * lam ν else 0) +
        (β⁻¹ - 1) * η ^ 2 * lam μ * lam ν *
          ∑ α : Fin D, ∑ dl : Fin D, ∑ ep : Fin D, ∑ ph : Fin D, ∑ ps : Fin D,
            V ph μ * CFC.sqrt H α ph * (CFC.sqrt H)⁻¹ dl α * V dl bt *
              V ep gm * (CFC.sqrt H)⁻¹ α ep * CFC.sqrt H α ps * V ps ν := by rfl

private lemma cfc_sqrt_symm_and_inv_symm {D : ℕ} (H : Matrix (Fin D) (Fin D) ℝ) :
    (∀ a b, CFC.sqrt H a b = CFC.sqrt H b a) ∧
    (∀ a b, (CFC.sqrt H)⁻¹ a b = (CFC.sqrt H)⁻¹ b a) := by
  have h1 : (CFC.sqrt H)ᴴ = CFC.sqrt H :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian.eq
  have h2 : ((CFC.sqrt H)⁻¹)ᴴ = (CFC.sqrt H)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, h1]
  exact ⟨fun a b ↦ by simpa using congrFun (congrFun h1 b) a,
    fun a b ↦ by simpa using congrFun (congrFun h2 b) a⟩

private lemma nonMse_cfc_entries {D : ℕ} (H V : Matrix (Fin D) (Fin D) ℝ) (i α : Fin D) :
    (Vᵀ * CFC.sqrt H) i α = ∑ ph, V ph i * CFC.sqrt H α ph ∧
    (CFC.sqrt H * V) α i = ∑ ph, V ph i * CFC.sqrt H α ph ∧
    ((CFC.sqrt H)⁻¹ * V) α i = ∑ dl, (CFC.sqrt H)⁻¹ dl α * V dl i ∧
    (Vᵀ * (CFC.sqrt H)⁻¹) i α = ∑ dl, (CFC.sqrt H)⁻¹ dl α * V dl i := by
  obtain ⟨hSq, hSqI⟩ := cfc_sqrt_symm_and_inv_symm H
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Matrix.mul_apply, Matrix.transpose_apply] <;>
    refine Finset.sum_congr rfl fun k _ ↦ ?_
  <;> [rw [hSq]; rw [hSq, mul_comm]; rw [hSqI]; rw [hSqI, mul_comm]]

private lemma quad_sum_factor {D : ℕ} (a b c d : Fin D → ℝ) :
    (∑ dl, ∑ ep, ∑ ph, ∑ ps, a ph * b dl * c ep * d ps) =
      (∑ ph, a ph) * (∑ dl, b dl) * (∑ ep, c ep) * (∑ ps, d ps) := by
  calc (∑ dl, ∑ ep, ∑ ph, ∑ ps, a ph * b dl * c ep * d ps)
      = ∑ dl, ∑ ep, ∑ ph, ∑ ps, b dl * (c ep * (a ph * d ps)) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (∑ dl, b dl) * (∑ ep, c ep) * (∑ ph, a ph) * (∑ ps, d ps) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
    _ = (∑ ph, a ph) * (∑ dl, b dl) * (∑ ep, c ep) * (∑ ps, d ps) := by ring

private lemma nonMse_tensor_factor {D : ℕ} (H V : Matrix (Fin D) (Fin D) ℝ) (μ ν bt gm : Fin D) :
    (∑ α : Fin D, ∑ dl : Fin D, ∑ ep : Fin D, ∑ ph : Fin D, ∑ ps : Fin D,
      V ph μ * CFC.sqrt H α ph * (CFC.sqrt H)⁻¹ dl α * V dl bt * V ep gm *
        (CFC.sqrt H)⁻¹ α ep * CFC.sqrt H α ps * V ps ν) =
      ∑ α : Fin D, (Vᵀ * CFC.sqrt H) μ α * ((CFC.sqrt H)⁻¹ * V) α bt *
        (Vᵀ * (CFC.sqrt H)⁻¹) gm α * (CFC.sqrt H * V) α ν := by
  obtain ⟨_, hSqI⟩ := cfc_sqrt_symm_and_inv_symm H
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [(nonMse_cfc_entries H V μ α).1, (nonMse_cfc_entries H V bt α).2.2.1,
    (nonMse_cfc_entries H V gm α).2.2.2, (nonMse_cfc_entries H V ν α).2.1, ← quad_sum_factor]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun ep _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [hSqI α ep]; ring

private lemma nonMse_noise_tensor_sum_eq {D : ℕ} (H V S : Matrix (Fin D) (Fin D) ℝ)
    (μ ν : Fin D) :
    let Sq := CFC.sqrt H
    ∑ bt : Fin D, ∑ gm : Fin D,
      (∑ α : Fin D, ∑ dl : Fin D, ∑ ep : Fin D, ∑ ph : Fin D, ∑ ps : Fin D,
        V ph μ * Sq α ph * Sq⁻¹ dl α * V dl bt * V ep gm * Sq⁻¹ α ep * Sq α ps * V ps ν) *
        S bt gm = (Vᵀ * Sq * diagPart (Sq⁻¹ * V * S * Vᵀ * Sq⁻¹) * Sq * V) μ ν := by
  intro Sq
  rw [Finset.sum_congr rfl fun bt _ ↦ Finset.sum_congr rfl fun gm _ ↦
    (congrArg (· * S bt gm) (nonMse_tensor_factor H V μ ν bt gm)).trans (Finset.sum_mul _ _ _)]
  calc ∑ bt, ∑ gm, ∑ α, (Vᵀ * Sq) μ α * (Sq⁻¹ * V) α bt * (Vᵀ * Sq⁻¹) gm α * (Sq * V) α ν *
          S bt gm
        = ∑ α, (Vᵀ * Sq) μ α * (∑ bt, ∑ gm, (Sq⁻¹ * V) α bt * S bt gm * (Vᵀ * Sq⁻¹) gm α) *
            (Sq * V) α ν := by
          rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (Vᵀ * Sq * diagPart (Sq⁻¹ * V * S * Vᵀ * Sq⁻¹) * Sq * V) μ ν := by
          rw [show (Vᵀ * Sq * diagPart (Sq⁻¹ * V * S * Vᵀ * Sq⁻¹) * Sq * V) μ ν =
              ∑ α, (Vᵀ * Sq) μ α * (Sq⁻¹ * V * S * Vᵀ * Sq⁻¹) α α * (Sq * V) α ν by
            rw [Matrix.mul_assoc (Vᵀ * Sq * _), Matrix.mul_assoc (Vᵀ * Sq), diagPart_def,
              Matrix.mul_apply]
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            rw [Matrix.diagonal_mul, Matrix.diag_apply, ← mul_assoc]]
          refine Finset.sum_congr rfl fun α _ ↦ congrArg (· * (Sq * V) α ν)
            (congrArg ((Vᵀ * Sq) μ α * ·) ?_)
          rw [Matrix.mul_assoc (Sq⁻¹ * V * S), Matrix.mul_apply,
            Finset.sum_congr rfl fun gm _ ↦ congrArg (· * (Vᵀ * Sq⁻¹) gm α) Matrix.mul_apply]
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]

/-- Exact action of `nonMseEigenCovTensor` on $\tilde{\mathbf{S}}$ matching
`sgd_eos.tex:1950-1952`. -/
theorem nonMseEigenCovTensor_action (β η : ℝ) {D : ℕ} (lam : Fin D → ℝ)
    (H V S : Matrix (Fin D) (Fin D) ℝ) (μ ν : Fin D) :
    let Λ := Matrix.diagonal lam; let Sq := CFC.sqrt H
    ∑ bt : Fin D, ∑ gm : Fin D, nonMseEigenCovTensor β η lam H V μ ν bt gm * S bt gm =
      (S - η • (Λ * S + S * Λ) + η ^ 2 • (Λ * S * Λ +
        (β⁻¹ - 1) • (Λ * Vᵀ * Sq * diagPart (Sq⁻¹ * V * S * Vᵀ * Sq⁻¹) * Sq * V * Λ))) μ ν := by
  intro Λ Sq
  let Ksum : Fin D → Fin D → ℝ := fun bt gm ↦
    ∑ α : Fin D, ∑ dl : Fin D, ∑ ep : Fin D, ∑ ph : Fin D, ∑ ps : Fin D,
      V ph μ * Sq α ph * Sq⁻¹ dl α * V dl bt * V ep gm * Sq⁻¹ α ep * Sq α ps * V ps ν
  have h1 : (∑ bt, ∑ gm, (if μ = bt ∧ ν = gm then
        1 - η * (lam μ + lam ν) + η ^ 2 * lam μ * lam ν else 0) * S bt gm) =
      (S - η • (Λ * S + S * Λ) + η ^ 2 • (Λ * S * Λ)) μ ν := by
    rw [Finset.sum_eq_single μ (fun bt _ hne ↦ by simp [hne.symm]) (by simp),
      Finset.sum_eq_single ν (fun gm _ hne ↦ by simp [hne.symm]) (by simp)]
    simp only [and_self, ↓reduceIte, Λ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_diagonal, Matrix.diagonal_mul]; ring
  have hmul : (∑ bt, ∑ gm, ((β⁻¹ - 1) * η ^ 2 * lam μ * lam ν * Ksum bt gm) * S bt gm) =
      ((β⁻¹ - 1) * η ^ 2 * lam μ * lam ν) * ∑ bt, ∑ gm, Ksum bt gm * S bt gm := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun bt _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun gm _ ↦ mul_assoc _ _ _
  have h2 : (∑ bt, ∑ gm, ((β⁻¹ - 1) * η ^ 2 * lam μ * lam ν * Ksum bt gm) * S bt gm) =
      (η ^ 2 • ((β⁻¹ - 1) •
        (Λ * Vᵀ * Sq * diagPart (Sq⁻¹ * V * S * Vᵀ * Sq⁻¹) * Sq * V * Λ))) μ ν := by
    rw [hmul, show ∑ bt, ∑ gm, Ksum bt gm * S bt gm = _ from nonMse_noise_tensor_sum_eq H V S μ ν,
      Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, Matrix.mul_diagonal,
      show Λ * Vᵀ * Sq * diagPart (Sq⁻¹ * V * S * Vᵀ * Sq⁻¹) * Sq * V =
        Λ * (Vᵀ * Sq * diagPart (Sq⁻¹ * V * S * Vᵀ * Sq⁻¹) * Sq * V) by
        simp only [Matrix.mul_assoc], Matrix.diagonal_mul]; dsimp only [Sq]; ring
  rw [show (∑ bt, ∑ gm, nonMseEigenCovTensor β η lam H V μ ν bt gm * S bt gm) =
      (∑ bt, ∑ gm, (if μ = bt ∧ ν = gm then 1 - η * (lam μ + lam ν) + η ^ 2 * lam μ * lam ν
        else 0) * S bt gm) +
      (∑ bt, ∑ gm, ((β⁻¹ - 1) * η ^ 2 * lam μ * lam ν * Ksum bt gm) * S bt gm) from by
    simp only [Ksum, Sq, nonMseEigenCovTensor_apply, add_mul, Finset.sum_add_distrib], h1, h2]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Non-MSE eigenmode coupling matrix $\tilde{\mathbf{C}}$ (`sgd_eos.tex:1974`). -/
noncomputable def nonMseModeCouplingMatrix {D : ℕ} (H V : Matrix (Fin D) (Fin D) ℝ) :
    Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun μ bt ↦ ∑ α : Fin D,
    (∑ ph : Fin D, V ph μ * CFC.sqrt H α ph) ^ 2 *
      (∑ dl : Fin D, (CFC.sqrt H)⁻¹ dl α * V dl bt) ^ 2

theorem nonMseModeCouplingMatrix_apply {D : ℕ} (H V : Matrix (Fin D) (Fin D) ℝ) (μ bt : Fin D) :
    nonMseModeCouplingMatrix H V μ bt = ∑ α : Fin D,
      (∑ ph : Fin D, V ph μ * CFC.sqrt H α ph) ^ 2 *
        (∑ dl : Fin D, (CFC.sqrt H)⁻¹ dl α * V dl bt) ^ 2 := by rfl

/-- Literal `sgd_eos.tex:1978` formula with $\sum_{\delta,\phi}$ outside the squares and
$(\beta, \mu)$ indices swapped relative to `L1974`. -/
noncomputable def nonMseModeCouplingMatrixLiteral {D : ℕ} (H V : Matrix (Fin D) (Fin D) ℝ) :
    Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun bt μ ↦ ∑ α : Fin D, ∑ dl : Fin D, ∑ ph : Fin D,
    (V ph μ * CFC.sqrt H α ph) ^ 2 * ((CFC.sqrt H)⁻¹ dl α * V dl bt) ^ 2

@[simp]
theorem nonMseModeCouplingMatrixLiteral_apply {D : ℕ} (H V : Matrix (Fin D) (Fin D) ℝ)
    (bt μ : Fin D) : nonMseModeCouplingMatrixLiteral H V bt μ =
      ∑ α : Fin D, ∑ dl : Fin D, ∑ ph : Fin D,
        (V ph μ * CFC.sqrt H α ph) ^ 2 * ((CFC.sqrt H)⁻¹ dl α * V dl bt) ^ 2 := by rfl

/-- Diagonal restriction of `nonMseEigenCovTensor` matches `sgd_eos.tex:1974`. -/
theorem nonMseEigenCovTensor_diag_eq (β η : ℝ) {D : ℕ} (lam : Fin D → ℝ)
    (H V : Matrix (Fin D) (Fin D) ℝ) (μ bt : Fin D) :
    nonMseEigenCovTensor β η lam H V μ μ bt bt =
      (((1 - η • Matrix.diagonal lam) ^ 2 +
        ((β⁻¹ - 1) * η ^ 2) • (Matrix.diagonal lam ^ 2 * nonMseModeCouplingMatrix H V) :
          Matrix (Fin D) (Fin D) ℝ)) μ bt := by
  rw [nonMseEigenCovTensor_apply, nonMse_tensor_factor H V μ μ bt bt]
  have hsum : (∑ α : Fin D, (Vᵀ * CFC.sqrt H) μ α * ((CFC.sqrt H)⁻¹ * V) α bt *
      (Vᵀ * (CFC.sqrt H)⁻¹) bt α * (CFC.sqrt H * V) α μ) =
      nonMseModeCouplingMatrix H V μ bt := by
    rw [nonMseModeCouplingMatrix_apply]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [(nonMse_cfc_entries H V μ α).1, (nonMse_cfc_entries H V μ α).2.1,
      (nonMse_cfc_entries H V bt α).2.2.1, (nonMse_cfc_entries H V bt α).2.2.2]; ring
  have h1_diag : (1 - η • Matrix.diagonal lam) ^ 2 =
      Matrix.diagonal fun i ↦ (1 - η * lam i) ^ 2 := by
    rw [show 1 - η • Matrix.diagonal lam = Matrix.diagonal fun i ↦ 1 - η * lam i from by
      ext i j; by_cases hij : i = j <;> simp [hij], Matrix.diagonal_pow]; rfl
  rw [hsum, h1_diag, Matrix.diagonal_pow]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply,
    Matrix.diagonal_mul, Pi.pow_apply]
  by_cases h : μ = bt <;> simp [h] <;> ring

private lemma cfc_sqrt_diagonal {D : ℕ} (h : Fin D → ℝ) (hh : ∀ i, 0 ≤ h i) :
    CFC.sqrt (Matrix.diagonal h) = Matrix.diagonal fun i ↦ Real.sqrt (h i) := by
  let S : Matrix (Fin D) (Fin D) ℝ := Matrix.diagonal fun i ↦ Real.sqrt (h i)
  have hSS : S * S = Matrix.diagonal h := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; simp [Real.mul_self_sqrt (hh i)]
    · simp [hij]
  rw [← hSS]; exact CFC.sqrt_mul_self S (Matrix.nonneg_iff_posSemidef.mpr
    (Matrix.PosSemidef.diagonal fun i ↦ Real.sqrt_nonneg (h i)))

private lemma inv_diagonal_sqrt {D : ℕ} (h : Fin D → ℝ) (hh : ∀ i, 0 < h i) :
    (Matrix.diagonal fun i ↦ Real.sqrt (h i))⁻¹ = Matrix.diagonal fun i ↦ (Real.sqrt (h i))⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]; ext i j
  by_cases hij : i = j; · subst hij; simp [(Real.sqrt_pos.mpr (hh i)).ne']
  · simp [hij]

/-- When $\mathbf{H}$ is positive diagonal (`sgd_eos.tex:1980-1981`), `nonMseModeCouplingMatrix`
coincides with `modeCouplingMatrix V`. -/
theorem nonMseModeCouplingMatrix_eq_of_diagonal {D : ℕ} {h : Fin D → ℝ} (hh : ∀ i, 0 < h i)
    (V : Matrix (Fin D) (Fin D) ℝ) :
    nonMseModeCouplingMatrix (Matrix.diagonal h) V = modeCouplingMatrix V := by
  ext bt μ
  rw [nonMseModeCouplingMatrix_apply, modeCouplingMatrix_apply,
    cfc_sqrt_diagonal h (fun i ↦ (hh i).le), inv_diagonal_sqrt h hh]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [Matrix.diagonal_apply, mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  field_simp [(Real.sqrt_pos.mpr (hh α)).ne']

/-- Literal `sgd_eos.tex:1978` also coincides with `modeCouplingMatrix V` when $\mathbf{H}$ is
positive diagonal. -/
theorem nonMseModeCouplingMatrixLiteral_eq_of_diagonal {D : ℕ} {h : Fin D → ℝ}
    (hh : ∀ i, 0 < h i) (V : Matrix (Fin D) (Fin D) ℝ) :
    nonMseModeCouplingMatrixLiteral (Matrix.diagonal h) V = modeCouplingMatrix V := by
  ext bt μ
  rw [nonMseModeCouplingMatrixLiteral_apply, modeCouplingMatrix_apply,
    cfc_sqrt_diagonal h (fun i ↦ (hh i).le), inv_diagonal_sqrt h hh]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_eq_single α (fun dl _ hne ↦ by simp [hne]) (by simp),
    Finset.sum_eq_single α (fun ph _ hne ↦ by simp [hne.symm]) (by simp)]
  simp only [Matrix.diagonal_apply_eq]; field_simp [(Real.sqrt_pos.mpr (hh α)).ne']

/-- Trace of the modified NTK equals the normalized trace of the Gauss–Newton matrix
$\frac{1}{D}\mathrm{tr}(\mathbf{J}^\top\mathbf{H}\mathbf{J})$ when $\mathbf{H} \succeq 0$
(`sgd_eos.tex:1996`). -/
theorem trace_modifiedNTK_eq_gaussNewton (D : ℕ) {P : ℕ} {H : Matrix (Fin D) (Fin D) ℝ}
    (hH : H.PosSemidef) (J : Matrix (Fin D) (Fin P) ℝ) :
    Matrix.trace (modifiedNTK D H J) = (1 / (D : ℝ)) * Matrix.trace (Jᵀ * H * J) := by
  have hSS := CFC.sqrt_mul_sqrt_self H (Matrix.nonneg_iff_posSemidef.mpr hH)
  rw [modifiedNTK_def, Matrix.trace_smul, smul_eq_mul]; congr 1
  calc Matrix.trace (CFC.sqrt H * (J * Jᵀ) * CFC.sqrt H)
      = Matrix.trace (CFC.sqrt H * (CFC.sqrt H * (J * Jᵀ))) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (H * (J * Jᵀ)) := by rw [← Matrix.mul_assoc, hSS]
    _ = Matrix.trace (Jᵀ * H * J) := by
        rw [← Matrix.mul_assoc]; exact (Matrix.trace_mul_comm _ Jᵀ).trans (by rw [Matrix.mul_assoc])

end Papers.arxiv_2404_19261
