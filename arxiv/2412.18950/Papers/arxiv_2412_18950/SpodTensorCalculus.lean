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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2412_18950.FomControl
public import Papers.arxiv_2412_18950.SpodGalerkin

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# sPOD-Galerkin Cost Functional and 3-Tensor Derivative Contraction Calculus

Formalization of the sPOD-Galerkin quadratic tracking cost functional
(`\label{eq_def:sPOD_costFunc_discrete}`, line 413), the 3-tensor contraction conventions of the
Notation section (lines 261–262 and 425), and all eleven concrete derivative 3-tensors of Section
3.2 (lines 489–492) in Breiten, Burela, and Schulze (`arXiv:2412.18950v1`):

1. **sPOD-G tracking cost (`spodCost`)**: `\label{eq_def:sPOD_costFunc_discrete}`, nonnegativity,
   zero-horizon vanishing, and exact bridge to `fomCost` evaluated on the lifted state `spodLift`.
2. **3-tensor contraction operators (`spodTensorContractMid`, `spodTensorContractParam`)**: middle-
   axis contraction `C' v ∈ ℝ^{r₁ × r₃}` (line 262) and parameter-axis contraction
   `C' δp ∈ ℝ^{r₁ × r₂}` (line 425), linearity, transpose compatibility, and universal contraction
   duality `(C' v) *ᵥ w = (C' w) *ᵥ v`.
3. **Eleven sPOD derivative 3-tensors & chain-rule calculus**: `spodSecondDerivBasisMatrix`,
   `spodAmpDerivTensor` (`D_s'`), `spodAmpTransposeDerivTensor` (`(D_sᵀ)'`),
   `spodBasisDerivTensor` (`V_s'`), `spodBasisTransposeDerivTensor` (`(V_sᵀ)'`),
   `spodDerivBasisTransposeDerivTensor` (`(W_sᵀ)'`), `spodM1DerivTensor` (`M'_{1,s}`),
   `spodM2DerivTensor` (`M'_{2,s}`), `spodNDerivTensor` (`N'_s`),
   `spodNTransposeDerivTensor` (`(N_sᵀ)'`), `spodA1DerivTensor` (`A'_{1,s}`), and
   `spodA2DerivTensor` (`A'_{2,s}`), together with reduced-dimension scaling factorizations
   (lines 489–492) and exact `HasDerivAt` time-derivative theorems along `(a_s t, z_s t)`.

## Main declarations

- Cost functional: `spodCost`, `spodCost_eq_fomCost_spodLift`, `spodCost_nonneg`,
  `spodCost_zero_horizon`.
- 3-tensor contractions: `spodTensorContractMid`, `spodTensorContractParam`, `spodTensorTranspose`,
  `spodTensorContractMid_mulVec`, `spodTensorContractParam_transpose`.
- Derivative 3-tensors & chain rules: `spodSecondDerivBasisMatrix`, `spodAmpDerivTensor`,
  `spodAmpTransposeDerivTensor`, `spodBasisDerivTensor`, `spodBasisTransposeDerivTensor`,
  `spodDerivBasisTransposeDerivTensor`, `spodBilinDerivTensor`, `spodM1DerivTensor`,
  `spodM2DerivTensor`, `spodNDerivTensor`, `spodNTransposeDerivTensor`, `spodA1DerivTensor`,
  `spodA2DerivTensor`, `spodM1DerivTensor_eq_of_spodN`, `hasDerivAt_spodBilin_mulVec`,
  `hasDerivAt_spodM1_mulVec`, `hasDerivAt_spodM2_mulVec`, `hasDerivAt_spodN_mulVec`,
  `hasDerivAt_spodN_transpose_mulVec`, `hasDerivAt_spodA1_mulVec`, `hasDerivAt_spodA2_mulVec`,
  `hasDerivAt_spodBasisMatrix_transpose_mulVec`, `hasDerivAt_spodDerivBasisMatrix_transpose_mulVec`.

## Source correspondence

Anchored to `template.tex` (`arXiv:2412.18950v1`):
- Lines 261–262, 425: `spodTensorContractMid`, `spodTensorContractParam`,
  `spodTensorContractMid_mulVec`.
- `\label{eq_def:sPOD_costFunc_discrete}` (lines 412–414): `spodCost`,
  `spodCost_eq_fomCost_spodLift`, `spodCost_nonneg`.
- Section 3.2 (lines 489–492): `spodAmpDerivTensor`, `spodAmpTransposeDerivTensor`,
  `spodBasisDerivTensor`, `spodBasisTransposeDerivTensor`, `spodDerivBasisTransposeDerivTensor`,
  `spodM1DerivTensor`, `spodM2DerivTensor`, `spodNDerivTensor`, `spodNTransposeDerivTensor`,
  `spodA1DerivTensor`, `spodA2DerivTensor`, `spodM1DerivTensor_eq_of_spodN`.
-/

@[expose] public section

namespace Papers.arxiv_2412_18950

open MeasureTheory Set
open scoped Matrix BigOperators

/-! ### 1. sPOD-Galerkin Tracking Cost Functional -/

section SpodCost

/-- Discrete-in-space sPOD-Galerkin quadratic tracking cost functional
`(1 / 2) * ∫ t in 0..t_f, (‖C (V_s(z_s t) a_s t - q_d t)‖^2 + μ ‖u t‖^2)`. -/
noncomputable def spodCost {m n_c p κ : Type*} {ρ : κ → Type*}
    [Fintype m] [Fintype n_c] [Fintype p] [Fintype κ] [∀ k, Fintype (ρ k)]
    (C : Matrix p m ℝ) (T_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ)
    (q_d : ℝ → m → ℝ) (μ t_f : ℝ) (a_s : ℝ → Sigma ρ → ℝ) (z_s : ℝ → κ → ℝ)
    (u : ℝ → n_c → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..t_f,
    (dotProduct (C *ᵥ (spodLift (spodBasisMatrix T_bar U (z_s t)) (a_s t) - q_d t))
        (C *ᵥ (spodLift (spodBasisMatrix T_bar U (z_s t)) (a_s t) - q_d t)) +
      μ * dotProduct (u t) (u t))

theorem spodCost_def {m n_c p κ : Type*} {ρ : κ → Type*}
    [Fintype m] [Fintype n_c] [Fintype p] [Fintype κ] [∀ k, Fintype (ρ k)]
    (C : Matrix p m ℝ) (T_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ)
    (q_d : ℝ → m → ℝ) (μ t_f : ℝ) (a_s : ℝ → Sigma ρ → ℝ) (z_s : ℝ → κ → ℝ)
    (u : ℝ → n_c → ℝ) :
    spodCost C T_bar U q_d μ t_f a_s z_s u =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..t_f,
        (dotProduct (C *ᵥ (spodLift (spodBasisMatrix T_bar U (z_s t)) (a_s t) - q_d t))
            (C *ᵥ (spodLift (spodBasisMatrix T_bar U (z_s t)) (a_s t) - q_d t)) +
          μ * dotProduct (u t) (u t)) := rfl

@[grind =]
theorem spodCost_apply {m n_c p κ : Type*} {ρ : κ → Type*}
    [Fintype m] [Fintype n_c] [Fintype p] [Fintype κ] [∀ k, Fintype (ρ k)]
    (C : Matrix p m ℝ) (T_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ)
    (q_d : ℝ → m → ℝ) (μ t_f : ℝ) (a_s : ℝ → Sigma ρ → ℝ) (z_s : ℝ → κ → ℝ)
    (u : ℝ → n_c → ℝ) :
    spodCost C T_bar U q_d μ t_f a_s z_s u =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..t_f,
        (dotProduct (C *ᵥ (spodLift (spodBasisMatrix T_bar U (z_s t)) (a_s t) - q_d t))
            (C *ᵥ (spodLift (spodBasisMatrix T_bar U (z_s t)) (a_s t) - q_d t)) +
          μ * dotProduct (u t) (u t)) := rfl

/-- Exact bridge: `spodCost` equals `fomCost` evaluated on the lifted state `spodLift`. -/
theorem spodCost_eq_fomCost_spodLift {m n_c p κ : Type*} {ρ : κ → Type*}
    [Fintype m] [Fintype n_c] [Fintype p] [Fintype κ] [∀ k, Fintype (ρ k)]
    (C : Matrix p m ℝ) (T_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ)
    (q_d : ℝ → m → ℝ) (μ t_f : ℝ) (a_s : ℝ → Sigma ρ → ℝ) (z_s : ℝ → κ → ℝ)
    (u : ℝ → n_c → ℝ) :
    spodCost C T_bar U q_d μ t_f a_s z_s u =
      fomCost C q_d μ t_f (fun t ↦ spodLift (spodBasisMatrix T_bar U (z_s t)) (a_s t)) u := by
  rw [spodCost_apply, fomCost_apply]

/-- Nonnegativity of `spodCost` when `0 ≤ t_f` and `0 ≤ μ`. -/
theorem spodCost_nonneg {m n_c p κ : Type*} {ρ : κ → Type*}
    [Fintype m] [Fintype n_c] [Fintype p] [Fintype κ] [∀ k, Fintype (ρ k)]
    (C : Matrix p m ℝ) (T_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ)
    (q_d : ℝ → m → ℝ) {μ t_f : ℝ} (htf : 0 ≤ t_f) (hμ : 0 ≤ μ)
    (a_s : ℝ → Sigma ρ → ℝ) (z_s : ℝ → κ → ℝ) (u : ℝ → n_c → ℝ) :
    0 ≤ spodCost C T_bar U q_d μ t_f a_s z_s u := by
  rw [spodCost_eq_fomCost_spodLift]
  exact fomCost_nonneg C q_d htf hμ _ u

/-- On the zero-length horizon `t_f = 0`, `spodCost` vanishes identically. -/
@[simp]
theorem spodCost_zero_horizon {m n_c p κ : Type*} {ρ : κ → Type*}
    [Fintype m] [Fintype n_c] [Fintype p] [Fintype κ] [∀ k, Fintype (ρ k)]
    (C : Matrix p m ℝ) (T_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ)
    (q_d : ℝ → m → ℝ) (μ : ℝ) (a_s : ℝ → Sigma ρ → ℝ) (z_s : ℝ → κ → ℝ)
    (u : ℝ → n_c → ℝ) :
    spodCost C T_bar U q_d μ 0 a_s z_s u = 0 := by
  simp [spodCost_apply]

end SpodCost

/-! ### 2. 3-Tensor Contraction Operators -/

section TensorContraction

/-- Middle-index contraction of a 3-tensor `C' : α → β → γ → ℝ` with a vector `v : β → ℝ`,
producing the matrix `(C' v)_{i, k} = ∑ j, C' i j k * v j` in `Matrix α γ ℝ`. -/
def spodTensorContractMid {α β γ : Type*} [Fintype β]
    (C' : α → β → γ → ℝ) (v : β → ℝ) : Matrix α γ ℝ :=
  Matrix.of fun i k ↦ ∑ j : β, C' i j k * v j

theorem spodTensorContractMid_def {α β γ : Type*} [Fintype β]
    (C' : α → β → γ → ℝ) (v : β → ℝ) :
    spodTensorContractMid C' v = Matrix.of fun i k ↦ ∑ j : β, C' i j k * v j := rfl

@[simp, grind =]
theorem spodTensorContractMid_apply {α β γ : Type*} [Fintype β]
    (C' : α → β → γ → ℝ) (v : β → ℝ) (i : α) (k : γ) :
    spodTensorContractMid C' v i k = ∑ j : β, C' i j k * v j := rfl

/-- Parameter-axis (third-index) contraction of a 3-tensor `C' : α → β → γ → ℝ` with a direction
vector `w : γ → ℝ`, producing `(C' w)_{i, j} = ∑ k, C' i j k * w k` in `Matrix α β ℝ`. -/
def spodTensorContractParam {α β γ : Type*} [Fintype γ]
    (C' : α → β → γ → ℝ) (w : γ → ℝ) : Matrix α β ℝ :=
  Matrix.of fun i j ↦ ∑ k : γ, C' i j k * w k

theorem spodTensorContractParam_def {α β γ : Type*} [Fintype γ]
    (C' : α → β → γ → ℝ) (w : γ → ℝ) :
    spodTensorContractParam C' w = Matrix.of fun i j ↦ ∑ k : γ, C' i j k * w k := rfl

@[simp, grind =]
theorem spodTensorContractParam_apply {α β γ : Type*} [Fintype γ]
    (C' : α → β → γ → ℝ) (w : γ → ℝ) (i : α) (j : β) :
    spodTensorContractParam C' w i j = ∑ k : γ, C' i j k * w k := rfl

/-- Matrix-axes transpose `(Cᵀ)'_{j, i, k} = C'_{i, j, k}` of a 3-tensor `C' : α → β → γ → ℝ`. -/
def spodTensorTranspose {α β γ : Type*} (C' : α → β → γ → ℝ) : β → α → γ → ℝ :=
  fun j i k ↦ C' i j k

theorem spodTensorTranspose_def {α β γ : Type*} (C' : α → β → γ → ℝ) :
    spodTensorTranspose C' = fun j i k ↦ C' i j k := rfl

@[simp, grind =]
theorem spodTensorTranspose_apply {α β γ : Type*} (C' : α → β → γ → ℝ)
    (j : β) (i : α) (k : γ) : spodTensorTranspose C' j i k = C' i j k := rfl

@[simp]
theorem spodTensorContractMid_zero {α β γ : Type*} [Fintype β] (C' : α → β → γ → ℝ) :
    spodTensorContractMid C' 0 = 0 := by ext i k; simp

@[simp]
theorem spodTensorContractParam_zero {α β γ : Type*} [Fintype γ] (C' : α → β → γ → ℝ) :
    spodTensorContractParam C' 0 = 0 := by ext i j; simp

theorem spodTensorContractParam_add {α β γ : Type*} [Fintype γ]
    (C' : α → β → γ → ℝ) (w₁ w₂ : γ → ℝ) :
    spodTensorContractParam C' (w₁ + w₂) =
      spodTensorContractParam C' w₁ + spodTensorContractParam C' w₂ := by
  ext i j; simp [mul_add, Finset.sum_add_distrib]

theorem spodTensorContractParam_smul {α β γ : Type*} [Fintype γ]
    (C' : α → β → γ → ℝ) (c : ℝ) (w : γ → ℝ) :
    spodTensorContractParam C' (c • w) = c • spodTensorContractParam C' w := by
  ext i j; simp [Finset.mul_sum, mul_left_comm]

/-- Parameter-axis contraction commutes with matrix transposition. -/
theorem spodTensorContractParam_transpose {α β γ : Type*} [Fintype γ]
    (C' : α → β → γ → ℝ) (w : γ → ℝ) :
    spodTensorContractParam (spodTensorTranspose C') w = (spodTensorContractParam C' w)ᵀ := by
  ext j i; simp

/-- **Universal 3-tensor contraction duality**: contracting the middle index with `v` and
multiplying by `w` equals contracting the parameter index with `w` and multiplying by `v`. -/
theorem spodTensorContractMid_mulVec {α β γ : Type*} [Fintype β] [Fintype γ]
    (C' : α → β → γ → ℝ) (v : β → ℝ) (w : γ → ℝ) :
    spodTensorContractMid C' v *ᵥ w = spodTensorContractParam C' w *ᵥ v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, spodTensorContractMid_apply,
    spodTensorContractParam_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

end TensorContraction

/-! ### 3. Concrete sPOD Derivative 3-Tensors and Chain-Rule Identities -/

section SpodDerivativeTensors

variable {m κ : Type*} {ρ : κ → Type*}

/-- Second-derivative sPOD basis matrix `X_s(z_s) = [\bar{T}''^{z^1} U^1, …, \bar{T}''^{z^K} U^K]`
in `Matrix m (Sigma ρ) ℝ`. -/
def spodSecondDerivBasisMatrix [Fintype m] (ddT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) (z_s : κ → ℝ) : Matrix m (Sigma ρ) ℝ :=
  Matrix.of fun x idx ↦ (ddT_bar idx.1 (z_s idx.1) *ᵥ fun x' ↦ U idx.1 x' idx.2) x

theorem spodSecondDerivBasisMatrix_def [Fintype m] (ddT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) (z_s : κ → ℝ) :
    spodSecondDerivBasisMatrix ddT_bar U z_s =
      Matrix.of fun x idx ↦ (ddT_bar idx.1 (z_s idx.1) *ᵥ fun x' ↦ U idx.1 x' idx.2) x := rfl

@[simp, grind =]
theorem spodSecondDerivBasisMatrix_apply [Fintype m] (ddT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) (z_s : κ → ℝ) (x : m) (idx : Sigma ρ) :
    spodSecondDerivBasisMatrix ddT_bar U z_s x idx =
      (ddT_bar idx.1 (z_s idx.1) *ᵥ fun x' ↦ U idx.1 x' idx.2) x := rfl

/-- Entrywise Fréchet derivative of `z ↦ spodDerivBasisMatrix dT_bar U z x idx`. -/
theorem hasFDerivAt_spodDerivBasisMatrix_entry [Fintype m] [Finite κ]
    (dT_bar ddT_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ) {z_s : κ → ℝ}
    (hdT : ∀ (k : κ) (x y : m),
      HasDerivAt (fun z ↦ dT_bar k z x y) (ddT_bar k (z_s k) x y) (z_s k))
    (x : m) (idx : Sigma ρ) :
    HasFDerivAt (fun z ↦ spodDerivBasisMatrix dT_bar U z x idx)
      ((spodSecondDerivBasisMatrix ddT_bar U z_s x idx) •
        (ContinuousLinearMap.proj idx.1 : (κ → ℝ) →L[ℝ] ℝ)) z_s :=
  hasFDerivAt_spodBasisMatrix_entry dT_bar ddT_bar U hdT x idx

/-- Derivative 3-tensor `D_s' ∈ ℝ^{r × K × r}` of `a_s ↦ D_s(a_s)`. -/
def spodAmpDerivTensor [DecidableEq κ] [∀ k, DecidableEq (ρ k)] :
    Sigma ρ → κ → Sigma ρ → ℝ :=
  fun idx k idx' ↦ if idx = idx' ∧ idx.1 = k then 1 else 0

theorem spodAmpDerivTensor_def [DecidableEq κ] [∀ k, DecidableEq (ρ k)] :
    (spodAmpDerivTensor : Sigma ρ → κ → Sigma ρ → ℝ) =
      fun idx k idx' ↦ if idx = idx' ∧ idx.1 = k then 1 else 0 := rfl

@[simp, grind =]
theorem spodAmpDerivTensor_apply [DecidableEq κ] [∀ k, DecidableEq (ρ k)]
    (idx : Sigma ρ) (k : κ) (idx' : Sigma ρ) :
    spodAmpDerivTensor idx k idx' = if idx = idx' ∧ idx.1 = k then 1 else 0 := rfl

/-- Derivative 3-tensor `(D_sᵀ)' ∈ ℝ^{K × r × r}` of `a_s ↦ D_s(a_s)ᵀ`. -/
def spodAmpTransposeDerivTensor [DecidableEq κ] [∀ k, DecidableEq (ρ k)] :
    κ → Sigma ρ → Sigma ρ → ℝ :=
  spodTensorTranspose spodAmpDerivTensor

theorem spodAmpTransposeDerivTensor_def [DecidableEq κ] [∀ k, DecidableEq (ρ k)] :
    (spodAmpTransposeDerivTensor : κ → Sigma ρ → Sigma ρ → ℝ) =
      spodTensorTranspose spodAmpDerivTensor := rfl

@[simp, grind =]
theorem spodAmpTransposeDerivTensor_apply [DecidableEq κ] [∀ k, DecidableEq (ρ k)]
    (k : κ) (idx idx' : Sigma ρ) :
    spodAmpTransposeDerivTensor k idx idx' = if idx = idx' ∧ idx.1 = k then 1 else 0 := rfl

/-- Contracting `D_s'` along the amplitude direction `da` recovers `D_s(da)`. -/
@[simp]
theorem spodTensorContractParam_spodAmpDerivTensor [Fintype κ] [DecidableEq κ]
    [∀ k, Fintype (ρ k)] [∀ k, DecidableEq (ρ k)] (da : Sigma ρ → ℝ) :
    spodTensorContractParam spodAmpDerivTensor da = spodAmpBlockDiag da := by
  ext idx k
  simp only [spodTensorContractParam_apply, spodAmpDerivTensor_apply, spodAmpBlockDiag_apply]
  by_cases hk : idx.1 = k
  · simp [hk]
  · simp [hk]

/-- Contracting `D_s'` on the shift axis with `dz` acts as `h ↦ D_s(h) *ᵥ dz`. -/
theorem spodTensorContractMid_spodAmpDerivTensor_mulVec [Fintype κ] [DecidableEq κ]
    [∀ k, Fintype (ρ k)] [∀ k, DecidableEq (ρ k)] (dz : κ → ℝ) (h : Sigma ρ → ℝ) :
    spodTensorContractMid spodAmpDerivTensor dz *ᵥ h = spodAmpBlockDiag h *ᵥ dz := by
  rw [spodTensorContractMid_mulVec, spodTensorContractParam_spodAmpDerivTensor]

/-- Contracting `(D_sᵀ)'` along the amplitude direction `da` recovers `D_s(da)ᵀ`. -/
@[simp]
theorem spodTensorContractParam_spodAmpTransposeDerivTensor [Fintype κ] [DecidableEq κ]
    [∀ k, Fintype (ρ k)] [∀ k, DecidableEq (ρ k)] (da : Sigma ρ → ℝ) :
    spodTensorContractParam spodAmpTransposeDerivTensor da = (spodAmpBlockDiag da)ᵀ := by
  rw [spodAmpTransposeDerivTensor_def, spodTensorContractParam_transpose,
    spodTensorContractParam_spodAmpDerivTensor]

/-- Contracting `(D_sᵀ)'` on its middle axis with `w : Sigma ρ → ℝ` equals `D_s(w)ᵀ`. -/
@[simp]
theorem spodTensorContractMid_spodAmpTransposeDerivTensor [Fintype κ] [DecidableEq κ]
    [∀ k, Fintype (ρ k)] [∀ k, DecidableEq (ρ k)] (w : Sigma ρ → ℝ) :
    spodTensorContractMid spodAmpTransposeDerivTensor w = (spodAmpBlockDiag w)ᵀ := by
  ext k idx'
  simp only [spodTensorContractMid_apply, spodAmpTransposeDerivTensor_apply,
    Matrix.transpose_apply, spodAmpBlockDiag_apply]
  rw [Finset.sum_eq_single idx']
  · by_cases hk : idx'.1 = k <;> simp [hk]
  · intro idx _ hne; simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ idx') hmem

/-- Action of `(D_sᵀ)' w` on an amplitude perturbation `h` equals `D_s(h)ᵀ *ᵥ w`. -/
theorem spodTensorContractMid_spodAmpTransposeDerivTensor_mulVec [Fintype κ] [DecidableEq κ]
    [∀ k, Fintype (ρ k)] [∀ k, DecidableEq (ρ k)] (w h : Sigma ρ → ℝ) :
    spodTensorContractMid spodAmpTransposeDerivTensor w *ᵥ h =
      (spodAmpBlockDiag h)ᵀ *ᵥ w := by
  rw [spodTensorContractMid_mulVec, spodTensorContractParam_spodAmpTransposeDerivTensor]

/-- Shift-derivative 3-tensor `V_s'(z_s) ∈ ℝ^{m × r × K}` built from `W_s`. -/
def spodBasisDerivTensor [DecidableEq κ] (W_s : Matrix m (Sigma ρ) ℝ) :
    m → Sigma ρ → κ → ℝ :=
  fun x idx k ↦ if idx.1 = k then W_s x idx else 0

theorem spodBasisDerivTensor_def [DecidableEq κ] (W_s : Matrix m (Sigma ρ) ℝ) :
    spodBasisDerivTensor W_s = fun x idx k ↦ if idx.1 = k then W_s x idx else 0 := rfl

@[simp, grind =]
theorem spodBasisDerivTensor_apply [DecidableEq κ] (W_s : Matrix m (Sigma ρ) ℝ)
    (x : m) (idx : Sigma ρ) (k : κ) :
    spodBasisDerivTensor W_s x idx k = if idx.1 = k then W_s x idx else 0 := rfl

/-- Contracting `V_s'` with `a_s` yields `W_s * D_s(a_s)`. -/
theorem spodTensorContractMid_spodBasisDerivTensor [Fintype κ] [DecidableEq κ]
    [∀ k, Fintype (ρ k)] (W_s : Matrix m (Sigma ρ) ℝ) (a_s : Sigma ρ → ℝ) :
    spodTensorContractMid (spodBasisDerivTensor W_s) a_s = W_s * spodAmpBlockDiag a_s := by
  ext x k
  simp only [spodTensorContractMid_apply, spodBasisDerivTensor_apply, Matrix.mul_apply,
    spodAmpBlockDiag_apply]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  by_cases hk : idx.1 = k <;> simp [hk]

/-- Shift-derivative 3-tensor `(V_sᵀ)'(z_s) ∈ ℝ^{r × m × K}` built from `W_s`. -/
def spodBasisTransposeDerivTensor [DecidableEq κ] (W_s : Matrix m (Sigma ρ) ℝ) :
    Sigma ρ → m → κ → ℝ :=
  spodTensorTranspose (spodBasisDerivTensor W_s)

theorem spodBasisTransposeDerivTensor_def [DecidableEq κ] (W_s : Matrix m (Sigma ρ) ℝ) :
    spodBasisTransposeDerivTensor W_s = spodTensorTranspose (spodBasisDerivTensor W_s) := rfl

@[simp, grind =]
theorem spodBasisTransposeDerivTensor_apply [DecidableEq κ] (W_s : Matrix m (Sigma ρ) ℝ)
    (idx : Sigma ρ) (x : m) (k : κ) :
    spodBasisTransposeDerivTensor W_s idx x k = if idx.1 = k then W_s x idx else 0 := rfl

/-- Contracting `(V_sᵀ)'` on the spatial axis with `w : m → ℝ` equals `D_s(W_sᵀ *ᵥ w)`. -/
theorem spodTensorContractMid_spodBasisTransposeDerivTensor [Fintype m] [DecidableEq κ]
    (W_s : Matrix m (Sigma ρ) ℝ) (w : m → ℝ) :
    spodTensorContractMid (spodBasisTransposeDerivTensor W_s) w =
      spodAmpBlockDiag (W_sᵀ *ᵥ w) := by
  ext idx k
  simp only [spodTensorContractMid_apply, spodBasisTransposeDerivTensor_apply,
    spodAmpBlockDiag_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  by_cases hk : idx.1 = k
  · simp [hk]
  · simp [hk]

/-- Shift-derivative 3-tensor `(W_sᵀ)'(z_s) ∈ ℝ^{r × m × K}` built from the second-derivative
basis matrix `X_s`. -/
def spodDerivBasisTransposeDerivTensor [DecidableEq κ] (X_s : Matrix m (Sigma ρ) ℝ) :
    Sigma ρ → m → κ → ℝ :=
  spodTensorTranspose (spodBasisDerivTensor X_s)

theorem spodDerivBasisTransposeDerivTensor_def [DecidableEq κ] (X_s : Matrix m (Sigma ρ) ℝ) :
    spodDerivBasisTransposeDerivTensor X_s = spodTensorTranspose (spodBasisDerivTensor X_s) := rfl

@[simp, grind =]
theorem spodDerivBasisTransposeDerivTensor_apply [DecidableEq κ] (X_s : Matrix m (Sigma ρ) ℝ)
    (idx : Sigma ρ) (x : m) (k : κ) :
    spodDerivBasisTransposeDerivTensor X_s idx x k = if idx.1 = k then X_s x idx else 0 := rfl

/-- Contracting `(W_sᵀ)'` on the spatial axis with `w : m → ℝ` equals `D_s(X_sᵀ *ᵥ w)`. -/
theorem spodTensorContractMid_spodDerivBasisTransposeDerivTensor [Fintype m] [DecidableEq κ]
    (X_s : Matrix m (Sigma ρ) ℝ) (w : m → ℝ) :
    spodTensorContractMid (spodDerivBasisTransposeDerivTensor X_s) w =
      spodAmpBlockDiag (X_sᵀ *ᵥ w) :=
  spodTensorContractMid_spodBasisTransposeDerivTensor X_s w

/-- General reduced bilinear derivative 3-tensor in `ℝ^{r × r × K}` for a matrix product
`L(z)ᵀ * R(z)` whose columns shift frame-wise with derivatives `L'` and `R'`. -/
def spodBilinDerivTensor [Fintype m] [DecidableEq κ]
    (L L' R R' : Matrix m (Sigma ρ) ℝ) : Sigma ρ → Sigma ρ → κ → ℝ :=
  fun i j k ↦
    (if i.1 = k then (L'ᵀ * R) i j else 0) + (if j.1 = k then (Lᵀ * R') i j else 0)

theorem spodBilinDerivTensor_def [Fintype m] [DecidableEq κ]
    (L L' R R' : Matrix m (Sigma ρ) ℝ) :
    spodBilinDerivTensor L L' R R' = fun i j k ↦
      (if i.1 = k then (L'ᵀ * R) i j else 0) + (if j.1 = k then (Lᵀ * R') i j else 0) := rfl

@[simp, grind =]
theorem spodBilinDerivTensor_apply [Fintype m] [DecidableEq κ]
    (L L' R R' : Matrix m (Sigma ρ) ℝ) (i j : Sigma ρ) (k : κ) :
    spodBilinDerivTensor L L' R R' i j k =
      (if i.1 = k then (L'ᵀ * R) i j else 0) + (if j.1 = k then (Lᵀ * R') i j else 0) := rfl

/-- Derivative 3-tensor `M'_{1,s}(z_s) ∈ ℝ^{r × r × K}` of `M_{1,s}(z) = V_s(z)ᵀ V_s(z)`. -/
def spodM1DerivTensor [Fintype m] [DecidableEq κ]
    (V_s W_s : Matrix m (Sigma ρ) ℝ) : Sigma ρ → Sigma ρ → κ → ℝ :=
  spodBilinDerivTensor V_s W_s V_s W_s

theorem spodM1DerivTensor_def [Fintype m] [DecidableEq κ]
    (V_s W_s : Matrix m (Sigma ρ) ℝ) :
    spodM1DerivTensor V_s W_s = spodBilinDerivTensor V_s W_s V_s W_s := rfl

@[simp, grind =]
theorem spodM1DerivTensor_apply [Fintype m] [DecidableEq κ]
    (V_s W_s : Matrix m (Sigma ρ) ℝ) (i j : Sigma ρ) (k : κ) :
    spodM1DerivTensor V_s W_s i j k = spodBilinDerivTensor V_s W_s V_s W_s i j k := rfl

/-- Derivative 3-tensor `M'_{2,s}(z_s) ∈ ℝ^{r × r × K}` of `M_{2,s}(z) = W_s(z)ᵀ W_s(z)`. -/
def spodM2DerivTensor [Fintype m] [DecidableEq κ]
    (W_s X_s : Matrix m (Sigma ρ) ℝ) : Sigma ρ → Sigma ρ → κ → ℝ :=
  spodBilinDerivTensor W_s X_s W_s X_s

theorem spodM2DerivTensor_def [Fintype m] [DecidableEq κ]
    (W_s X_s : Matrix m (Sigma ρ) ℝ) :
    spodM2DerivTensor W_s X_s = spodBilinDerivTensor W_s X_s W_s X_s := rfl

@[simp, grind =]
theorem spodM2DerivTensor_apply [Fintype m] [DecidableEq κ]
    (W_s X_s : Matrix m (Sigma ρ) ℝ) (i j : Sigma ρ) (k : κ) :
    spodM2DerivTensor W_s X_s i j k = spodBilinDerivTensor W_s X_s W_s X_s i j k := rfl

/-- Derivative 3-tensor `N'_s(z_s) ∈ ℝ^{r × r × K}` of `N_s(z) = V_s(z)ᵀ W_s(z)`. -/
def spodNDerivTensor [Fintype m] [DecidableEq κ]
    (V_s W_s X_s : Matrix m (Sigma ρ) ℝ) : Sigma ρ → Sigma ρ → κ → ℝ :=
  spodBilinDerivTensor V_s W_s W_s X_s

theorem spodNDerivTensor_def [Fintype m] [DecidableEq κ]
    (V_s W_s X_s : Matrix m (Sigma ρ) ℝ) :
    spodNDerivTensor V_s W_s X_s = spodBilinDerivTensor V_s W_s W_s X_s := rfl

@[simp, grind =]
theorem spodNDerivTensor_apply [Fintype m] [DecidableEq κ]
    (V_s W_s X_s : Matrix m (Sigma ρ) ℝ) (i j : Sigma ρ) (k : κ) :
    spodNDerivTensor V_s W_s X_s i j k = spodBilinDerivTensor V_s W_s W_s X_s i j k := rfl

/-- Derivative 3-tensor `(N_sᵀ)'(z_s) ∈ ℝ^{r × r × K}` of `N_s(z)ᵀ = W_s(z)ᵀ V_s(z)`. -/
def spodNTransposeDerivTensor [Fintype m] [DecidableEq κ]
    (V_s W_s X_s : Matrix m (Sigma ρ) ℝ) : Sigma ρ → Sigma ρ → κ → ℝ :=
  spodBilinDerivTensor W_s X_s V_s W_s

theorem spodNTransposeDerivTensor_def [Fintype m] [DecidableEq κ]
    (V_s W_s X_s : Matrix m (Sigma ρ) ℝ) :
    spodNTransposeDerivTensor V_s W_s X_s = spodBilinDerivTensor W_s X_s V_s W_s := rfl

@[simp, grind =]
theorem spodNTransposeDerivTensor_apply [Fintype m] [DecidableEq κ]
    (V_s W_s X_s : Matrix m (Sigma ρ) ℝ) (i j : Sigma ρ) (k : κ) :
    spodNTransposeDerivTensor V_s W_s X_s i j k = spodBilinDerivTensor W_s X_s V_s W_s i j k := rfl

/-- Derivative 3-tensor `A'_{1,s}(z_s) ∈ ℝ^{r × r × K}` of `A_{1,s}(z) = V_s(z)ᵀ A V_s(z)`. -/
def spodA1DerivTensor [Fintype m] [DecidableEq κ]
    (A : Matrix m m ℝ) (V_s W_s : Matrix m (Sigma ρ) ℝ) : Sigma ρ → Sigma ρ → κ → ℝ :=
  spodBilinDerivTensor V_s W_s (A * V_s) (A * W_s)

theorem spodA1DerivTensor_def [Fintype m] [DecidableEq κ]
    (A : Matrix m m ℝ) (V_s W_s : Matrix m (Sigma ρ) ℝ) :
    spodA1DerivTensor A V_s W_s = spodBilinDerivTensor V_s W_s (A * V_s) (A * W_s) := rfl

@[simp, grind =]
theorem spodA1DerivTensor_apply [Fintype m] [DecidableEq κ]
    (A : Matrix m m ℝ) (V_s W_s : Matrix m (Sigma ρ) ℝ) (i j : Sigma ρ) (k : κ) :
    spodA1DerivTensor A V_s W_s i j k =
      spodBilinDerivTensor V_s W_s (A * V_s) (A * W_s) i j k := rfl

/-- Derivative 3-tensor `A'_{2,s}(z_s) ∈ ℝ^{r × r × K}` of `A_{2,s}(z) = W_s(z)ᵀ A V_s(z)`. -/
def spodA2DerivTensor [Fintype m] [DecidableEq κ]
    (A : Matrix m m ℝ) (V_s W_s X_s : Matrix m (Sigma ρ) ℝ) : Sigma ρ → Sigma ρ → κ → ℝ :=
  spodBilinDerivTensor W_s X_s (A * V_s) (A * W_s)

theorem spodA2DerivTensor_def [Fintype m] [DecidableEq κ]
    (A : Matrix m m ℝ) (V_s W_s X_s : Matrix m (Sigma ρ) ℝ) :
    spodA2DerivTensor A V_s W_s X_s = spodBilinDerivTensor W_s X_s (A * V_s) (A * W_s) := rfl

@[simp, grind =]
theorem spodA2DerivTensor_apply [Fintype m] [DecidableEq κ]
    (A : Matrix m m ℝ) (V_s W_s X_s : Matrix m (Sigma ρ) ℝ) (i j : Sigma ρ) (k : κ) :
    spodA2DerivTensor A V_s W_s X_s i j k =
      spodBilinDerivTensor W_s X_s (A * V_s) (A * W_s) i j k := rfl

/-- Transpose compatibility `(N_sᵀ)' = spodTensorTranspose N'_s`. -/
theorem spodNTransposeDerivTensor_eq_transpose [Fintype m] [DecidableEq κ]
    (V_s W_s X_s : Matrix m (Sigma ρ) ℝ) :
    spodNTransposeDerivTensor V_s W_s X_s =
      spodTensorTranspose (spodNDerivTensor V_s W_s X_s) := by
  ext i j k
  simp only [spodNTransposeDerivTensor_apply, spodNDerivTensor_apply, spodTensorTranspose_apply,
    spodBilinDerivTensor_apply]
  have h1 : (X_sᵀ * V_s) i j = (V_sᵀ * X_s) j i := by
    rw [← Matrix.transpose_apply (V_sᵀ * X_s) i j, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have h2 : (W_sᵀ * W_s) i j = (W_sᵀ * W_s) j i := by
    rw [← Matrix.transpose_apply (W_sᵀ * W_s) i j, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  rw [h1, h2, add_comm]

/-- **Reduced-dimension scaling identity**: `M'_{1,s}` is determined purely by the
reduced `r × r` coupling matrix `N_s = V_sᵀ W_s`, with zero dependence on the FOM dimension `m`. -/
theorem spodM1DerivTensor_eq_of_spodN [Fintype m] [DecidableEq κ]
    (V_s W_s : Matrix m (Sigma ρ) ℝ) (i j : Sigma ρ) (k : κ) :
    spodM1DerivTensor V_s W_s i j k =
      (if i.1 = k then (spodN V_s W_s)ᵀ i j else 0) +
        (if j.1 = k then spodN V_s W_s i j else 0) := by
  simp only [spodM1DerivTensor, spodBilinDerivTensor_apply, spodN_def, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-! #### Time-derivative chain rules for matrix-vector products along `(a_s t, z_s t)` -/

section ChainRules

private lemma hasDerivAt_spodBasis_col_along_z [Fintype m] [Finite κ]
    (T_bar dT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) {z_s : ℝ → κ → ℝ} {dz_s : κ → ℝ} {t : ℝ}
    (hz : HasDerivAt z_s dz_s t)
    (hT : ∀ (k : κ) (x y : m),
      HasDerivAt (fun z ↦ T_bar k z x y) (dT_bar k (z_s t k) x y) (z_s t k))
    (x : m) (idx : Sigma ρ) :
    HasDerivAt (fun s ↦ spodBasisMatrix T_bar U (z_s s) x idx)
      (spodDerivBasisMatrix dT_bar U (z_s t) x idx * dz_s idx.1) t := by
  let : Fintype κ := Fintype.ofFinite κ
  simpa only [Function.comp_def, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul] using
    (hasFDerivAt_spodBasisMatrix_entry T_bar dT_bar U hT x idx).comp_hasDerivAt t hz

private lemma hasDerivAt_spodDerivBasis_col_along_z [Fintype m] [Finite κ]
    (dT_bar ddT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) {z_s : ℝ → κ → ℝ} {dz_s : κ → ℝ} {t : ℝ}
    (hz : HasDerivAt z_s dz_s t)
    (hdT : ∀ (k : κ) (x y : m),
      HasDerivAt (fun z ↦ dT_bar k z x y) (ddT_bar k (z_s t k) x y) (z_s t k))
    (x : m) (idx : Sigma ρ) :
    HasDerivAt (fun s ↦ spodDerivBasisMatrix dT_bar U (z_s s) x idx)
      (spodSecondDerivBasisMatrix ddT_bar U (z_s t) x idx * dz_s idx.1) t := by
  let : Fintype κ := Fintype.ofFinite κ
  simpa only [Function.comp_def, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul] using
    (hasFDerivAt_spodDerivBasisMatrix_entry dT_bar ddT_bar U hdT x idx).comp_hasDerivAt t hz

private lemma hasDerivAt_spodMulBasis_col_along_z [Fintype m] (A : Matrix m m ℝ)
    (L L' : ℝ → Matrix m (Sigma ρ) ℝ) {dz_s : κ → ℝ} {t : ℝ}
    (hL : ∀ (x : m) (idx : Sigma ρ),
      HasDerivAt (fun s ↦ L s x idx) (L' t x idx * dz_s idx.1) t)
    (x : m) (idx : Sigma ρ) :
    HasDerivAt (fun s ↦ (A * L s) x idx) ((A * L' t) x idx * dz_s idx.1) t := by
  have hfn : (fun s ↦ (A * L s) x idx) = fun s ↦ ∑ y : m, A x y * L s y idx := by
    ext s; simp [Matrix.mul_apply]
  rw [hfn]
  convert HasDerivAt.fun_sum (fun y (_ : y ∈ Finset.univ) ↦ (hL y idx).const_mul (A x y)) using 1
  simp only [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ by ring

/-- Time derivative of `s ↦ (V_s(z_s s))ᵀ *ᵥ w` for fixed `w : m → ℝ`. -/
theorem hasDerivAt_spodBasisMatrix_transpose_mulVec [Fintype m] [Fintype κ] [DecidableEq κ]
    (T_bar dT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) {z_s : ℝ → κ → ℝ} {dz_s : κ → ℝ} {t : ℝ}
    (hz : HasDerivAt z_s dz_s t)
    (hT : ∀ (k : κ) (x y : m),
      HasDerivAt (fun z ↦ T_bar k z x y) (dT_bar k (z_s t k) x y) (z_s t k))
    (w : m → ℝ) :
    HasDerivAt (fun s ↦ (spodBasisMatrix T_bar U (z_s s))ᵀ *ᵥ w)
      (spodTensorContractParam
        (spodBasisTransposeDerivTensor (spodDerivBasisMatrix dT_bar U (z_s t))) dz_s *ᵥ w) t := by
  rw [hasDerivAt_pi]; intro idx
  have hfn : (fun s ↦ ((spodBasisMatrix T_bar U (z_s s))ᵀ *ᵥ w) idx) =
      fun s ↦ ∑ x : m, spodBasisMatrix T_bar U (z_s s) x idx * w x := by
    ext s; simp [Matrix.mulVec, dotProduct]
  rw [hfn]
  have hsum := HasDerivAt.fun_sum fun x (_ : x ∈ Finset.univ) ↦
    (hasDerivAt_spodBasis_col_along_z T_bar dT_bar U hz hT x idx).mul_const (w x)
  convert hsum using 1
  simp only [Matrix.mulVec, dotProduct, spodTensorContractParam_apply,
    spodBasisTransposeDerivTensor_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

/-- Time derivative of `s ↦ (W_s(z_s s))ᵀ *ᵥ w` for fixed `w : m → ℝ`. -/
theorem hasDerivAt_spodDerivBasisMatrix_transpose_mulVec [Fintype m] [Fintype κ] [DecidableEq κ]
    (dT_bar ddT_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ)
    {z_s : ℝ → κ → ℝ} {dz_s : κ → ℝ} {t : ℝ}
    (hz : HasDerivAt z_s dz_s t)
    (hdT : ∀ (k : κ) (x y : m),
      HasDerivAt (fun z ↦ dT_bar k z x y) (ddT_bar k (z_s t k) x y) (z_s t k))
    (w : m → ℝ) :
    HasDerivAt (fun s ↦ (spodDerivBasisMatrix dT_bar U (z_s s))ᵀ *ᵥ w)
      (spodTensorContractParam
        (spodDerivBasisTransposeDerivTensor
          (spodSecondDerivBasisMatrix ddT_bar U (z_s t))) dz_s *ᵥ w) t :=
  hasDerivAt_spodBasisMatrix_transpose_mulVec dT_bar ddT_bar U hz hdT w

section BilinChainRules

variable [Fintype m] [Fintype κ] [DecidableEq κ] [∀ k, Fintype (ρ k)]

/-- Master time-derivative chain rule for `((L s)ᵀ * R s) *ᵥ v` at fixed `v`. -/
theorem hasDerivAt_spodBilin_mulVec (L L' R R' : ℝ → Matrix m (Sigma ρ) ℝ)
    {dz_s : κ → ℝ} {t : ℝ}
    (hL : ∀ (x : m) (idx : Sigma ρ),
      HasDerivAt (fun s ↦ L s x idx) (L' t x idx * dz_s idx.1) t)
    (hR : ∀ (x : m) (idx : Sigma ρ),
      HasDerivAt (fun s ↦ R s x idx) (R' t x idx * dz_s idx.1) t)
    (v : Sigma ρ → ℝ) :
    HasDerivAt (fun s ↦ ((L s)ᵀ * R s) *ᵥ v)
      (spodTensorContractParam (spodBilinDerivTensor (L t) (L' t) (R t) (R' t)) dz_s *ᵥ v) t := by
  rw [hasDerivAt_pi]; intro i
  have hentry : ∀ j : Sigma ρ,
      HasDerivAt (fun s ↦ ((L s)ᵀ * R s) i j)
        (spodTensorContractParam
          (spodBilinDerivTensor (L t) (L' t) (R t) (R' t)) dz_s i j) t := fun j ↦ by
    have hfn : (fun s ↦ ((L s)ᵀ * R s) i j) = fun s ↦ ∑ x : m, L s x i * R s x j := by
      ext s; simp [Matrix.mul_apply]
    have hsum := HasDerivAt.fun_sum fun x (_ : x ∈ Finset.univ) ↦
      (hL x i).mul (hR x j)
    rw [hfn]
    convert hsum using 1
    simp only [spodTensorContractParam_apply, spodBilinDerivTensor_apply, add_mul, ite_mul,
      zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    congr 1 <;> refine Finset.sum_congr rfl fun x _ ↦ by ring
  have hvec : (fun s ↦ (((L s)ᵀ * R s) *ᵥ v) i) =
      fun s ↦ ∑ j : Sigma ρ, ((L s)ᵀ * R s) i j * v j := by
    ext s; simp [Matrix.mulVec, dotProduct]
  rw [hvec]
  convert HasDerivAt.fun_sum (fun j (_ : j ∈ Finset.univ) ↦ (hentry j).mul_const (v j)) using 1
  simp [Matrix.mulVec, dotProduct]

/-- Time derivative of `s ↦ spodM1 (V_s(z_s s)) *ᵥ v` at fixed `v`. -/
theorem hasDerivAt_spodM1_mulVec (T_bar dT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) {z_s : ℝ → κ → ℝ} {dz_s : κ → ℝ} {t : ℝ}
    (hz : HasDerivAt z_s dz_s t)
    (hT : ∀ (k : κ) (x y : m),
      HasDerivAt (fun z ↦ T_bar k z x y) (dT_bar k (z_s t k) x y) (z_s t k))
    (v : Sigma ρ → ℝ) :
    HasDerivAt (fun s ↦ spodM1 (spodBasisMatrix T_bar U (z_s s)) *ᵥ v)
      (spodTensorContractParam
        (spodM1DerivTensor (spodBasisMatrix T_bar U (z_s t))
          (spodDerivBasisMatrix dT_bar U (z_s t))) dz_s *ᵥ v) t :=
  hasDerivAt_spodBilin_mulVec
    (fun s ↦ spodBasisMatrix T_bar U (z_s s))
    (fun s ↦ spodDerivBasisMatrix dT_bar U (z_s s))
    (fun s ↦ spodBasisMatrix T_bar U (z_s s))
    (fun s ↦ spodDerivBasisMatrix dT_bar U (z_s s))
    (hasDerivAt_spodBasis_col_along_z T_bar dT_bar U hz hT)
    (hasDerivAt_spodBasis_col_along_z T_bar dT_bar U hz hT) v

/-- Time derivative of `s ↦ spodM2 (W_s(z_s s)) *ᵥ v` at fixed `v`. -/
theorem hasDerivAt_spodM2_mulVec (dT_bar ddT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) {z_s : ℝ → κ → ℝ} {dz_s : κ → ℝ} {t : ℝ}
    (hz : HasDerivAt z_s dz_s t)
    (hdT : ∀ (k : κ) (x y : m),
      HasDerivAt (fun z ↦ dT_bar k z x y) (ddT_bar k (z_s t k) x y) (z_s t k))
    (v : Sigma ρ → ℝ) :
    HasDerivAt (fun s ↦ spodM2 (spodDerivBasisMatrix dT_bar U (z_s s)) *ᵥ v)
      (spodTensorContractParam
        (spodM2DerivTensor (spodDerivBasisMatrix dT_bar U (z_s t))
          (spodSecondDerivBasisMatrix ddT_bar U (z_s t))) dz_s *ᵥ v) t :=
  hasDerivAt_spodBilin_mulVec
    (fun s ↦ spodDerivBasisMatrix dT_bar U (z_s s))
    (fun s ↦ spodSecondDerivBasisMatrix ddT_bar U (z_s s))
    (fun s ↦ spodDerivBasisMatrix dT_bar U (z_s s))
    (fun s ↦ spodSecondDerivBasisMatrix ddT_bar U (z_s s))
    (hasDerivAt_spodDerivBasis_col_along_z dT_bar ddT_bar U hz hdT)
    (hasDerivAt_spodDerivBasis_col_along_z dT_bar ddT_bar U hz hdT) v

/-- Time derivative of `s ↦ spodN (V_s(z_s s)) (W_s(z_s s)) *ᵥ v` at fixed `v`. -/
theorem hasDerivAt_spodN_mulVec (T_bar dT_bar ddT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) {z_s : ℝ → κ → ℝ} {dz_s : κ → ℝ} {t : ℝ}
    (hz : HasDerivAt z_s dz_s t)
    (hT : ∀ (k : κ) (x y : m),
      HasDerivAt (fun z ↦ T_bar k z x y) (dT_bar k (z_s t k) x y) (z_s t k))
    (hdT : ∀ (k : κ) (x y : m),
      HasDerivAt (fun z ↦ dT_bar k z x y) (ddT_bar k (z_s t k) x y) (z_s t k))
    (v : Sigma ρ → ℝ) :
    HasDerivAt
      (fun s ↦ spodN (spodBasisMatrix T_bar U (z_s s))
        (spodDerivBasisMatrix dT_bar U (z_s s)) *ᵥ v)
      (spodTensorContractParam
        (spodNDerivTensor (spodBasisMatrix T_bar U (z_s t))
          (spodDerivBasisMatrix dT_bar U (z_s t))
          (spodSecondDerivBasisMatrix ddT_bar U (z_s t))) dz_s *ᵥ v) t :=
  hasDerivAt_spodBilin_mulVec
    (fun s ↦ spodBasisMatrix T_bar U (z_s s))
    (fun s ↦ spodDerivBasisMatrix dT_bar U (z_s s))
    (fun s ↦ spodDerivBasisMatrix dT_bar U (z_s s))
    (fun s ↦ spodSecondDerivBasisMatrix ddT_bar U (z_s s))
    (hasDerivAt_spodBasis_col_along_z T_bar dT_bar U hz hT)
    (hasDerivAt_spodDerivBasis_col_along_z dT_bar ddT_bar U hz hdT) v

/-- Time derivative of `s ↦ (spodN (V_s(z_s s)) (W_s(z_s s)))ᵀ *ᵥ v` at fixed `v`. -/
theorem hasDerivAt_spodN_transpose_mulVec (T_bar dT_bar ddT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) {z_s : ℝ → κ → ℝ} {dz_s : κ → ℝ} {t : ℝ}
    (hz : HasDerivAt z_s dz_s t)
    (hT : ∀ (k : κ) (x y : m),
      HasDerivAt (fun z ↦ T_bar k z x y) (dT_bar k (z_s t k) x y) (z_s t k))
    (hdT : ∀ (k : κ) (x y : m),
      HasDerivAt (fun z ↦ dT_bar k z x y) (ddT_bar k (z_s t k) x y) (z_s t k))
    (v : Sigma ρ → ℝ) :
    HasDerivAt
      (fun s ↦ (spodN (spodBasisMatrix T_bar U (z_s s))
        (spodDerivBasisMatrix dT_bar U (z_s s)))ᵀ *ᵥ v)
      (spodTensorContractParam
        (spodNTransposeDerivTensor (spodBasisMatrix T_bar U (z_s t))
          (spodDerivBasisMatrix dT_bar U (z_s t))
          (spodSecondDerivBasisMatrix ddT_bar U (z_s t))) dz_s *ᵥ v) t := by
  have h := hasDerivAt_spodBilin_mulVec
    (fun s ↦ spodDerivBasisMatrix dT_bar U (z_s s))
    (fun s ↦ spodSecondDerivBasisMatrix ddT_bar U (z_s s))
    (fun s ↦ spodBasisMatrix T_bar U (z_s s))
    (fun s ↦ spodDerivBasisMatrix dT_bar U (z_s s))
    (hasDerivAt_spodDerivBasis_col_along_z dT_bar ddT_bar U hz hdT)
    (hasDerivAt_spodBasis_col_along_z T_bar dT_bar U hz hT) v
  simpa only [spodN_def, spodNTransposeDerivTensor, Matrix.transpose_mul,
    Matrix.transpose_transpose] using h

/-- Time derivative of `s ↦ spodA1 A (V_s(z_s s)) *ᵥ v` at fixed `v`. -/
theorem hasDerivAt_spodA1_mulVec (A : Matrix m m ℝ) (T_bar dT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) {z_s : ℝ → κ → ℝ} {dz_s : κ → ℝ} {t : ℝ}
    (hz : HasDerivAt z_s dz_s t)
    (hT : ∀ (k : κ) (x y : m),
      HasDerivAt (fun z ↦ T_bar k z x y) (dT_bar k (z_s t k) x y) (z_s t k))
    (v : Sigma ρ → ℝ) :
    HasDerivAt (fun s ↦ spodA1 A (spodBasisMatrix T_bar U (z_s s)) *ᵥ v)
      (spodTensorContractParam
        (spodA1DerivTensor A (spodBasisMatrix T_bar U (z_s t))
          (spodDerivBasisMatrix dT_bar U (z_s t))) dz_s *ᵥ v) t := by
  have h := hasDerivAt_spodBilin_mulVec
    (fun s ↦ spodBasisMatrix T_bar U (z_s s))
    (fun s ↦ spodDerivBasisMatrix dT_bar U (z_s s))
    (fun s ↦ A * spodBasisMatrix T_bar U (z_s s))
    (fun s ↦ A * spodDerivBasisMatrix dT_bar U (z_s s))
    (hasDerivAt_spodBasis_col_along_z T_bar dT_bar U hz hT)
    (hasDerivAt_spodMulBasis_col_along_z A
      (fun s ↦ spodBasisMatrix T_bar U (z_s s))
      (fun s ↦ spodDerivBasisMatrix dT_bar U (z_s s))
      (hasDerivAt_spodBasis_col_along_z T_bar dT_bar U hz hT)) v
  simpa only [spodA1_def, spodA1DerivTensor, Matrix.mul_assoc] using h

/-- Time derivative of `s ↦ spodA2 A (V_s(z_s s)) (W_s(z_s s)) *ᵥ v` at fixed `v`. -/
theorem hasDerivAt_spodA2_mulVec (A : Matrix m m ℝ)
    (T_bar dT_bar ddT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) {z_s : ℝ → κ → ℝ} {dz_s : κ → ℝ} {t : ℝ}
    (hz : HasDerivAt z_s dz_s t)
    (hT : ∀ (k : κ) (x y : m),
      HasDerivAt (fun z ↦ T_bar k z x y) (dT_bar k (z_s t k) x y) (z_s t k))
    (hdT : ∀ (k : κ) (x y : m),
      HasDerivAt (fun z ↦ dT_bar k z x y) (ddT_bar k (z_s t k) x y) (z_s t k))
    (v : Sigma ρ → ℝ) :
    HasDerivAt
      (fun s ↦ spodA2 A (spodBasisMatrix T_bar U (z_s s))
        (spodDerivBasisMatrix dT_bar U (z_s s)) *ᵥ v)
      (spodTensorContractParam
        (spodA2DerivTensor A (spodBasisMatrix T_bar U (z_s t))
          (spodDerivBasisMatrix dT_bar U (z_s t))
          (spodSecondDerivBasisMatrix ddT_bar U (z_s t))) dz_s *ᵥ v) t := by
  have h := hasDerivAt_spodBilin_mulVec
    (fun s ↦ spodDerivBasisMatrix dT_bar U (z_s s))
    (fun s ↦ spodSecondDerivBasisMatrix ddT_bar U (z_s s))
    (fun s ↦ A * spodBasisMatrix T_bar U (z_s s))
    (fun s ↦ A * spodDerivBasisMatrix dT_bar U (z_s s))
    (hasDerivAt_spodDerivBasis_col_along_z dT_bar ddT_bar U hz hdT)
    (hasDerivAt_spodMulBasis_col_along_z A
      (fun s ↦ spodBasisMatrix T_bar U (z_s s))
      (fun s ↦ spodDerivBasisMatrix dT_bar U (z_s s))
      (hasDerivAt_spodBasis_col_along_z T_bar dT_bar U hz hT)) v
  simpa only [spodA2_def, spodA2DerivTensor, Matrix.mul_assoc] using h

end BilinChainRules

end ChainRules

end SpodDerivativeTensors

end Papers.arxiv_2412_18950
