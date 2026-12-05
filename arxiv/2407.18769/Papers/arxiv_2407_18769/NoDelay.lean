module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhanhao Zhang, Steen Hørsholt, John Bagterp
   Jørgensen, "Numerical Discretization Methods for the Discounted Linear Quadratic Control
   Problem", arXiv:2407.18769v1, https://arxiv.org/abs/2407.18769. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import PaperLib.Optimization.Control.ZeroOrderHold

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Exponential.Block
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Discounted Linear Quadratic Optimal Control Without Time Delays

Formalization of Section 2.1 of Zhanhao Zhang, Steen Hørsholt, and John Bagterp Jørgensen,
*Numerical Discretization Methods for the Discounted Linear Quadratic Control Problem*
(`arXiv:2407.18769v1`), proved under standard Lean axioms:
1. Continuous-time discounted stage cost `noDelayStageCost` and equivalence to the discrete-time
   discounted LQ-OCP (`noDelayDiscreteStageCost`, `noDelay_discrete_continuous_equivalence`)
   using `Matrix.fromCols`, `Matrix.fromBlocks`, and `Sum.elim`.
2. Differential equation system and uniqueness for Proposition 1 (`noDelayA`, `noDelayB`,
   `noDelayHq`, `noDelayHm`, `noDelayQ`, `noDelayM`, `prop1_ode_uniqueness`).

## Main declarations

- `noDelayStageCost`, `noDelayStageCost_eq_half_sq_norm`: continuous-time discounted LQ stage cost.
- `noDelayA`, `noDelayB`, `noDelayHq`, `noDelayHm`, `noDelayQ`, `noDelayM`: analytic solutions of
  the non-delay matrix ODE system, with ODE verification and uniqueness theorems.
- `noDelayDiscreteStageCost`, `noDelay_discrete_continuous_equivalence`: exact equivalence between
  continuous-time and discrete-time discounted LQ-OCPs without time delays.

## Source correspondence

- `tex/IntroductionZhaz.tex`:
  - Eq. `\label{eq:ContinuousTime-DiscountedLQOCP}`, `\label{eq:stageCost-noTimeDelay}`:
    `noDelayStageCost`, `noDelayDiscreteStageCost`, `noDelay_discrete_continuous_equivalence`.
  - Proposition `\label{prop:DiscretizationoftheLQOCP}`:
    `noDelayA`, `noDelayB`, `noDelayHq`, `noDelayHm`, `noDelayQ`, `noDelayM` and ODE/uniqueness
    theorems.

## Formalization Notes

- None in the scalar-discount non-delay formulation (see `MatrixDiscount.lean` for Remark 1).
-/

public section

open MeasureTheory NormedSpace
open scoped Matrix

namespace Papers.arxiv_2407_18769

/-! ### 1. Continuous-time discounted LQ-OCP and Proposition 1 ODE system -/

section NoDelayDefinitions

variable {ιx ιu ιz : Type*}

private lemma fromBlocks_mulVec_sumElim {α β γ δ R : Type*} [Fintype β] [Fintype γ]
    [NonUnitalNonAssocSemiring R]
    (A : Matrix α β R) (B : Matrix α γ R) (C : Matrix δ β R) (D : Matrix δ γ R)
    (x : β → R) (y : γ → R) :
    Matrix.fromBlocks A B C D *ᵥ Sum.elim x y =
      Sum.elim (A *ᵥ x + B *ᵥ y) (C *ᵥ x + D *ᵥ y) := by
  rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]

private lemma continuous_mat_mul {a b c : Type*} [Fintype b] {F : ℝ → Matrix a b ℝ}
    {G : ℝ → Matrix b c ℝ} (hF : Continuous F) (hG : Continuous G) :
    Continuous fun t ↦ F t * G t :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_finsetSum _ fun k _ ↦
    (hF.matrix_elem i k).mul (hG.matrix_elem k j)

private lemma continuous_exp_smul_mat {m : Type*} [Fintype m] [DecidableEq m]
    (K : Matrix m m ℝ) : Continuous fun t : ℝ ↦ exp (t • K) := by
  open scoped Matrix.Norms.L2Operator in
  exact continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const K t).continuousAt

/-- Continuous-time discounted quadratic stage cost
`l_c(z̃) = (1 / 2) * exp (-μ * t) * (z̃' Q_c z̃)`. -/
noncomputable def noDelayStageCost [Fintype ιz] (μ : ℝ) (Qc : Matrix ιz ιz ℝ) (t : ℝ)
    (zTilde : ιz → ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-μ * t) * dotProduct zTilde (Qc *ᵥ zTilde)

/-- Definitional unfolding of `noDelayStageCost`. -/
lemma noDelayStageCost_def [Fintype ιz] (μ : ℝ) (Qc : Matrix ιz ιz ℝ) (t : ℝ) (zTilde : ιz → ℝ) :
    noDelayStageCost μ Qc t zTilde =
      (1 / 2 : ℝ) * Real.exp (-μ * t) * dotProduct zTilde (Qc *ᵥ zTilde) := by rfl

/-- When `Qc = Wzᵀ * Wz`, `noDelayStageCost` equals
`(1 / 2) * exp (-μ * t) * ∑ i, (Wz *ᵥ z̃) i ^ 2`. -/
theorem noDelayStageCost_eq_half_sq_norm [Fintype ιz] {ιw : Type*} [Fintype ιw]
    (μ : ℝ) (Wz : Matrix ιw ιz ℝ) (t : ℝ) (zTilde : ιz → ℝ) :
    noDelayStageCost μ (Wzᵀ * Wz) t zTilde =
      (1 / 2 : ℝ) * Real.exp (-μ * t) * ∑ i : ιw, (Wz *ᵥ zTilde) i ^ 2 := by
  rw [noDelayStageCost_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  congr 1
  simp only [dotProduct, sq]

/-- Augmented Hamiltonian-style block matrix `H_c = [[A_c, B_c], [0, 0]]`. -/
def noDelayHc (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ) :
    Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ :=
  Matrix.fromBlocks Ac Bc 0 0

/-- Definitional unfolding of `noDelayHc`. -/
lemma noDelayHc_def (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ) :
    noDelayHc Ac Bc = Matrix.fromBlocks Ac Bc 0 0 := by rfl

/-- Shifted generator `H_cq = H_c - (μ / 2) I_{xu}` for `H_q(t)`. -/
noncomputable def noDelayHcq [DecidableEq ιx] [DecidableEq ιu]
    (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ) (μ : ℝ) :
    Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ :=
  noDelayHc Ac Bc - (μ / 2 : ℝ) • 1

/-- Definitional unfolding of `noDelayHcq`. -/
lemma noDelayHcq_def [DecidableEq ιx] [DecidableEq ιu]
    (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ) (μ : ℝ) :
    noDelayHcq Ac Bc μ = noDelayHc Ac Bc - (μ / 2 : ℝ) • 1 := by rfl

/-- Shifted generator `H_cm = H_c - μ I_{xu}` for `H_m(t)`. -/
noncomputable def noDelayHcm [DecidableEq ιx] [DecidableEq ιu]
    (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ) (μ : ℝ) :
    Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ :=
  noDelayHc Ac Bc - μ • 1

/-- Definitional unfolding of `noDelayHcm`. -/
lemma noDelayHcm_def [DecidableEq ιx] [DecidableEq ιu]
    (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ) (μ : ℝ) :
    noDelayHcm Ac Bc μ = noDelayHc Ac Bc - μ • 1 := by rfl

/-- Cross weight matrix `M̄_c = -[C_c D_c]' * Q_c`. -/
def noDelayBarMc [Fintype ιz] (Cc : Matrix ιz ιx ℝ) (Dc : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) :
    Matrix (ιx ⊕ ιu) ιz ℝ :=
  -(Matrix.fromCols Cc Dc)ᵀ * Qc

/-- Definitional unfolding of `noDelayBarMc`. -/
lemma noDelayBarMc_def [Fintype ιz] (Cc : Matrix ιz ιx ℝ) (Dc : Matrix ιz ιu ℝ)
    (Qc : Matrix ιz ιz ℝ) : noDelayBarMc Cc Dc Qc = -(Matrix.fromCols Cc Dc)ᵀ * Qc := by rfl

/-- Quadratic weight matrix `Q̄_c = -M̄_c * [C_c D_c] = [C_c D_c]' * Q_c * [C_c D_c]`. -/
def noDelayBarQc [Fintype ιz] (Cc : Matrix ιz ιx ℝ) (Dc : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) :
    Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ :=
  -noDelayBarMc Cc Dc Qc * Matrix.fromCols Cc Dc

/-- Definitional unfolding of `noDelayBarQc`. -/
lemma noDelayBarQc_def [Fintype ιz] (Cc : Matrix ιz ιx ℝ) (Dc : Matrix ιz ιu ℝ)
    (Qc : Matrix ιz ιz ℝ) :
    noDelayBarQc Cc Dc Qc = -noDelayBarMc Cc Dc Qc * Matrix.fromCols Cc Dc := by rfl

/-- Explicit factored form `Q̄_c = [C_c D_c]' * Q_c * [C_c D_c]`. -/
lemma noDelayBarQc_eq [Fintype ιz] (Cc : Matrix ιz ιx ℝ) (Dc : Matrix ιz ιu ℝ)
    (Qc : Matrix ιz ιz ℝ) :
    noDelayBarQc Cc Dc Qc = (Matrix.fromCols Cc Dc)ᵀ * Qc * Matrix.fromCols Cc Dc := by
  simp [noDelayBarQc_def, noDelayBarMc_def]

/-- Analytic state-transition solution `A(t) = exp (t • A_c)`. -/
noncomputable def noDelayA [Fintype ιx] [DecidableEq ιx] (Ac : Matrix ιx ιx ℝ) (t : ℝ) :
    Matrix ιx ιx ℝ := Dynamics.zohStateMat Ac t

/-- Definitional unfolding of `noDelayA`. -/
lemma noDelayA_def [Fintype ιx] [DecidableEq ιx] (Ac : Matrix ιx ιx ℝ) (t : ℝ) :
    noDelayA Ac t = Dynamics.zohStateMat Ac t := by rfl

/-- Analytic input matrix `B(t) = ∫_0^t A(s) B_c ds`. -/
noncomputable def noDelayB [Fintype ιx] [DecidableEq ιx] (Ac : Matrix ιx ιx ℝ)
    (Bc : Matrix ιx ιu ℝ) (t : ℝ) : Matrix ιx ιu ℝ := Dynamics.zohInputMat Ac Bc t

/-- Definitional unfolding of `noDelayB`. -/
lemma noDelayB_def [Fintype ιx] [DecidableEq ιx] (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ)
    (t : ℝ) : noDelayB Ac Bc t = Dynamics.zohInputMat Ac Bc t := by rfl

/-- State-input fundamental matrix `Γ(t) = exp (t • H_c) = [[A(t), B(t)], [0, I]]`. -/
noncomputable def noDelayGamma [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ) (t : ℝ) : Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ :=
  exp (t • noDelayHc Ac Bc)

/-- Definitional unfolding of `noDelayGamma`. -/
lemma noDelayGamma_def [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ) (t : ℝ) :
    noDelayGamma Ac Bc t = exp (t • noDelayHc Ac Bc) := by rfl

/-- Half-rate discounted matrix exponential `H_q(t) = exp (t • H_{cq})`. -/
noncomputable def noDelayHq [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ) (μ t : ℝ) : Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ :=
  exp (t • noDelayHcq Ac Bc μ)

/-- Definitional unfolding of `noDelayHq`. -/
lemma noDelayHq_def [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ) (μ t : ℝ) :
    noDelayHq Ac Bc μ t = exp (t • noDelayHcq Ac Bc μ) := by rfl

/-- Full-rate discounted matrix exponential `H_m(t) = exp (t • H_{cm})`. -/
noncomputable def noDelayHm [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ) (μ t : ℝ) : Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ :=
  exp (t • noDelayHcm Ac Bc μ)

/-- Definitional unfolding of `noDelayHm`. -/
lemma noDelayHm_def [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ) (μ t : ℝ) :
    noDelayHm Ac Bc μ t = exp (t • noDelayHcm Ac Bc μ) := by rfl

/-- Analytic quadratic weight matrix `Q(t) = ∫_0^t H_q(s)' Q̄_c H_q(s) ds`. -/
noncomputable def noDelayQ [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu] [Fintype ιz]
    (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Dc : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ t : ℝ) :
    Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ :=
  let _ : NormedAddCommGroup (Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ) := Matrix.frobeniusNormedSpace
  ∫ s in (0 : ℝ)..t, (noDelayHq Ac Bc μ s)ᵀ * noDelayBarQc Cc Dc Qc * noDelayHq Ac Bc μ s

/-- Definitional unfolding of `noDelayQ`. -/
lemma noDelayQ_def [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu] [Fintype ιz]
    (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Dc : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ t : ℝ) :
    noDelayQ Ac Bc Cc Dc Qc μ t =
      (let _ : NormedAddCommGroup (Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ) :=
        Matrix.frobeniusNormedAddCommGroup
      let _ : NormedSpace ℝ (Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ) := Matrix.frobeniusNormedSpace
      ∫ s in (0 : ℝ)..t,
        (noDelayHq Ac Bc μ s)ᵀ * noDelayBarQc Cc Dc Qc * noDelayHq Ac Bc μ s) := by
  rfl

/-- Analytic cross weight matrix `M(t) = ∫_0^t H_m(s)' M̄_c ds`. -/
noncomputable def noDelayM [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu] [Fintype ιz]
    (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Dc : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ t : ℝ) :
    Matrix (ιx ⊕ ιu) ιz ℝ :=
  let _ : NormedAddCommGroup (Matrix (ιx ⊕ ιu) ιz ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (ιx ⊕ ιu) ιz ℝ) := Matrix.frobeniusNormedSpace
  ∫ s in (0 : ℝ)..t, (noDelayHm Ac Bc μ s)ᵀ * noDelayBarMc Cc Dc Qc

/-- Definitional unfolding of `noDelayM`. -/
lemma noDelayM_def [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu] [Fintype ιz]
    (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Dc : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ t : ℝ) :
    noDelayM Ac Bc Cc Dc Qc μ t =
      (let _ : NormedAddCommGroup (Matrix (ιx ⊕ ιu) ιz ℝ) := Matrix.frobeniusNormedAddCommGroup
      let _ : NormedSpace ℝ (Matrix (ιx ⊕ ιu) ιz ℝ) := Matrix.frobeniusNormedSpace
      ∫ s in (0 : ℝ)..t, (noDelayHm Ac Bc μ s)ᵀ * noDelayBarMc Cc Dc Qc) := by rfl

/-- Discrete-time quadratic matrix `Q_k = exp (-μ * t_k) • Q`. -/
noncomputable def noDelayDiscreteQ (μ t_k : ℝ) (Q : Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ) :
    Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ :=
  Real.exp (-μ * t_k) • Q

/-- Definitional unfolding of `noDelayDiscreteQ`. -/
lemma noDelayDiscreteQ_def (μ t_k : ℝ) (Q : Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ) :
    noDelayDiscreteQ μ t_k Q = Real.exp (-μ * t_k) • Q := by rfl

/-- Discrete-time cross matrix `M_k = exp (-μ * t_k) • M`. -/
noncomputable def noDelayDiscreteM (μ t_k : ℝ) (M : Matrix (ιx ⊕ ιu) ιz ℝ) :
    Matrix (ιx ⊕ ιu) ιz ℝ :=
  Real.exp (-μ * t_k) • M

/-- Definitional unfolding of `noDelayDiscreteM`. -/
lemma noDelayDiscreteM_def (μ t_k : ℝ) (M : Matrix (ιx ⊕ ιu) ιz ℝ) :
    noDelayDiscreteM μ t_k M = Real.exp (-μ * t_k) • M := by rfl

/-- Discrete-time constant cost term `ρ_k`. -/
noncomputable def noDelayDiscreteRho [Fintype ιz] (μ Ts t_k : ℝ) (Qc : Matrix ιz ιz ℝ)
    (zBar_k : ιz → ℝ) : ℝ :=
  (Real.exp (-μ * t_k) * (1 - Real.exp (-μ * Ts)) / (2 * μ)) * dotProduct zBar_k (Qc *ᵥ zBar_k)

/-- Definitional unfolding of `noDelayDiscreteRho`. -/
lemma noDelayDiscreteRho_def [Fintype ιz] (μ Ts t_k : ℝ) (Qc : Matrix ιz ιz ℝ)
    (zBar_k : ιz → ℝ) :
    noDelayDiscreteRho μ Ts t_k Qc zBar_k =
      (Real.exp (-μ * t_k) * (1 - Real.exp (-μ * Ts)) / (2 * μ)) *
        dotProduct zBar_k (Qc *ᵥ zBar_k) := by rfl

/-- Discrete-time discounted LQ stage cost `l_k(x_k, u_k)`. -/
noncomputable def noDelayDiscreteStageCost [Fintype ιx] [Fintype ιu] [Fintype ιz]
    (μ Ts t_k : ℝ)
    (Q : Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ) (M : Matrix (ιx ⊕ ιu) ιz ℝ) (Qc : Matrix ιz ιz ℝ)
    (x_k : ιx → ℝ) (u_k : ιu → ℝ) (zBar_k : ιz → ℝ) : ℝ :=
  let xu := Sum.elim x_k u_k
  (1 / 2 : ℝ) * dotProduct xu (noDelayDiscreteQ μ t_k Q *ᵥ xu) +
    dotProduct (noDelayDiscreteM μ t_k M *ᵥ zBar_k) xu +
    noDelayDiscreteRho μ Ts t_k Qc zBar_k

/-- Definitional unfolding of `noDelayDiscreteStageCost`. -/
lemma noDelayDiscreteStageCost_def [Fintype ιx] [Fintype ιu] [Fintype ιz] (μ Ts t_k : ℝ)
    (Q : Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ) (M : Matrix (ιx ⊕ ιu) ιz ℝ) (Qc : Matrix ιz ιz ℝ)
    (x_k : ιx → ℝ) (u_k : ιu → ℝ) (zBar_k : ιz → ℝ) :
    noDelayDiscreteStageCost μ Ts t_k Q M Qc x_k u_k zBar_k =
      (1 / 2 : ℝ) * dotProduct (Sum.elim x_k u_k)
          (noDelayDiscreteQ μ t_k Q *ᵥ Sum.elim x_k u_k) +
        dotProduct (noDelayDiscreteM μ t_k M *ᵥ zBar_k) (Sum.elim x_k u_k) +
        noDelayDiscreteRho μ Ts t_k Qc zBar_k := by rfl

end NoDelayDefinitions

/-! ### 3. Proposition 1: Block exponential, ODE verification, uniqueness, and cost equivalence -/

section Proposition1

variable {ιx ιu ιz : Type*}

private lemma integral_matrix_hasDerivAt {a b : Type*} [Fintype a] [Fintype b]
    {f : ℝ → Matrix a b ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt
      (fun s ↦
        let _ : NormedAddCommGroup (Matrix a b ℝ) := Matrix.frobeniusNormedAddCommGroup
        let _ : NormedSpace ℝ (Matrix a b ℝ) := Matrix.frobeniusNormedSpace
        ∫ u in (0 : ℝ)..s, f u)
      (f t) t := by
  have hev : ∀ i j,
      (fun s ↦
        (let _ : NormedAddCommGroup (Matrix a b ℝ) := Matrix.frobeniusNormedAddCommGroup
        let _ : NormedSpace ℝ (Matrix a b ℝ) := Matrix.frobeniusNormedSpace
        ∫ u in (0 : ℝ)..s, f u) i j) =
      fun s ↦ ∫ u in (0 : ℝ)..s, f u i j := fun i j ↦ funext fun s ↦ by
    let _ : NormedAddCommGroup (Matrix a b ℝ) := Matrix.frobeniusNormedAddCommGroup
    let _ : NormedSpace ℝ (Matrix a b ℝ) := Matrix.frobeniusNormedSpace
    let ev : Matrix a b ℝ →L[ℝ] ℝ :=
      { toFun := fun M ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := continuous_id.matrix_elem i j }
    exact (ev.intervalIntegral_comp_comm (hf.intervalIntegrable 0 s)).symm
  let _ : ∀ _ : a, PseudoMetricSpace (b → ℝ) := fun _ ↦ inferInstance
  let _ : PseudoMetricSpace (a → b → ℝ) := inferInstance
  change HasDerivAt (fun s i j ↦
    (let _ : NormedAddCommGroup (Matrix a b ℝ) := Matrix.frobeniusNormedAddCommGroup
    let _ : NormedSpace ℝ (Matrix a b ℝ) := Matrix.frobeniusNormedSpace
    ∫ u in (0 : ℝ)..s, f u) i j) (fun i j ↦ f t i j) t
  rw [hasDerivAt_pi]
  intro i
  rw [hasDerivAt_pi]
  intro j
  rw [hev i j]
  have hfij : Continuous fun u ↦ f u i j := hf.matrix_elem i j
  exact intervalIntegral.integral_hasDerivAt_right (hfij.intervalIntegrable 0 t)
    (hfij.stronglyMeasurableAtFilter volume (nhds t)) hfij.continuousAt

private lemma tNode_mem_Icc {t₀ Ts : ℝ} (hTs : 0 < Ts) {N k : ℕ} (hk : k ≤ N) :
    t₀ + (k : ℝ) * Ts ∈ Set.Icc t₀ (t₀ + (N : ℝ) * Ts) :=
  ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hTs.le),
    add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hTs.le) t₀⟩

/-- Exact block structure `Γ(t) = exp (t • H_c) = [[A(t), B(t)], [0, I]]`. -/
theorem noDelayGamma_eq_fromBlocks [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ) (t : ℝ) :
    noDelayGamma Ac Bc t = Matrix.fromBlocks (noDelayA Ac t) (noDelayB Ac Bc t) 0 1 := by
  open scoped Matrix.Norms.L2Operator in
  rw [noDelayGamma_def, noDelayHc_def, Matrix.fromBlocks_smul, smul_zero,
    Matrix.exp_fromBlocks_zero₂₁, smul_zero, exp_zero]
  congr 1
  ext i j
  rw [noDelayB_def, Dynamics.zohInputMat_eq_integral_exp_mul]
  simp only [smul_zero, exp_zero, Matrix.mul_one]
  let _ : NormedAddCommGroup (Matrix ιx ιu ℝ) := Matrix.linftyOpNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix ιx ιu ℝ) := Matrix.linftyOpNormedSpace
  let _ : ENormedAddMonoid (Matrix ιx ιu ℝ) := NormedAddGroup.toENormedAddMonoid
  have h1 : (∫ s in (0 : ℝ)..1, exp ((1 - s) • (t • Ac)) * (t • Bc)) i j =
      ∫ s in (0 : ℝ)..1, (exp ((1 - s) • (t • Ac)) * (t • Bc)) i j := by
    let ev : Matrix ιx ιu ℝ →L[ℝ] ℝ :=
      { toFun := fun M ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := continuous_id.matrix_elem i j }
    have hcont : Continuous fun s : ℝ ↦ exp ((1 - s) • (t • Ac)) * (t • Bc) := by
      refine continuous_pi fun a ↦ continuous_pi fun b ↦ continuous_finsetSum _ fun k _ ↦ ?_
      have hexp : Continuous fun s : ℝ ↦ exp ((1 - s) • (t • Ac)) :=
        continuous_iff_continuousAt.mpr fun s ↦
          ((hasDerivAt_exp_smul_const (t • Ac) (1 - s)).continuousAt).comp
            (continuous_const.sub continuous_id).continuousAt
      exact (hexp.matrix_elem a k).mul continuous_const
    exact (ev.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 1)).symm
  have h2 : ((∫ τ in (0 : ℝ)..t, exp (τ • Ac)) * Bc) i j =
      ∫ τ in (0 : ℝ)..t, (exp (τ • Ac) * Bc) i j := by
    let ev : Matrix ιx ιx ℝ →L[ℝ] ℝ :=
      { toFun := fun M ↦ (M * Bc) i j
        map_add' := fun M₁ M₂ ↦ by simp [Matrix.add_mul]
        map_smul' := fun c M ↦ by simp [Matrix.smul_mul]
        cont := continuous_finsetSum _ fun k _ ↦
          (continuous_id.matrix_elem i k).mul continuous_const }
    have hcont : Continuous fun τ : ℝ ↦ exp (τ • Ac) :=
      continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_exp_smul_const Ac τ).continuousAt
    exact (ev.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 t)).symm
  refine (h1.trans ?_).trans h2.symm
  by_cases ht0 : t = 0
  · subst ht0; simp
  · have hstep : ∀ s : ℝ, (exp ((1 - s) • (t • Ac)) * (t • Bc)) i j =
        t * (exp (((1 - s) * t) • Ac) * Bc) i j := fun s ↦ by
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, smul_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    simp_rw [hstep, intervalIntegral.integral_const_mul]
    have hs1 : (∫ s in (0 : ℝ)..1, (exp (((1 - s) * t) • Ac) * Bc) i j) =
        ∫ s in (0 : ℝ)..1, (exp ((s * t) • Ac) * Bc) i j := by
      simpa using intervalIntegral.integral_comp_sub_left
        (fun s ↦ (exp ((s * t) • Ac) * Bc) i j) 1 (a := 0) (b := 1)
    have hs2 : (∫ s in (0 : ℝ)..1, (exp ((s * t) • Ac) * Bc) i j) =
        t⁻¹ * ∫ τ in (0 : ℝ)..t, (exp (τ • Ac) * Bc) i j := by
      simpa [zero_mul, one_mul, smul_eq_mul] using
        intervalIntegral.integral_comp_mul_right (fun τ ↦ (exp (τ • Ac) * Bc) i j) ht0
          (a := 0) (b := 1)
    rw [hs1, hs2, ← mul_assoc, mul_inv_cancel₀ ht0, one_mul]

private lemma exp_neg_smul_one {m : Type*} [Fintype m] [DecidableEq m] (c t : ℝ) :
    exp ((-(t * c)) • (1 : Matrix m m ℝ)) = Real.exp (-c * t) • (1 : Matrix m m ℝ) := by
  open scoped Matrix.Norms.L2Operator in
  have hdiag : (-(t * c)) • (1 : Matrix m m ℝ) = Matrix.diagonal (fun _ ↦ -(c * t)) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [hdiag, Matrix.exp_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Pi.coe_exp, Real.exp_eq_exp_ℝ]
  split_ifs with h1
  · rw [neg_mul, mul_one]
  · simp only [mul_zero]

/-- Scalar-discount relation `H_q(t) = exp (-(μ / 2) * t) • Γ(t)`. -/
theorem noDelayHq_eq_smul_gamma [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ) (μ t : ℝ) :
    noDelayHq Ac Bc μ t = Real.exp (-(μ / 2) * t) • noDelayGamma Ac Bc t := by
  open scoped Matrix.Norms.L2Operator in
  rw [noDelayHq_def, noDelayHcq_def, smul_sub, sub_eq_add_neg, noDelayGamma_def]
  have hcomm : Commute (t • noDelayHc Ac Bc) (-(t • ((μ / 2 : ℝ) • (1 : Matrix _ _ ℝ)))) := by
    rw [smul_smul]
    exact Commute.neg_right (Commute.smul_right (Commute.one_right _) _)
  rw [Matrix.exp_add_of_commute _ _ hcomm, smul_smul, ← neg_smul,
    exp_neg_smul_one (μ / 2) t, Matrix.mul_smul, Matrix.mul_one]

/-- Scalar-discount relation `H_m(t) = exp (-μ * t) • Γ(t)`. -/
theorem noDelayHm_eq_smul_gamma [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ) (μ t : ℝ) :
    noDelayHm Ac Bc μ t = Real.exp (-μ * t) • noDelayGamma Ac Bc t := by
  open scoped Matrix.Norms.L2Operator in
  rw [noDelayHm_def, noDelayHcm_def, smul_sub, sub_eq_add_neg, noDelayGamma_def]
  have hcomm : Commute (t • noDelayHc Ac Bc) (-(t • (μ • (1 : Matrix _ _ ℝ)))) := by
    rw [smul_smul]
    exact Commute.neg_right (Commute.smul_right (Commute.one_right _) _)
  rw [Matrix.exp_add_of_commute _ _ hcomm, smul_smul, ← neg_smul,
    exp_neg_smul_one μ t, Matrix.mul_smul, Matrix.mul_one]

/-- Initial condition `A(0) = I`. -/
@[simp]
lemma noDelayA_zero [Fintype ιx] [DecidableEq ιx] (Ac : Matrix ιx ιx ℝ) :
    noDelayA Ac 0 = 1 :=
  Dynamics.zohStateMat_zero Ac

/-- Differential equation `A'(t) = A_c * A(t)` for the non-delay state transition matrix. -/
lemma hasDerivAt_noDelayA [Fintype ιx] [DecidableEq ιx] (Ac : Matrix ιx ιx ℝ) (t : ℝ) :
    HasDerivAt (noDelayA Ac) (Ac * noDelayA Ac t) t :=
  Dynamics.hasDerivAt_zohStateMat Ac t

/-- Initial condition `B(0) = 0`. -/
@[simp]
lemma noDelayB_zero [Fintype ιx] [DecidableEq ιx] (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ) :
    noDelayB Ac Bc 0 = 0 :=
  Dynamics.zohInputMat_zero Ac Bc

/-- Differential equation `B'(t) = A(t) * B_c` for the non-delay zero-order hold input matrix. -/
lemma hasDerivAt_noDelayB [Fintype ιx] [DecidableEq ιx] (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ)
    (t : ℝ) : HasDerivAt (noDelayB Ac Bc) (noDelayA Ac t * Bc) t :=
  Dynamics.hasDerivAt_zohInputMat Ac Bc t

/-- Initial condition `H_q(0) = I_{xu}`. -/
@[simp]
lemma noDelayHq_zero [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ) (μ : ℝ) :
    noDelayHq Ac Bc μ 0 = 1 := by
  simp [noDelayHq_def]

/-- Differential equation `H_q'(t) = H_{cq} * H_q(t)` for the half-rate discounted propagator. -/
lemma hasDerivAt_noDelayHq [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ) (μ t : ℝ) :
    HasDerivAt (noDelayHq Ac Bc μ) (noDelayHcq Ac Bc μ * noDelayHq Ac Bc μ t) t := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℚ (Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ) := .restrictScalars ℚ ℝ _
  exact hasDerivAt_exp_smul_const' (noDelayHcq Ac Bc μ) t

/-- Initial condition `H_m(0) = I_{xu}`. -/
@[simp]
lemma noDelayHm_zero [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ) (μ : ℝ) :
    noDelayHm Ac Bc μ 0 = 1 := by
  simp [noDelayHm_def]

/-- Differential equation `H_m'(t) = H_{cm} * H_m(t)` for the full-rate discounted propagator. -/
lemma hasDerivAt_noDelayHm [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ) (μ t : ℝ) :
    HasDerivAt (noDelayHm Ac Bc μ) (noDelayHcm Ac Bc μ * noDelayHm Ac Bc μ t) t := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℚ (Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ) := .restrictScalars ℚ ℝ _
  exact hasDerivAt_exp_smul_const' (noDelayHcm Ac Bc μ) t

/-- Initial condition `Q(0) = 0`. -/
@[simp]
lemma noDelayQ_zero [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu] [Fintype ιz]
    (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Dc : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ : ℝ) :
    noDelayQ Ac Bc Cc Dc Qc μ 0 = 0 := by
  simp [noDelayQ_def]

/-- Differential equation `Q'(t) = H_q(t)' * Q̄_c * H_q(t)` for the non-delay quadratic weight. -/
lemma hasDerivAt_noDelayQ [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu] [Fintype ιz]
    (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Dc : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ t : ℝ) :
    HasDerivAt (noDelayQ Ac Bc Cc Dc Qc μ)
      ((noDelayHq Ac Bc μ t)ᵀ * noDelayBarQc Cc Dc Qc * noDelayHq Ac Bc μ t) t := by
  have hHq : Continuous (noDelayHq Ac Bc μ) := continuous_exp_smul_mat _
  have hHqT : Continuous fun s ↦ (noDelayHq Ac Bc μ s)ᵀ :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ hHq.matrix_elem j i
  exact integral_matrix_hasDerivAt
    (continuous_mat_mul (continuous_mat_mul hHqT continuous_const) hHq) t

/-- Initial condition `M(0) = 0`. -/
@[simp]
lemma noDelayM_zero [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu] [Fintype ιz]
    (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Dc : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ : ℝ) :
    noDelayM Ac Bc Cc Dc Qc μ 0 = 0 := by
  simp [noDelayM_def]

/-- Differential equation `M'(t) = H_m(t)' * M̄_c` for the non-delay cross weight. -/
lemma hasDerivAt_noDelayM [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu] [Fintype ιz]
    (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Dc : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ t : ℝ) :
    HasDerivAt (noDelayM Ac Bc Cc Dc Qc μ)
      ((noDelayHm Ac Bc μ t)ᵀ * noDelayBarMc Cc Dc Qc) t := by
  have hHm : Continuous (noDelayHm Ac Bc μ) := continuous_exp_smul_mat _
  have hHmT : Continuous fun s ↦ (noDelayHm Ac Bc μ s)ᵀ :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ hHm.matrix_elem j i
  exact integral_matrix_hasDerivAt (continuous_mat_mul hHmT continuous_const) t

private lemma eq_exp_smul_of_hasDerivAt {m : Type*} [Fintype m] [DecidableEq m]
    {K : Matrix m m ℝ} {Y : ℝ → Matrix m m ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hcont : ContinuousOn Y (Set.Icc 0 T)) (h0 : Y 0 = 1)
    (hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt Y (K * Y t) t) :
    ∀ t ∈ Set.Icc 0 T, Y t = exp (t • K) := by
  open scoped Matrix.Norms.L2Operator in
  intro t ht
  ext i j
  let col : ℝ → m → ℝ := fun s r ↦ Y s r j
  have hcol_cont : ContinuousOn col (Set.Icc 0 T) :=
    continuousOn_pi.mpr fun r ↦
      continuousOn_pi.mp (continuousOn_pi.mp hcont r) j
  have hcol_deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt col (K *ᵥ col s) s := by
    intro s hs
    rw [hasDerivAt_pi]
    intro r
    have hij := (hasDerivAt_pi.mp ((hasDerivAt_pi.mp (hderiv s hs)) r)) j
    simpa [col, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hij
  have heq := Matrix.eq_exp_smul_mulVec_of_hasDerivAt_zero (A := K) hT hcol_cont hcol_deriv t ht
  have hcol0 : col 0 = (1 : Matrix m m ℝ)ᵀ j := by
    ext r; simp [col, h0, Matrix.one_apply, eq_comm]
  have hr : col t i = (exp ((t - 0) • K) *ᵥ col 0) i := congr_fun heq i
  rw [sub_zero, hcol0] at hr
  simpa [col, Matrix.mulVec, dotProduct, Matrix.one_apply] using hr

private lemma eq_of_hasDerivAt_eq_on_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f g : ℝ → E} {f' : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (hfc : ContinuousOn f (Set.Icc 0 T)) (hgc : ContinuousOn g (Set.Icc 0 T))
    (h0 : f 0 = g 0) (hint : IntervalIntegrable f' volume 0 T)
    (hfd : ∀ t ∈ Set.Ioo 0 T, HasDerivAt f (f' t) t)
    (hgd : ∀ t ∈ Set.Ioo 0 T, HasDerivAt g (f' t) t) :
    f T = g T := by
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hfc hfd hint
  have hg := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hgc hgd hint
  have hsub : f T - f 0 = g T - g 0 := hf.symm.trans hg
  rw [h0] at hsub
  exact sub_left_inj.mp hsub

/-- Any solution `(A, B, H_q, H_m, Q, M)` to the six-equation non-delay discretization ODE
system on `[0, Ts]` agrees at `Ts` with `(noDelayA, noDelayB, noDelayHq, noDelayHm, noDelayQ,
noDelayM)`. -/
theorem prop1_ode_uniqueness [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιz]
    (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ) (Cc : Matrix ιz ιx ℝ)
    (Dc : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) {μ Ts : ℝ} (hTs : 0 ≤ Ts)
    {A : ℝ → Matrix ιx ιx ℝ} {B : ℝ → Matrix ιx ιu ℝ}
    {Hq Hm Q : ℝ → Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ} {M : ℝ → Matrix (ιx ⊕ ιu) ιz ℝ}
    (hAc : ContinuousOn A (Set.Icc 0 Ts)) (hA0 : A 0 = 1)
    (hAd : ∀ t ∈ Set.Ioo 0 Ts, HasDerivAt A (Ac * A t) t)
    (hBc : ContinuousOn B (Set.Icc 0 Ts)) (hB0 : B 0 = 0)
    (hBd : ∀ t ∈ Set.Ioo 0 Ts, HasDerivAt B (A t * Bc) t)
    (hHqc : ContinuousOn Hq (Set.Icc 0 Ts)) (hHq0 : Hq 0 = 1)
    (hHqd : ∀ t ∈ Set.Ioo 0 Ts, HasDerivAt Hq (noDelayHcq Ac Bc μ * Hq t) t)
    (hHmc : ContinuousOn Hm (Set.Icc 0 Ts)) (hHm0 : Hm 0 = 1)
    (hHmd : ∀ t ∈ Set.Ioo 0 Ts, HasDerivAt Hm (noDelayHcm Ac Bc μ * Hm t) t)
    (hQc : ContinuousOn Q (Set.Icc 0 Ts)) (hQ0 : Q 0 = 0)
    (hQd : ∀ t ∈ Set.Ioo 0 Ts, HasDerivAt Q ((Hq t)ᵀ * noDelayBarQc Cc Dc Qc * Hq t) t)
    (hMc : ContinuousOn M (Set.Icc 0 Ts)) (hM0 : M 0 = 0)
    (hMd : ∀ t ∈ Set.Ioo 0 Ts, HasDerivAt M ((Hm t)ᵀ * noDelayBarMc Cc Dc Qc) t) :
    A Ts = noDelayA Ac Ts ∧ B Ts = noDelayB Ac Bc Ts ∧
      Hq Ts = noDelayHq Ac Bc μ Ts ∧ Hm Ts = noDelayHm Ac Bc μ Ts ∧
      Q Ts = noDelayQ Ac Bc Cc Dc Qc μ Ts ∧ M Ts = noDelayM Ac Bc Cc Dc Qc μ Ts := by
  have hTs_mem : Ts ∈ Set.Icc 0 Ts := Set.right_mem_Icc.mpr hTs
  have hA_eq : ∀ t ∈ Set.Icc 0 Ts, A t = noDelayA Ac t :=
    fun t ht ↦ eq_exp_smul_of_hasDerivAt hTs hAc hA0 hAd t ht
  have hHq_eq : ∀ t ∈ Set.Icc 0 Ts, Hq t = noDelayHq Ac Bc μ t :=
    fun t ht ↦ eq_exp_smul_of_hasDerivAt hTs hHqc hHq0 hHqd t ht
  have hHm_eq : ∀ t ∈ Set.Icc 0 Ts, Hm t = noDelayHm Ac Bc μ t :=
    fun t ht ↦ eq_exp_smul_of_hasDerivAt hTs hHmc hHm0 hHmd t ht
  have hB_eq : B Ts = noDelayB Ac Bc Ts := by
    let _ : NormedAddCommGroup (Matrix ιx ιu ℝ) := Matrix.frobeniusNormedAddCommGroup
    let _ : NormedSpace ℝ (Matrix ιx ιu ℝ) := Matrix.frobeniusNormedSpace
    have hcontB' : Continuous fun t ↦ noDelayA Ac t * Bc :=
      continuous_mat_mul (continuous_exp_smul_mat Ac) continuous_const
    refine eq_of_hasDerivAt_eq_on_Ioo hTs hBc
      (continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_noDelayB Ac Bc t).continuousAt).continuousOn
      (by rw [hB0, noDelayB_zero]) (hcontB'.intervalIntegrable 0 Ts)
      (fun t ht ↦ by rw [← hA_eq t (Set.Ioo_subset_Icc_self ht)]; exact hBd t ht)
      (fun t _ ↦ hasDerivAt_noDelayB Ac Bc t)
  have hQ_eq : Q Ts = noDelayQ Ac Bc Cc Dc Qc μ Ts := by
    let _ : NormedAddCommGroup (Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ) := Matrix.frobeniusNormedAddCommGroup
    let _ : NormedSpace ℝ (Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ) := Matrix.frobeniusNormedSpace
    have hHq_cont : Continuous (noDelayHq Ac Bc μ) := continuous_exp_smul_mat _
    have hHqT_cont : Continuous fun s ↦ (noDelayHq Ac Bc μ s)ᵀ :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ hHq_cont.matrix_elem j i
    have hcontQ' : Continuous fun s ↦
        (noDelayHq Ac Bc μ s)ᵀ * noDelayBarQc Cc Dc Qc * noDelayHq Ac Bc μ s :=
      continuous_mat_mul (continuous_mat_mul hHqT_cont continuous_const) hHq_cont
    refine eq_of_hasDerivAt_eq_on_Ioo hTs hQc
      (continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_noDelayQ Ac Bc Cc Dc Qc μ t).continuousAt).continuousOn
      (by rw [hQ0, noDelayQ_zero]) (hcontQ'.intervalIntegrable 0 Ts)
      (fun t ht ↦ by
        rw [← hHq_eq t (Set.Ioo_subset_Icc_self ht)]
        exact hQd t ht)
      (fun t _ ↦ hasDerivAt_noDelayQ Ac Bc Cc Dc Qc μ t)
  have hM_eq : M Ts = noDelayM Ac Bc Cc Dc Qc μ Ts := by
    let _ : NormedAddCommGroup (Matrix (ιx ⊕ ιu) ιz ℝ) := Matrix.frobeniusNormedAddCommGroup
    let _ : NormedSpace ℝ (Matrix (ιx ⊕ ιu) ιz ℝ) := Matrix.frobeniusNormedSpace
    have hHm_cont : Continuous (noDelayHm Ac Bc μ) := continuous_exp_smul_mat _
    have hHmT_cont : Continuous fun s ↦ (noDelayHm Ac Bc μ s)ᵀ :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ hHm_cont.matrix_elem j i
    have hcontM' : Continuous fun s ↦ (noDelayHm Ac Bc μ s)ᵀ * noDelayBarMc Cc Dc Qc :=
      continuous_mat_mul hHmT_cont continuous_const
    refine eq_of_hasDerivAt_eq_on_Ioo hTs hMc
      (continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_noDelayM Ac Bc Cc Dc Qc μ t).continuousAt).continuousOn
      (by rw [hM0, noDelayM_zero]) (hcontM'.intervalIntegrable 0 Ts)
      (fun t ht ↦ by
        rw [← hHm_eq t (Set.Ioo_subset_Icc_self ht)]
        exact hMd t ht)
      (fun t _ ↦ hasDerivAt_noDelayM Ac Bc Cc Dc Qc μ t)
  exact ⟨hA_eq Ts hTs_mem, hB_eq, hHq_eq Ts hTs_mem, hHm_eq Ts hTs_mem, hQ_eq, hM_eq⟩

private lemma noDelayDiscreteRho_eq_integral [Fintype ιz] (μ : ℝ) (hμ : 0 < μ) (Ts t_k : ℝ)
    (Qc : Matrix ιz ιz ℝ) (zBar_k : ιz → ℝ) :
    noDelayDiscreteRho μ Ts t_k Qc zBar_k =
      (1 / 2 : ℝ) * ∫ t in t_k..(t_k + Ts),
        Real.exp (-μ * t) * dotProduct zBar_k (Qc *ᵥ zBar_k) := by
  have hprim : ∀ t : ℝ, HasDerivAt (fun s ↦ (-Real.exp (-μ * s)) / μ) (Real.exp (-μ * t)) t := by
    intro t
    have hd : HasDerivAt (fun s ↦ -μ * s) (-μ) t := by
      simpa using (hasDerivAt_id t).const_mul (-μ)
    have h1 := ((Real.hasDerivAt_exp (-μ * t)).comp t hd).neg.div_const μ
    have heq : (fun s : ℝ ↦ -Real.exp (-μ * s) / μ) =
        fun x ↦ (-Real.exp ∘ HMul.hMul (-μ)) x / μ := by
      funext s; rfl
    rw [heq]
    convert h1 using 1
    field_simp [hμ.ne']
  have hint : IntervalIntegrable (fun t ↦ Real.exp (-μ * t)) volume t_k (t_k + Ts) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hftc : (∫ t in t_k..(t_k + Ts), Real.exp (-μ * t)) =
      Real.exp (-μ * t_k) * (1 - Real.exp (-μ * Ts)) / μ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hprim t) hint]
    have hexp_split : Real.exp (-μ * (t_k + Ts)) = Real.exp (-μ * t_k) * Real.exp (-μ * Ts) := by
      rw [mul_add, Real.exp_add]
    rw [hexp_split]
    ring
  rw [intervalIntegral.integral_mul_const, hftc, noDelayDiscreteRho]
  ring

private lemma intervalIntegral_dotProduct_mat {m : Type*} [Fintype m]
    (a b : ℝ) (K : ℝ → Matrix m m ℝ) (hK : Continuous K) (v : m → ℝ) :
    dotProduct v ((let _ := Matrix.frobeniusNormedAddCommGroup (m := m) (n := m) (α := ℝ)
      let _ := Matrix.frobeniusNormedSpace (R := ℝ) (m := m) (n := m) (α := ℝ)
      ∫ s in a..b, K s) *ᵥ v) = ∫ s in a..b, dotProduct v (K s *ᵥ v) := by
  let _ : NormedAddCommGroup (Matrix m m ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix m m ℝ) := Matrix.frobeniusNormedSpace
  let L : Matrix m m ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ dotProduct v (M *ᵥ v)
      map_add' := fun M₁ M₂ ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec]
      cont := continuous_finsetSum _ fun i _ ↦ continuous_const.mul
        (continuous_finsetSum _ fun j _ ↦
          (continuous_id.matrix_elem i j).mul continuous_const) }
  exact (L.intervalIntegral_comp_comm (hK.intervalIntegrable a b)).symm

private lemma intervalIntegral_dotProduct_vec {m n : Type*} [Fintype m] [Fintype n]
    (a b : ℝ) (K : ℝ → Matrix m n ℝ) (hK : Continuous K) (w : n → ℝ) (v : m → ℝ) :
    dotProduct ((let _ := Matrix.frobeniusNormedAddCommGroup (m := m) (n := n) (α := ℝ)
      let _ := Matrix.frobeniusNormedSpace (R := ℝ) (m := m) (n := n) (α := ℝ)
      ∫ s in a..b, K s) *ᵥ w) v = ∫ s in a..b, dotProduct (K s *ᵥ w) v := by
  let _ : NormedAddCommGroup (Matrix m n ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix m n ℝ) := Matrix.frobeniusNormedSpace
  let L : Matrix m n ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ dotProduct (M *ᵥ w) v
      map_add' := fun M₁ M₂ ↦ by rw [Matrix.add_mulVec, add_dotProduct]
      map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec]
      cont := continuous_finsetSum _ fun i _ ↦
        (continuous_finsetSum _ fun j _ ↦
          (continuous_id.matrix_elem i j).mul continuous_const).mul continuous_const }
  exact (L.intervalIntegral_comp_comm (hK.intervalIntegrable a b)).symm

/-- Exact continuous-to-discrete equivalence for discounted LQ-OCPs without time delays:
for any $t_0 \in \mathbb{R}$, $T_s > 0$, $N \in \mathbb{N}$, $\mu > 0$, symmetric weight
$Q_c = Q_c^T$, piecewise-constant input $u(t) = u_k$ and reference $\bar z(t) = \bar z_k$ on
$[t_k, t_{k+1})$, and continuous state solution $x$ of $\dot x = A_c x + B_c u_k$:
1. $x(t_k) = x_k$ matches the discrete recurrence $x_{k+1} = A(T_s) x_k + B(T_s) u_k$;
2. the continuous discounted cost $\int_{t_0}^{t_0 + N T_s} l_c(\tilde z(t))\,dt$ equals
   $\sum_{k=0}^{N-1} l_k(x_k, u_k)$ with $Q_k = e^{-\mu t_k} Q(T_s)$ and
   $M_k = e^{-\mu t_k} M(T_s)$. -/
theorem noDelay_discrete_continuous_equivalence [Fintype ιx] [DecidableEq ιx] [Fintype ιu]
    [DecidableEq ιu] [Fintype ιz]
    (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ) (Cc : Matrix ιz ιx ℝ)
    (Dc : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (hQc : Qcᵀ = Qc)
    {μ t₀ Ts : ℝ} (hμ : 0 < μ) (hTs : 0 < Ts) (N : ℕ)
    (x₀ : ιx → ℝ) (u : ℕ → ιu → ℝ) (zBar : ℕ → ιz → ℝ)
    {x : ℝ → ιx → ℝ}
    (hx_cont : ContinuousOn x (Set.Icc t₀ (t₀ + (N : ℝ) * Ts)))
    (hx0 : x t₀ = x₀)
    (hx_deriv : ∀ k < N,
      ∀ t ∈ Set.Ioo (t₀ + (k : ℝ) * Ts) (t₀ + ((k : ℝ) + 1) * Ts),
        HasDerivAt x (Ac *ᵥ x t + Bc *ᵥ u k) t) :
    let A := noDelayA Ac Ts
    let B := noDelayB Ac Bc Ts
    let Q := noDelayQ Ac Bc Cc Dc Qc μ Ts
    let M := noDelayM Ac Bc Cc Dc Qc μ Ts
    let xd := Matrix.controlTrajectory A B x₀ u
    let zTilde : ℝ → ιz → ℝ := fun t ↦
      let k := ⌊(t - t₀) / Ts⌋₊
      (Cc *ᵥ x t + Dc *ᵥ u k) - zBar k
    (∀ k ≤ N, x (t₀ + (k : ℝ) * Ts) = xd k) ∧
      (∫ t in t₀..(t₀ + (N : ℝ) * Ts), noDelayStageCost μ Qc t (zTilde t)) =
        ∑ k ∈ Finset.range N,
          noDelayDiscreteStageCost μ Ts (t₀ + (k : ℝ) * Ts) Q M Qc (xd k) (u k) (zBar k) := by
  intro A B Q M xd zTilde
  let tNode : ℕ → ℝ := fun k ↦ t₀ + (k : ℝ) * Ts
  have hcell_le : ∀ k : ℕ, tNode k ≤ tNode (k + 1) := fun k ↦ by
    dsimp [tNode]; push_cast; linarith [hTs.le]
  have hx_node : ∀ k ≤ N, x (tNode k) = xd k := by
    intro k hk
    induction k with
    | zero => simpa [tNode, xd, Matrix.controlTrajectory_zero] using hx0
    | succ k ih =>
      have hkN : k < N := hk
      have hk_mem := tNode_mem_Icc (t₀ := t₀) hTs hkN.le
      have hk1_mem := tNode_mem_Icc (t₀ := t₀) hTs hk
      have hx_sub := Dynamics.eq_zohStateMat_mulVec_add_zohInputMat_of_hasDerivAt
        (hcell_le k) (hx_cont.mono (Set.Icc_subset_Icc hk_mem.1 hk1_mem.2))
        (by simpa [tNode] using hx_deriv k hkN)
      have hdiff : tNode (k + 1) - tNode k = Ts := by
        dsimp [tNode]; push_cast; ring
      rw [hdiff, ih (Nat.le_of_succ_le hk)] at hx_sub
      simpa [xd, Matrix.controlTrajectory_succ, A, B, noDelayA_def, noDelayB_def] using hx_sub
  refine ⟨hx_node, ?_⟩
  have hstage_eq : ∀ k < N,
      (∫ t in (tNode k)..(tNode (k + 1)), noDelayStageCost μ Qc t (zTilde t)) =
        noDelayDiscreteStageCost μ Ts (tNode k) Q M Qc (xd k) (u k) (zBar k) := by
    intro k hk
    have hk_mem := tNode_mem_Icc (t₀ := t₀) hTs hk.le
    have hk1_mem := tNode_mem_Icc (t₀ := t₀) hTs hk
    have hx_on := Dynamics.eq_zohStateMat_mulVec_add_zohInputMat_on_Icc_of_hasDerivAt
      (hcell_le k) (hx_cont.mono (Set.Icc_subset_Icc hk_mem.1 hk1_mem.2))
      (by simpa [tNode] using hx_deriv k hk)
    let xuk : (ιx ⊕ ιu) → ℝ := Sum.elim (xd k) (u k)
    have hz_eval : ∀ s ∈ Set.Ioo (0 : ℝ) Ts,
        zTilde (tNode k + s) =
          (Matrix.fromCols Cc Dc *ᵥ (noDelayGamma Ac Bc s *ᵥ xuk)) - zBar k := by
      intro s hs
      have hfloor : ⌊(tNode k + s - t₀) / Ts⌋₊ = k := by
        have hval : (tNode k + s - t₀) / Ts = (k : ℝ) + s / Ts := by
          dsimp [tNode]; field_simp [hTs.ne']; ring
        rw [hval]
        refine (Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg k)
          (div_nonneg hs.1.le hTs.le))).mpr ⟨?_, ?_⟩
        · linarith [div_nonneg hs.1.le hTs.le]
        · linarith [(div_lt_one hTs).mpr hs.2]
      have ht_mem : tNode k + s ∈ Set.Icc (tNode k) (tNode (k + 1)) := by
        dsimp [tNode]; push_cast; constructor <;> linarith [hs.1, hs.2]
      have hxs := hx_on (tNode k + s) ht_mem
      rw [add_sub_cancel_left, hx_node k hk.le] at hxs
      dsimp only [zTilde]
      rw [hfloor, hxs, noDelayGamma_eq_fromBlocks, fromBlocks_mulVec_sumElim, Matrix.one_mulVec,
        Matrix.fromCols_mulVec_sumElim, Matrix.zero_mulVec, zero_add, noDelayA_def, noDelayB_def]
    have hshift : (∫ t in (tNode k)..(tNode (k + 1)), noDelayStageCost μ Qc t (zTilde t)) =
        ∫ s in (0 : ℝ)..Ts, noDelayStageCost μ Qc (tNode k + s) (zTilde (tNode k + s)) := by
      have h1 : tNode (k + 1) = Ts + tNode k := by dsimp [tNode]; push_cast; ring
      have h2 : tNode k = 0 + tNode k := (zero_add _).symm
      have hc := intervalIntegral.integral_comp_add_right
        (fun t ↦ noDelayStageCost μ Qc t (zTilde t)) (tNode k) (a := 0) (b := Ts)
      rw [← h2, ← h1] at hc
      rw [← hc]
      exact intervalIntegral.integral_congr fun s _ ↦ by rw [add_comm]
    let f_cont : ℝ → ℝ := fun s ↦
      noDelayStageCost μ Qc (tNode k + s)
        ((Matrix.fromCols Cc Dc *ᵥ (noDelayGamma Ac Bc s *ᵥ xuk)) - zBar k)
    have hcont : Continuous f_cont := by
      have hG : Continuous (noDelayGamma Ac Bc) := continuous_exp_smul_mat _
      have hz : Continuous fun s ↦
          (Matrix.fromCols Cc Dc *ᵥ (noDelayGamma Ac Bc s *ᵥ xuk)) - zBar k :=
        (continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
          continuous_const.mul (continuous_finsetSum _ fun l _ ↦
            (hG.matrix_elem j l).mul continuous_const)).sub continuous_const
      refine (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.add continuous_id)))).mul ?_
      refine continuous_finsetSum _ fun i _ ↦ ?_
      exact ((continuous_apply i).comp hz).mul
        (continuous_finsetSum _ fun j _ ↦ continuous_const.mul ((continuous_apply j).comp hz))
    have hae : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 Ts),
        noDelayStageCost μ Qc (tNode k + s) (zTilde (tNode k + s)) = f_cont s := by
      have hnull : volume ({Ts} : Set ℝ) = 0 := measure_singleton Ts
      have hmem : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 Ts), s ∈ Set.Ioo (0 : ℝ) Ts := by
        rw [MeasureTheory.ae_iff, Measure.restrict_apply' measurableSet_Ioc]
        refine measure_mono_null (fun s hs ↦ ?_) hnull
        obtain ⟨hs3, hs1, hs2⟩ := hs
        simp only [Set.mem_Ioo, not_and, not_lt] at hs3
        exact Set.mem_singleton_iff.mpr (le_antisymm hs2 (hs3 hs1))
      filter_upwards [hmem] with s hs
      dsimp only [f_cont]
      rw [hz_eval s hs]
    have hcongr : (∫ s in (0 : ℝ)..Ts, noDelayStageCost μ Qc (tNode k + s) (zTilde (tNode k + s))) =
        ∫ s in (0 : ℝ)..Ts, f_cont s := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le hTs.le]
      exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mp hae
    let termQ : ℝ → ℝ := fun s ↦
      (1 / 2 : ℝ) * Real.exp (-μ * tNode k) *
        dotProduct xuk (((noDelayHq Ac Bc μ s)ᵀ * noDelayBarQc Cc Dc Qc *
          noDelayHq Ac Bc μ s) *ᵥ xuk)
    let termM : ℝ → ℝ := fun s ↦
      Real.exp (-μ * tNode k) *
        dotProduct (((noDelayHm Ac Bc μ s)ᵀ * noDelayBarMc Cc Dc Qc) *ᵥ zBar k) xuk
    let termC : ℝ → ℝ := fun s ↦
      (1 / 2 : ℝ) * Real.exp (-μ * (tNode k + s)) * dotProduct (zBar k) (Qc *ᵥ zBar k)
    have hf_split : ∀ s : ℝ, f_cont s = termQ s + termM s + termC s := by
      intro s
      set w := Matrix.fromCols Cc Dc *ᵥ (noDelayGamma Ac Bc s *ᵥ xuk)
      have hsym : dotProduct (zBar k) (Qc *ᵥ w) = dotProduct w (Qc *ᵥ zBar k) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQc, dotProduct_comm]
      have hquad : dotProduct (w - zBar k) (Qc *ᵥ (w - zBar k)) =
          dotProduct w (Qc *ᵥ w) - 2 * dotProduct w (Qc *ᵥ zBar k) +
            dotProduct (zBar k) (Qc *ᵥ zBar k) := by
        rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hsym]; ring
      have hq_id : dotProduct xuk (((noDelayHq Ac Bc μ s)ᵀ * noDelayBarQc Cc Dc Qc *
            noDelayHq Ac Bc μ s) *ᵥ xuk) =
          Real.exp (-μ * s) * dotProduct w (Qc *ᵥ w) := by
        simp only [noDelayHq_eq_smul_gamma, Matrix.transpose_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        have hdot : dotProduct xuk (((noDelayGamma Ac Bc s)ᵀ * noDelayBarQc Cc Dc Qc *
              noDelayGamma Ac Bc s) *ᵥ xuk) = dotProduct w (Qc *ᵥ w) := by
          rw [noDelayBarQc_eq]
          simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
            Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        rw [hdot, ← mul_assoc, ← Real.exp_add]
        congr 2; ring
      have hm_id : dotProduct (((noDelayHm Ac Bc μ s)ᵀ * noDelayBarMc Cc Dc Qc) *ᵥ zBar k) xuk =
          -Real.exp (-μ * s) * dotProduct w (Qc *ᵥ zBar k) := by
        rw [noDelayHm_eq_smul_gamma, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mulVec,
          smul_dotProduct, smul_eq_mul, noDelayBarMc_def, Matrix.neg_mul, Matrix.mul_neg,
          Matrix.neg_mulVec, neg_dotProduct, ← Matrix.mul_assoc, ← Matrix.transpose_mul,
          ← Matrix.mulVec_mulVec, dotProduct_comm _ xuk, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
        change Real.exp (-μ * s) * -(w ⬝ᵥ (Qc *ᵥ zBar k)) = _
        ring
      have hexp_add : Real.exp (-μ * (tNode k + s)) =
          Real.exp (-μ * tNode k) * Real.exp (-μ * s) := by
        rw [mul_add, Real.exp_add]
      dsimp only [f_cont, noDelayStageCost, termQ, termM, termC]
      rw [hquad, hq_id, hm_id, hexp_add]
      ring
    have hcontHq : Continuous (noDelayHq Ac Bc μ) := continuous_exp_smul_mat _
    have hcontHq_mat : Continuous fun s ↦
        (noDelayHq Ac Bc μ s)ᵀ * noDelayBarQc Cc Dc Qc * noDelayHq Ac Bc μ s := by
      have hT : Continuous fun s ↦ (noDelayHq Ac Bc μ s)ᵀ :=
        continuous_pi fun i ↦ continuous_pi fun j ↦ hcontHq.matrix_elem j i
      exact continuous_mat_mul (continuous_mat_mul hT continuous_const) hcontHq
    have hcontHm : Continuous (noDelayHm Ac Bc μ) := continuous_exp_smul_mat _
    have hcontHm_mat : Continuous fun s ↦
        (noDelayHm Ac Bc μ s)ᵀ * noDelayBarMc Cc Dc Qc := by
      have hT : Continuous fun s ↦ (noDelayHm Ac Bc μ s)ᵀ :=
        continuous_pi fun i ↦ continuous_pi fun j ↦ hcontHm.matrix_elem j i
      exact continuous_mat_mul hT continuous_const
    have hintQ : IntervalIntegrable termQ volume 0 Ts :=
      (continuous_const.mul (continuous_finsetSum _ fun i _ ↦ continuous_const.mul
        (continuous_finsetSum _ fun j _ ↦
          (hcontHq_mat.matrix_elem i j).mul continuous_const))).intervalIntegrable 0 Ts
    have hintM : IntervalIntegrable termM volume 0 Ts :=
      (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
        (continuous_finsetSum _ fun j _ ↦
          (hcontHm_mat.matrix_elem i j).mul continuous_const).mul
          continuous_const)).intervalIntegrable 0 Ts
    have hintC : IntervalIntegrable termC volume 0 Ts :=
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.add continuous_id)))).mul
        continuous_const).intervalIntegrable 0 Ts
    have hsum_int : (∫ s in (0 : ℝ)..Ts, f_cont s) =
        (∫ s in (0 : ℝ)..Ts, termQ s) + (∫ s in (0 : ℝ)..Ts, termM s) +
          (∫ s in (0 : ℝ)..Ts, termC s) := by
      rw [intervalIntegral.integral_congr (fun s _ ↦ hf_split s),
        intervalIntegral.integral_add (hintQ.add hintM) hintC,
        intervalIntegral.integral_add hintQ hintM]
    have hQ_int : (∫ s in (0 : ℝ)..Ts, termQ s) =
        (1 / 2 : ℝ) * dotProduct xuk (noDelayDiscreteQ μ (tNode k) Q *ᵥ xuk) := by
      simp only [termQ, intervalIntegral.integral_const_mul]
      rw [← intervalIntegral_dotProduct_mat 0 Ts _ hcontHq_mat xuk]
      change (1 / 2 : ℝ) * Real.exp (-μ * tNode k) *
          dotProduct xuk (noDelayQ Ac Bc Cc Dc Qc μ Ts *ᵥ xuk) = _
      rw [noDelayDiscreteQ, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      ring
    have hM_int : (∫ s in (0 : ℝ)..Ts, termM s) =
        dotProduct (noDelayDiscreteM μ (tNode k) M *ᵥ zBar k) xuk := by
      simp only [termM, intervalIntegral.integral_const_mul]
      rw [← intervalIntegral_dotProduct_vec 0 Ts _ hcontHm_mat (zBar k) xuk]
      change Real.exp (-μ * tNode k) *
          dotProduct (noDelayM Ac Bc Cc Dc Qc μ Ts *ᵥ zBar k) xuk = _
      rw [noDelayDiscreteM, Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul]
    have hC_int : (∫ s in (0 : ℝ)..Ts, termC s) =
        noDelayDiscreteRho μ Ts (tNode k) Qc (zBar k) := by
      rw [noDelayDiscreteRho_eq_integral μ hμ Ts (tNode k) Qc (zBar k)]
      have hc := intervalIntegral.integral_comp_add_right
        (fun t ↦ Real.exp (-μ * t) * dotProduct (zBar k) (Qc *ᵥ zBar k)) (tNode k)
        (a := 0) (b := Ts)
      simp only [zero_add, add_comm Ts (tNode k)] at hc
      have htermC : (∫ s in (0 : ℝ)..Ts, termC s) =
          (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..Ts,
            Real.exp (-μ * (s + tNode k)) * dotProduct (zBar k) (Qc *ᵥ zBar k) := by
        simp only [termC, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ ↦ by rw [add_comm s (tNode k)]; ring
      rw [htermC, ← hc]
    rw [hshift, hcongr, hsum_int, hQ_int, hM_int, hC_int, noDelayDiscreteStageCost_def]
  have hint_cell : ∀ k < N, IntervalIntegrable
      (fun t ↦ noDelayStageCost μ Qc t (zTilde t)) volume (tNode k) (tNode (k + 1)) := by
    intro k hk
    have hk_mem := tNode_mem_Icc (t₀ := t₀) hTs hk.le
    have hk1_mem := tNode_mem_Icc (t₀ := t₀) hTs hk
    have hx_on := Dynamics.eq_zohStateMat_mulVec_add_zohInputMat_on_Icc_of_hasDerivAt
      (hcell_le k) (hx_cont.mono (Set.Icc_subset_Icc hk_mem.1 hk1_mem.2))
      (by simpa [tNode] using hx_deriv k hk)
    let xuk : (ιx ⊕ ιu) → ℝ := Sum.elim (xd k) (u k)
    let g_cont : ℝ → ℝ := fun t ↦
      noDelayStageCost μ Qc t
        ((Matrix.fromCols Cc Dc *ᵥ (noDelayGamma Ac Bc (t - tNode k) *ᵥ xuk)) - zBar k)
    have hg_cont : Continuous g_cont := by
      have hG : Continuous fun t ↦ noDelayGamma Ac Bc (t - tNode k) :=
        (continuous_exp_smul_mat _).comp (continuous_id.sub continuous_const)
      have hz : Continuous fun t ↦
          (Matrix.fromCols Cc Dc *ᵥ (noDelayGamma Ac Bc (t - tNode k) *ᵥ xuk)) - zBar k :=
        (continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
          continuous_const.mul (continuous_finsetSum _ fun l _ ↦
            (hG.matrix_elem j l).mul continuous_const)).sub continuous_const
      refine (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).mul ?_
      refine continuous_finsetSum _ fun i _ ↦ ?_
      exact ((continuous_apply i).comp hz).mul
        (continuous_finsetSum _ fun j _ ↦ continuous_const.mul ((continuous_apply j).comp hz))
    refine (hg_cont.intervalIntegrable (tNode k) (tNode (k + 1))).congr_ae ?_
    have hnull : volume ({tNode (k + 1)} : Set ℝ) = 0 := measure_singleton _
    have hmem : ∀ᵐ t ∂volume.restrict (Set.Ioc (tNode k) (tNode (k + 1))),
        t ∈ Set.Ioo (tNode k) (tNode (k + 1)) := by
      rw [MeasureTheory.ae_iff, Measure.restrict_apply' measurableSet_Ioc]
      refine measure_mono_null (fun t ht ↦ ?_) hnull
      obtain ⟨ht3, ht1, ht2⟩ := ht
      simp only [Set.mem_Ioo, not_and, not_lt] at ht3
      exact Set.mem_singleton_iff.mpr (le_antisymm ht2 (ht3 ht1))
    rw [Set.uIoc_of_le (hcell_le k)]
    filter_upwards [hmem] with t ht
    have ht_diff : t - tNode k ∈ Set.Ioo (0 : ℝ) Ts := by
      constructor
      · linarith [ht.1]
      · have := ht.2; dsimp [tNode] at this; push_cast at this; linarith
    have hfloor : ⌊(t - t₀) / Ts⌋₊ = k := by
      have hval : (t - t₀) / Ts = (k : ℝ) + (t - tNode k) / Ts := by
        dsimp [tNode]; field_simp [hTs.ne']; ring
      rw [hval]
      refine (Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg k)
        (div_nonneg ht_diff.1.le hTs.le))).mpr ⟨?_, ?_⟩
      · linarith [div_nonneg ht_diff.1.le hTs.le]
      · linarith [(div_lt_one hTs).mpr ht_diff.2]
    have hxt := hx_on t (Set.Ioo_subset_Icc_self ht)
    rw [hx_node k hk.le] at hxt
    dsimp only [g_cont, zTilde]
    rw [hfloor, hxt, noDelayGamma_eq_fromBlocks, fromBlocks_mulVec_sumElim, Matrix.one_mulVec,
      Matrix.fromCols_mulVec_sumElim, Matrix.zero_mulVec, zero_add, noDelayA_def, noDelayB_def]
  have hadj := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun t ↦ noDelayStageCost μ Qc t (zTilde t))
    (a := tNode) (fun k hk ↦ hint_cell k hk)
  have ht0 : tNode 0 = t₀ := by simp [tNode]
  have htN : tNode N = t₀ + (N : ℝ) * Ts := by simp [tNode]
  rw [ht0, htN] at hadj
  rw [← hadj]
  exact Finset.sum_congr rfl fun k hk ↦ hstage_eq k (Finset.mem_range.mp hk)

end Proposition1

end Papers.arxiv_2407_18769
