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

public import Papers.arxiv_2407_18769.TimeDelay
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour

import Mathlib.Tactic.Module

/-!
# Fixed-Time-Step Runge–Kutta Discretization Method

Formalization of the fixed-time-step Runge–Kutta ordinary differential equation discretization
method (Section 3.1) of Zhanhao Zhang, Steen Hørsholt, and John Bagterp Jørgensen, *Numerical
Discretization Methods for the Discounted Linear Quadratic Control Problem* (`arXiv:2407.18769v1`),
proved under standard Lean axioms:
1. Stage-variable and step-variable matrix coefficients (`rkExplicitLinearStages`,
   `rkThetaStages`, `rkLambda`, `rkTheta`, `rkTildeB1c`, `rkTildeB2c`, `rkTildeMc`, `rkTildeQc`)
   for an arbitrary `s`-stage `ButcherTableau s`.
2. Autonomous Proposition 2 vector field `prop2OdeField` on the eight-matrix carrier
   `OdeDiscretizationIterate`, algebraic one-step map `alg1Step`, initial value `alg1Init`,
   reduction theorem `alg1_stageSolution_and_stageOut_eq` from coupled Runge–Kutta stages to
   constant-coefficient matrix updates, unconditional agreement `alg1_explicitRollout_eq` with
   `ButcherTableau.explicitRollout` for explicit tableaus, classical four-stage explicit
   Runge–Kutta bridge (`classicRK4Tableau`, `classicRK4Tableau_explicitStep_eq_rk4Step`), and
   closed-form `k`-step power-sum formulas (`alg1_iter_closed_form`).

## Main declarations

- `rkExplicitLinearStages`, `isStageSolution_rkExplicitLinearStages`, `rkThetaStages`,
  `rkLambda`, `rkTheta`, `rkTildeB1c`, `rkTildeB2c`, `rkTildeMc`, `rkTildeQc`: Runge–Kutta stage
  and step coefficient matrices.
- `OdeDiscretizationIterate`, `prop2OdeField`, `alg1Stages`, `alg1Step`, `alg1Init`,
  `alg1DiscretizeWithStages`, `alg1Discretize`: fixed-time-step ODE discretization operator and
  `N`-step rollout.
- `alg1_stageSolution_and_stageOut_eq`, `alg1_explicitRollout_eq`, `alg1_iter_closed_form`:
  coupled Runge–Kutta stage reduction, explicit rollout equivalence, and `k`-step closed forms.
- `classicRK4Tableau`, `classicRK4Tableau_isExplicit`,
  `classicRK4Tableau_explicitStep_eq_rk4Step`,
  `classicRK4Tableau_explicitRollout_eq_rk4Trajectory`: classical RK4 Butcher tableau bridge.

## Source correspondence

- `tex/NumericalMethodsZHAZ.tex`:
  - Section 3.1:
    `rkExplicitLinearStages`, `isStageSolution_rkExplicitLinearStages`, `rkThetaStages`,
    `rkLambda`, `rkTheta`, `rkTildeB1c`, `rkTildeB2c`, `rkTildeMc`, `rkTildeQc`,
    `OdeDiscretizationIterate`, `prop2OdeField`, `alg1Stages`, `alg1Step`, `alg1Init`,
    `alg1DiscretizeWithStages`, `alg1Discretize`, `alg1_stageSolution_and_stageOut_eq`,
    `alg1_explicitRollout_eq`, `classicRK4Tableau`, `classicRK4Tableau_isExplicit`,
    `classicRK4Tableau_explicitStep_eq_rk4Step`, `alg1_iter_closed_form`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2407_18769

/-! ### 1. Runge–Kutta Stage and Step Matrix Coefficients -/

section RKMatrixCoefficients

variable {s : ℕ} {m ιx ιu ιz : Type*}

/-- Componentwise stage equation characterization for a homogeneous left-multiplication matrix ODE
`X ↦ K * X` starting from the identity matrix `1`. -/
theorem isStageSolution_linearMat_iff [Fintype m] [DecidableEq m] (T : ButcherTableau s)
    (K : Matrix m m ℝ) (δt : ℝ) (Λ_stages : Fin s → Matrix m m ℝ) :
    T.IsStageSolution (fun X : Matrix m m ℝ ↦ K * X) δt 1 Λ_stages ↔
      ∀ i : Fin s, 1 + δt • ∑ j : Fin s, T.matrix i j • (K * Λ_stages j) = Λ_stages i :=
  T.isStageSolution_iff_forall

/-- Recursive stage-variable coefficient matrices of `T` for the linear matrix differential
equation `X' = K * X` with unit initial value `1` and step size `δt`. -/
noncomputable def rkExplicitLinearStages (T : ButcherTableau s) [Fintype m] [DecidableEq m]
    (K : Matrix m m ℝ) (δt : ℝ) : Fin s → Matrix m m ℝ :=
  T.explicitStages (fun X ↦ K * X) δt 1

/-- Definitional unfolding of `rkExplicitLinearStages`. -/
lemma rkExplicitLinearStages_def (T : ButcherTableau s) [Fintype m] [DecidableEq m]
    (K : Matrix m m ℝ) (δt : ℝ) :
    rkExplicitLinearStages T K δt = T.explicitStages (fun X ↦ K * X) δt 1 := by
  rfl

/-- Stagewise evaluation of `rkExplicitLinearStages`. -/
@[simp, grind =]
lemma rkExplicitLinearStages_apply (T : ButcherTableau s) [Fintype m] [DecidableEq m]
    (K : Matrix m m ℝ) (δt : ℝ) (i : Fin s) :
    rkExplicitLinearStages T K δt i = T.explicitStages (fun X ↦ K * X) δt 1 i := by
  rfl

/-- For every explicit Butcher tableau `T`, `rkExplicitLinearStages T K δt` solves the linear
stage equation `T.IsStageSolution (fun X ↦ K * X) δt 1` unconditionally for all `K` and `δt`. -/
theorem isStageSolution_rkExplicitLinearStages {T : ButcherTableau s} (hT : T.IsExplicit)
    [Fintype m] [DecidableEq m] (K : Matrix m m ℝ) (δt : ℝ) :
    T.IsStageSolution (fun X ↦ K * X) δt 1 (rkExplicitLinearStages T K δt) :=
  T.isStageSolution_explicitStages hT (fun X ↦ K * X) δt 1

/-- Uniqueness of linear matrix stage coefficients for an explicit Butcher tableau `T`. -/
theorem eq_rkExplicitLinearStages_of_isStageSolution {T : ButcherTableau s} (hT : T.IsExplicit)
    [Fintype m] [DecidableEq m] {K : Matrix m m ℝ} {δt : ℝ}
    {Λ_stages : Fin s → Matrix m m ℝ}
    (hΛ : T.IsStageSolution (fun X ↦ K * X) δt 1 Λ_stages) :
    Λ_stages = rkExplicitLinearStages T K δt :=
  T.eq_explicitStages_of_isStageSolution hT hΛ

/-- Stage input-gain coefficient `Θ_i = ∑ j, a_{i,j} • Λ_j` associated with a stage family
`Λ_stages` and Butcher tableau `T`. -/
def rkThetaStages (T : ButcherTableau s) (Λ_stages : Fin s → Matrix m m ℝ) (i : Fin s) :
    Matrix m m ℝ :=
  ∑ j : Fin s, T.matrix i j • Λ_stages j

/-- Definitional unfolding of `rkThetaStages`. -/
lemma rkThetaStages_def (T : ButcherTableau s) (Λ_stages : Fin s → Matrix m m ℝ) :
    rkThetaStages T Λ_stages = fun i ↦ ∑ j : Fin s, T.matrix i j • Λ_stages j := by
  rfl

/-- Stagewise formula for `rkThetaStages`. -/
@[simp, grind =]
lemma rkThetaStages_apply (T : ButcherTableau s) (Λ_stages : Fin s → Matrix m m ℝ) (i : Fin s) :
    rkThetaStages T Λ_stages i = ∑ j : Fin s, T.matrix i j • Λ_stages j := by
  rfl

/-- One-step transition multiplier `I + δt • ∑ i, b_i • (K * Λ_i)` of a Runge–Kutta tableau `T`
applied to `X' = K * X`. -/
def rkLambda (T : ButcherTableau s) [Fintype m] [DecidableEq m] (K : Matrix m m ℝ) (δt : ℝ)
    (Λ_stages : Fin s → Matrix m m ℝ) : Matrix m m ℝ :=
  1 + δt • ∑ i : Fin s, T.weights i • (K * Λ_stages i)

/-- Definitional unfolding of `rkLambda`. -/
lemma rkLambda_def (T : ButcherTableau s) [Fintype m] [DecidableEq m] (K : Matrix m m ℝ)
    (δt : ℝ) (Λ_stages : Fin s → Matrix m m ℝ) :
    rkLambda T K δt Λ_stages = 1 + δt • ∑ i : Fin s, T.weights i • (K * Λ_stages i) := by
  rfl

/-- One-step quadrature weight matrix `Θ = ∑ i, b_i • Λ_i` of a Runge–Kutta tableau `T`. -/
def rkTheta (T : ButcherTableau s) (Λ_stages : Fin s → Matrix m m ℝ) : Matrix m m ℝ :=
  ∑ i : Fin s, T.weights i • Λ_stages i

/-- Definitional unfolding of `rkTheta`. -/
lemma rkTheta_def (T : ButcherTableau s) (Λ_stages : Fin s → Matrix m m ℝ) :
    rkTheta T Λ_stages = ∑ i : Fin s, T.weights i • Λ_stages i := by
  rfl

/-- Step-scaled primary input matrix `B̃_{1c} = δt • B_{1c}`. -/
def rkTildeB1c (δt : ℝ) (B1c : Matrix ιx ιu ℝ) : Matrix ιx ιu ℝ :=
  δt • B1c

/-- Definitional unfolding of `rkTildeB1c`. -/
lemma rkTildeB1c_def (δt : ℝ) (B1c : Matrix ιx ιu ℝ) :
    rkTildeB1c δt B1c = δt • B1c := by
  rfl

/-- Step-scaled fractional-delay input matrix `B̃_{2c} = δt • B̄_{2c}`. -/
def rkTildeB2c [Fintype ιx] (δt : ℝ) (V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) :
    Matrix ιx ιu ℝ :=
  δt • tdBarB2c V B1c B2c

/-- Definitional unfolding of `rkTildeB2c`. -/
lemma rkTildeB2c_def [Fintype ιx] (δt : ℝ) (V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) :
    rkTildeB2c δt V B1c B2c = δt • tdBarB2c V B1c B2c := by
  rfl

/-- Step-scaled linear cost coefficient `M̃_c = δt • ∑ i, b_i • (Ω_{m,i}ᵀ * E₁ᵀ * M̄_c)`. -/
def rkTildeMc [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu] (T : ButcherTableau s)
    (δt : ℝ)
    (Ωm_stages : Fin s → Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ)
    (barMc : Matrix (ιx ⊕ ιu) ιz ℝ) : Matrix ((ιx ⊕ ιu) × Fin 3) ιz ℝ :=
  δt • ∑ i : Fin s, T.weights i • ((Ωm_stages i)ᵀ * (tdE1 (ιx ⊕ ιu))ᵀ * barMc)

/-- Definitional unfolding of `rkTildeMc`. -/
lemma rkTildeMc_def [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (T : ButcherTableau s) (δt : ℝ)
    (Ωm_stages : Fin s → Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ)
    (barMc : Matrix (ιx ⊕ ιu) ιz ℝ) :
    rkTildeMc T δt Ωm_stages barMc =
      δt • ∑ i : Fin s, T.weights i • ((Ωm_stages i)ᵀ * (tdE1 (ιx ⊕ ιu))ᵀ * barMc) := by
  rfl

/-- Step-scaled quadratic cost coefficient
`Q̃_c = δt • ∑ i, b_i • (Ω_{q,i}ᵀ * E₁ᵀ * Q̄_c * E₁ * Ω_{q,i})`. -/
def rkTildeQc [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu] (T : ButcherTableau s)
    (δt : ℝ)
    (Ωq_stages : Fin s → Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ)
    (barQc : Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ) :
    Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ :=
  δt • ∑ i : Fin s,
    T.weights i • ((Ωq_stages i)ᵀ * (tdE1 (ιx ⊕ ιu))ᵀ * barQc * tdE1 (ιx ⊕ ιu) * Ωq_stages i)

/-- Definitional unfolding of `rkTildeQc`. -/
lemma rkTildeQc_def [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (T : ButcherTableau s) (δt : ℝ)
    (Ωq_stages : Fin s → Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ)
    (barQc : Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ) :
    rkTildeQc T δt Ωq_stages barQc =
      δt • ∑ i : Fin s, T.weights i •
        ((Ωq_stages i)ᵀ * (tdE1 (ιx ⊕ ιu))ᵀ * barQc * tdE1 (ιx ⊕ ιu) * Ωq_stages i) := by
  rfl

end RKMatrixCoefficients

/-! ### 2. Eight-Matrix ODE Carrier, Fixed-Step Runge–Kutta Rollout, and Closed Forms -/

section FixedStepODEMethod

variable {s : ℕ} {ιx ιu ιz : Type*}

/-- Eight-matrix iterate `(A, B₁, A_v, B₂, H_q, H_m, M, Q)` for numerical integration of the
time-delay discounted LQ discretization differential equations. -/
@[ext]
structure OdeDiscretizationIterate (ιx ιu ιz : Type*) where
  /-- State-transition matrix iterate `A_k`. -/
  matA : Matrix ιx ιx ℝ
  /-- Primary input matrix iterate `B_{1,k}`. -/
  matB1 : Matrix ιx ιu ℝ
  /-- Fractional-delay transition matrix iterate `A_{v,k}`. -/
  matAv : Matrix ιx ιx ℝ
  /-- Fractional-delay input matrix iterate `B_{2,k}`. -/
  matB2 : Matrix ιx ιu ℝ
  /-- Half-rate discounted three-block transition iterate `H_{q,k}`. -/
  matHq : Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ
  /-- Full-rate discounted three-block transition iterate `H_{m,k}`. -/
  matHm : Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ
  /-- Cross weight matrix iterate `M_k`. -/
  matM : Matrix (ιx ⊕ ιu) ιz ℝ
  /-- Quadratic weight matrix iterate `Q_k`. -/
  matQ : Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ

namespace OdeDiscretizationIterate

/-- Componentwise zero matrix tuple on `OdeDiscretizationIterate`. -/
instance instZero : Zero (OdeDiscretizationIterate ιx ιu ιz) where
  zero := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Componentwise addition of `OdeDiscretizationIterate` matrix tuples. -/
instance instAdd : Add (OdeDiscretizationIterate ιx ιu ιz) where
  add x y := ⟨x.matA + y.matA, x.matB1 + y.matB1, x.matAv + y.matAv, x.matB2 + y.matB2,
    x.matHq + y.matHq, x.matHm + y.matHm, x.matM + y.matM, x.matQ + y.matQ⟩

/-- Componentwise negation of `OdeDiscretizationIterate` matrix tuples. -/
instance instNeg : Neg (OdeDiscretizationIterate ιx ιu ιz) where
  neg x := ⟨-x.matA, -x.matB1, -x.matAv, -x.matB2, -x.matHq, -x.matHm, -x.matM, -x.matQ⟩

/-- Componentwise subtraction of `OdeDiscretizationIterate` matrix tuples. -/
instance instSub : Sub (OdeDiscretizationIterate ιx ιu ιz) where
  sub x y := ⟨x.matA - y.matA, x.matB1 - y.matB1, x.matAv - y.matAv, x.matB2 - y.matB2,
    x.matHq - y.matHq, x.matHm - y.matHm, x.matM - y.matM, x.matQ - y.matQ⟩

/-- Componentwise scalar action on `OdeDiscretizationIterate` matrix tuples. -/
instance instSMul {R : Type*} [SMul R ℝ] : SMul R (OdeDiscretizationIterate ιx ιu ιz) where
  smul c x := ⟨c • x.matA, c • x.matB1, c • x.matAv, c • x.matB2,
    c • x.matHq, c • x.matHm, c • x.matM, c • x.matQ⟩

@[simp] private lemma zero_matA : (0 : OdeDiscretizationIterate ιx ιu ιz).matA = 0 := by rfl
@[simp] private lemma zero_matB1 : (0 : OdeDiscretizationIterate ιx ιu ιz).matB1 = 0 := by rfl
@[simp] private lemma zero_matAv : (0 : OdeDiscretizationIterate ιx ιu ιz).matAv = 0 := by rfl
@[simp] private lemma zero_matB2 : (0 : OdeDiscretizationIterate ιx ιu ιz).matB2 = 0 := by rfl
@[simp] private lemma zero_matHq : (0 : OdeDiscretizationIterate ιx ιu ιz).matHq = 0 := by rfl
@[simp] private lemma zero_matHm : (0 : OdeDiscretizationIterate ιx ιu ιz).matHm = 0 := by rfl
@[simp] private lemma zero_matM : (0 : OdeDiscretizationIterate ιx ιu ιz).matM = 0 := by rfl
@[simp] private lemma zero_matQ : (0 : OdeDiscretizationIterate ιx ιu ιz).matQ = 0 := by rfl

@[simp] private lemma add_matA (x y : OdeDiscretizationIterate ιx ιu ιz) :
    (x + y).matA = x.matA + y.matA := by rfl
@[simp] private lemma add_matB1 (x y : OdeDiscretizationIterate ιx ιu ιz) :
    (x + y).matB1 = x.matB1 + y.matB1 := by rfl
@[simp] private lemma add_matAv (x y : OdeDiscretizationIterate ιx ιu ιz) :
    (x + y).matAv = x.matAv + y.matAv := by rfl
@[simp] private lemma add_matB2 (x y : OdeDiscretizationIterate ιx ιu ιz) :
    (x + y).matB2 = x.matB2 + y.matB2 := by rfl
@[simp] private lemma add_matHq (x y : OdeDiscretizationIterate ιx ιu ιz) :
    (x + y).matHq = x.matHq + y.matHq := by rfl
@[simp] private lemma add_matHm (x y : OdeDiscretizationIterate ιx ιu ιz) :
    (x + y).matHm = x.matHm + y.matHm := by rfl
@[simp] private lemma add_matM (x y : OdeDiscretizationIterate ιx ιu ιz) :
    (x + y).matM = x.matM + y.matM := by rfl
@[simp] private lemma add_matQ (x y : OdeDiscretizationIterate ιx ιu ιz) :
    (x + y).matQ = x.matQ + y.matQ := by rfl

@[simp] private lemma neg_matA (x : OdeDiscretizationIterate ιx ιu ιz) :
    (-x).matA = -x.matA := by rfl
@[simp] private lemma neg_matB1 (x : OdeDiscretizationIterate ιx ιu ιz) :
    (-x).matB1 = -x.matB1 := by rfl
@[simp] private lemma neg_matAv (x : OdeDiscretizationIterate ιx ιu ιz) :
    (-x).matAv = -x.matAv := by rfl
@[simp] private lemma neg_matB2 (x : OdeDiscretizationIterate ιx ιu ιz) :
    (-x).matB2 = -x.matB2 := by rfl
@[simp] private lemma neg_matHq (x : OdeDiscretizationIterate ιx ιu ιz) :
    (-x).matHq = -x.matHq := by rfl
@[simp] private lemma neg_matHm (x : OdeDiscretizationIterate ιx ιu ιz) :
    (-x).matHm = -x.matHm := by rfl
@[simp] private lemma neg_matM (x : OdeDiscretizationIterate ιx ιu ιz) :
    (-x).matM = -x.matM := by rfl
@[simp] private lemma neg_matQ (x : OdeDiscretizationIterate ιx ιu ιz) :
    (-x).matQ = -x.matQ := by rfl

@[simp] private lemma sub_matA (x y : OdeDiscretizationIterate ιx ιu ιz) :
    (x - y).matA = x.matA - y.matA := by rfl
@[simp] private lemma sub_matB1 (x y : OdeDiscretizationIterate ιx ιu ιz) :
    (x - y).matB1 = x.matB1 - y.matB1 := by rfl
@[simp] private lemma sub_matAv (x y : OdeDiscretizationIterate ιx ιu ιz) :
    (x - y).matAv = x.matAv - y.matAv := by rfl
@[simp] private lemma sub_matB2 (x y : OdeDiscretizationIterate ιx ιu ιz) :
    (x - y).matB2 = x.matB2 - y.matB2 := by rfl
@[simp] private lemma sub_matHq (x y : OdeDiscretizationIterate ιx ιu ιz) :
    (x - y).matHq = x.matHq - y.matHq := by rfl
@[simp] private lemma sub_matHm (x y : OdeDiscretizationIterate ιx ιu ιz) :
    (x - y).matHm = x.matHm - y.matHm := by rfl
@[simp] private lemma sub_matM (x y : OdeDiscretizationIterate ιx ιu ιz) :
    (x - y).matM = x.matM - y.matM := by rfl
@[simp] private lemma sub_matQ (x y : OdeDiscretizationIterate ιx ιu ιz) :
    (x - y).matQ = x.matQ - y.matQ := by rfl

@[simp] private lemma smul_matA {R : Type*} [SMul R ℝ] (c : R)
    (x : OdeDiscretizationIterate ιx ιu ιz) : (c • x).matA = c • x.matA := by rfl
@[simp] private lemma smul_matB1 {R : Type*} [SMul R ℝ] (c : R)
    (x : OdeDiscretizationIterate ιx ιu ιz) : (c • x).matB1 = c • x.matB1 := by rfl
@[simp] private lemma smul_matAv {R : Type*} [SMul R ℝ] (c : R)
    (x : OdeDiscretizationIterate ιx ιu ιz) : (c • x).matAv = c • x.matAv := by rfl
@[simp] private lemma smul_matB2 {R : Type*} [SMul R ℝ] (c : R)
    (x : OdeDiscretizationIterate ιx ιu ιz) : (c • x).matB2 = c • x.matB2 := by rfl
@[simp] private lemma smul_matHq {R : Type*} [SMul R ℝ] (c : R)
    (x : OdeDiscretizationIterate ιx ιu ιz) : (c • x).matHq = c • x.matHq := by rfl
@[simp] private lemma smul_matHm {R : Type*} [SMul R ℝ] (c : R)
    (x : OdeDiscretizationIterate ιx ιu ιz) : (c • x).matHm = c • x.matHm := by rfl
@[simp] private lemma smul_matM {R : Type*} [SMul R ℝ] (c : R)
    (x : OdeDiscretizationIterate ιx ιu ιz) : (c • x).matM = c • x.matM := by rfl
@[simp] private lemma smul_matQ {R : Type*} [SMul R ℝ] (c : R)
    (x : OdeDiscretizationIterate ιx ιu ιz) : (c • x).matQ = c • x.matQ := by rfl

/-- Additive commutative group structure on `OdeDiscretizationIterate`. -/
instance instAddCommGroup : AddCommGroup (OdeDiscretizationIterate ιx ιu ιz) where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := (· • ·)
  nsmul_zero x := by ext <;> simp
  nsmul_succ n x := by ext <;> simp <;> ring
  zsmul := (· • ·)
  zsmul_zero' x := by ext <;> simp
  zsmul_succ' n x := by ext <;> simp [Nat.cast_add, add_smul]
  zsmul_neg' n x := by ext <;> simp <;> ring
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]
  neg_add_cancel x := by ext <;> simp
  add_comm x y := by ext <;> simp [add_comm]

/-- Real vector-space structure on `OdeDiscretizationIterate`. -/
instance instModule : Module ℝ (OdeDiscretizationIterate ιx ιu ιz) where
  one_smul x := by ext <;> simp
  mul_smul a b x := by ext <;> simp [mul_assoc]
  smul_zero a := by ext <;> simp
  smul_add a x y := by ext <;> simp [mul_add]
  add_smul a b x := by ext <;> simp [add_mul]
  zero_smul x := by ext <;> simp

@[simp] private lemma sum_matA {α : Type*} (S : Finset α)
    (g : α → OdeDiscretizationIterate ιx ιu ιz) :
    (∑ i ∈ S, g i).matA = ∑ i ∈ S, (g i).matA :=
  map_sum (⟨⟨matA, zero_matA⟩, add_matA⟩ : OdeDiscretizationIterate ιx ιu ιz →+ _) g S

@[simp] private lemma sum_matB1 {α : Type*} (S : Finset α)
    (g : α → OdeDiscretizationIterate ιx ιu ιz) :
    (∑ i ∈ S, g i).matB1 = ∑ i ∈ S, (g i).matB1 :=
  map_sum (⟨⟨matB1, zero_matB1⟩, add_matB1⟩ : OdeDiscretizationIterate ιx ιu ιz →+ _) g S

@[simp] private lemma sum_matAv {α : Type*} (S : Finset α)
    (g : α → OdeDiscretizationIterate ιx ιu ιz) :
    (∑ i ∈ S, g i).matAv = ∑ i ∈ S, (g i).matAv :=
  map_sum (⟨⟨matAv, zero_matAv⟩, add_matAv⟩ : OdeDiscretizationIterate ιx ιu ιz →+ _) g S

@[simp] private lemma sum_matB2 {α : Type*} (S : Finset α)
    (g : α → OdeDiscretizationIterate ιx ιu ιz) :
    (∑ i ∈ S, g i).matB2 = ∑ i ∈ S, (g i).matB2 :=
  map_sum (⟨⟨matB2, zero_matB2⟩, add_matB2⟩ : OdeDiscretizationIterate ιx ιu ιz →+ _) g S

@[simp] private lemma sum_matHq {α : Type*} (S : Finset α)
    (g : α → OdeDiscretizationIterate ιx ιu ιz) :
    (∑ i ∈ S, g i).matHq = ∑ i ∈ S, (g i).matHq :=
  map_sum (⟨⟨matHq, zero_matHq⟩, add_matHq⟩ : OdeDiscretizationIterate ιx ιu ιz →+ _) g S

@[simp] private lemma sum_matHm {α : Type*} (S : Finset α)
    (g : α → OdeDiscretizationIterate ιx ιu ιz) :
    (∑ i ∈ S, g i).matHm = ∑ i ∈ S, (g i).matHm :=
  map_sum (⟨⟨matHm, zero_matHm⟩, add_matHm⟩ : OdeDiscretizationIterate ιx ιu ιz →+ _) g S

@[simp] private lemma sum_matM {α : Type*} (S : Finset α)
    (g : α → OdeDiscretizationIterate ιx ιu ιz) :
    (∑ i ∈ S, g i).matM = ∑ i ∈ S, (g i).matM :=
  map_sum (⟨⟨matM, zero_matM⟩, add_matM⟩ : OdeDiscretizationIterate ιx ιu ιz →+ _) g S

@[simp] private lemma sum_matQ {α : Type*} (S : Finset α)
    (g : α → OdeDiscretizationIterate ιx ιu ιz) :
    (∑ i ∈ S, g i).matQ = ∑ i ∈ S, (g i).matQ :=
  map_sum (⟨⟨matQ, zero_matQ⟩, add_matQ⟩ : OdeDiscretizationIterate ιx ιu ιz →+ _) g S

end OdeDiscretizationIterate

/-- Autonomous right-hand-side vector field of the eight-matrix time-delay discounted LQ
discretization differential equation system. -/
noncomputable def prop2OdeField [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (barMc : Matrix (ιx ⊕ ιu) ιz ℝ) (barQc : Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ) (μ : ℝ)
    (y : OdeDiscretizationIterate ιx ιu ιz) : OdeDiscretizationIterate ιx ιu ιz where
  matA := Ac * y.matA
  matB1 := y.matA * B1c
  matAv := (V * Ac) * y.matAv
  matB2 := y.matAv * tdBarB2c V B1c B2c
  matHq := tdHcq Ac V B1c B2c μ * y.matHq
  matHm := tdHcm Ac V B1c B2c μ * y.matHm
  matM := (tdE1 (ιx ⊕ ιu) * y.matHm * tdE2 (ιx ⊕ ιu))ᵀ * barMc
  matQ :=
    (tdE1 (ιx ⊕ ιu) * y.matHq * tdE2 (ιx ⊕ ιu))ᵀ * barQc *
      (tdE1 (ιx ⊕ ιu) * y.matHq * tdE2 (ιx ⊕ ιu))

/-- Definitional unfolding of `prop2OdeField`. -/
lemma prop2OdeField_def [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (barMc : Matrix (ιx ⊕ ιu) ιz ℝ) (barQc : Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ) (μ : ℝ)
    (y : OdeDiscretizationIterate ιx ιu ιz) :
    prop2OdeField Ac V B1c B2c barMc barQc μ y =
      ⟨Ac * y.matA, y.matA * B1c, (V * Ac) * y.matAv, y.matAv * tdBarB2c V B1c B2c,
        tdHcq Ac V B1c B2c μ * y.matHq, tdHcm Ac V B1c B2c μ * y.matHm,
        (tdE1 (ιx ⊕ ιu) * y.matHm * tdE2 (ιx ⊕ ιu))ᵀ * barMc,
        (tdE1 (ιx ⊕ ιu) * y.matHq * tdE2 (ιx ⊕ ιu))ᵀ * barQc *
          (tdE1 (ιx ⊕ ιu) * y.matHq * tdE2 (ιx ⊕ ιu))⟩ := by
  rfl

/-- Initial value `(I, 0, I, 0, I_h, I_h, 0, 0)` of the eight-matrix discretization ODE system. -/
def alg1Init [DecidableEq ιx] [DecidableEq ιu] : OdeDiscretizationIterate ιx ιu ιz where
  matA := 1
  matB1 := 0
  matAv := 1
  matB2 := 0
  matHq := 1
  matHm := 1
  matM := 0
  matQ := 0

/-- Definitional unfolding of `alg1Init`. -/
lemma alg1Init_def [DecidableEq ιx] [DecidableEq ιu] :
    (alg1Init : OdeDiscretizationIterate ιx ιu ιz) = ⟨1, 0, 1, 0, 1, 1, 0, 0⟩ := by
  rfl

/-- Coupled eight-matrix Runge–Kutta stage family generated at iterate `yk` from linear
stage-coefficient families `(Λ_stages, Λv_stages, Ωm_stages, Ωq_stages)`. -/
def alg1Stages [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (T : ButcherTableau s) (δt : ℝ) (V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (barMc : Matrix (ιx ⊕ ιu) ιz ℝ) (barQc : Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ)
    (Λ_stages Λv_stages : Fin s → Matrix ιx ιx ℝ)
    (Ωm_stages Ωq_stages : Fin s → Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ)
    (yk : OdeDiscretizationIterate ιx ιu ιz) (i : Fin s) :
    OdeDiscretizationIterate ιx ιu ιz where
  matA := Λ_stages i * yk.matA
  matB1 := yk.matB1 + rkThetaStages T Λ_stages i * yk.matA * rkTildeB1c δt B1c
  matAv := Λv_stages i * yk.matAv
  matB2 := yk.matB2 + rkThetaStages T Λv_stages i * yk.matAv * rkTildeB2c δt V B1c B2c
  matHq := Ωq_stages i * yk.matHq
  matHm := Ωm_stages i * yk.matHm
  matM :=
    yk.matM + δt • ∑ j : Fin s, T.matrix i j •
      ((tdE1 (ιx ⊕ ιu) * (Ωm_stages j * yk.matHm) * tdE2 (ιx ⊕ ιu))ᵀ * barMc)
  matQ :=
    yk.matQ + δt • ∑ j : Fin s, T.matrix i j •
      ((tdE1 (ιx ⊕ ιu) * (Ωq_stages j * yk.matHq) * tdE2 (ιx ⊕ ιu))ᵀ * barQc *
        (tdE1 (ιx ⊕ ιu) * (Ωq_stages j * yk.matHq) * tdE2 (ιx ⊕ ιu)))

/-- Definitional unfolding of `alg1Stages`. -/
lemma alg1Stages_def [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (T : ButcherTableau s) (δt : ℝ) (V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (barMc : Matrix (ιx ⊕ ιu) ιz ℝ) (barQc : Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ)
    (Λ_stages Λv_stages : Fin s → Matrix ιx ιx ℝ)
    (Ωm_stages Ωq_stages : Fin s → Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ)
    (yk : OdeDiscretizationIterate ιx ιu ιz) (i : Fin s) :
    alg1Stages T δt V B1c B2c barMc barQc Λ_stages Λv_stages Ωm_stages Ωq_stages yk i =
      ⟨Λ_stages i * yk.matA,
        yk.matB1 + rkThetaStages T Λ_stages i * yk.matA * rkTildeB1c δt B1c,
        Λv_stages i * yk.matAv,
        yk.matB2 + rkThetaStages T Λv_stages i * yk.matAv * rkTildeB2c δt V B1c B2c,
        Ωq_stages i * yk.matHq,
        Ωm_stages i * yk.matHm,
        yk.matM + δt • ∑ j : Fin s, T.matrix i j •
          ((tdE1 (ιx ⊕ ιu) * (Ωm_stages j * yk.matHm) * tdE2 (ιx ⊕ ιu))ᵀ * barMc),
        yk.matQ + δt • ∑ j : Fin s, T.matrix i j •
          ((tdE1 (ιx ⊕ ιu) * (Ωq_stages j * yk.matHq) * tdE2 (ιx ⊕ ιu))ᵀ * barQc *
            (tdE1 (ιx ⊕ ιu) * (Ωq_stages j * yk.matHq) * tdE2 (ιx ⊕ ιu)))⟩ := by
  rfl

/-- Constant-coefficient one-step algebraic update of the eight discretization matrices. -/
def alg1Step [Fintype ιx] [Fintype ιu] [DecidableEq ιx] [DecidableEq ιu]
    (Λ Λv Θ1 Θ2 : Matrix ιx ιx ℝ)
    (Ωq Ωm : Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ)
    (tildeB1c tildeB2c : Matrix ιx ιu ℝ)
    (tildeMc : Matrix ((ιx ⊕ ιu) × Fin 3) ιz ℝ)
    (tildeQc : Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ)
    (yk : OdeDiscretizationIterate ιx ιu ιz) : OdeDiscretizationIterate ιx ιu ιz where
  matA := Λ * yk.matA
  matB1 := yk.matB1 + Θ1 * yk.matA * tildeB1c
  matAv := Λv * yk.matAv
  matB2 := yk.matB2 + Θ2 * yk.matAv * tildeB2c
  matHq := Ωq * yk.matHq
  matHm := Ωm * yk.matHm
  matM := yk.matM + (tdE2 (ιx ⊕ ιu))ᵀ * (yk.matHm)ᵀ * tildeMc
  matQ := yk.matQ + (tdE2 (ιx ⊕ ιu))ᵀ * (yk.matHq)ᵀ * tildeQc * yk.matHq * tdE2 (ιx ⊕ ιu)

/-- Definitional unfolding of `alg1Step`. -/
lemma alg1Step_def [Fintype ιx] [Fintype ιu] [DecidableEq ιx] [DecidableEq ιu]
    (Λ Λv Θ1 Θ2 : Matrix ιx ιx ℝ)
    (Ωq Ωm : Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ)
    (tildeB1c tildeB2c : Matrix ιx ιu ℝ)
    (tildeMc : Matrix ((ιx ⊕ ιu) × Fin 3) ιz ℝ)
    (tildeQc : Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ)
    (yk : OdeDiscretizationIterate ιx ιu ιz) :
    alg1Step Λ Λv Θ1 Θ2 Ωq Ωm tildeB1c tildeB2c tildeMc tildeQc yk =
      ⟨Λ * yk.matA, yk.matB1 + Θ1 * yk.matA * tildeB1c,
        Λv * yk.matAv, yk.matB2 + Θ2 * yk.matAv * tildeB2c,
        Ωq * yk.matHq, Ωm * yk.matHm,
        yk.matM + (tdE2 (ιx ⊕ ιu))ᵀ * (yk.matHm)ᵀ * tildeMc,
        yk.matQ + (tdE2 (ιx ⊕ ιu))ᵀ * (yk.matHq)ᵀ * tildeQc * yk.matHq * tdE2 (ιx ⊕ ιu)⟩ := by
  rfl

private lemma linear_stage_mul_right {m : Type*} [Fintype m] [DecidableEq m]
    {T : ButcherTableau s} {K : Matrix m m ℝ} {δt : ℝ} {Λ_stages : Fin s → Matrix m m ℝ}
    (hΛ : T.IsStageSolution (fun X ↦ K * X) δt 1 Λ_stages) (X : Matrix m m ℝ) (i : Fin s) :
    X + δt • ∑ j : Fin s, T.matrix i j • (K * (Λ_stages j * X)) = Λ_stages i * X := by
  have hi := T.isStageSolution_iff_forall.mp hΛ i
  have hmul := congrArg (fun M ↦ M * X) hi
  simpa only [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.sum_mul,
    Matrix.mul_assoc] using hmul

private lemma linear_out_mul_right {m : Type*} [Fintype m] [DecidableEq m]
    (T : ButcherTableau s) (K : Matrix m m ℝ) (δt : ℝ) (Λ_stages : Fin s → Matrix m m ℝ)
    (X : Matrix m m ℝ) :
    X + δt • ∑ i : Fin s, T.weights i • (K * (Λ_stages i * X)) =
      rkLambda T K δt Λ_stages * X := by
  simp only [rkLambda_def, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.sum_mul,
    Matrix.mul_assoc]

/-- Given stage-coefficient solutions `(Λ_stages, Λv_stages, Ωm_stages, Ωq_stages)` for the four
homogeneous linear generators `(Ac, V * Ac, tdHcm, tdHcq)`, the coupled eight-matrix stage family
`alg1Stages` solves `T.IsStageSolution` for `prop2OdeField` at every iterate `yk`, and its
Runge–Kutta output `T.stageOut` equals the constant-coefficient update `alg1Step`. -/
theorem alg1_stageSolution_and_stageOut_eq [Fintype ιx] [DecidableEq ιx] [Fintype ιu]
    [DecidableEq ιu] (T : ButcherTableau s) (Ac V : Matrix ιx ιx ℝ)
    (B1c B2c : Matrix ιx ιu ℝ) (barMc : Matrix (ιx ⊕ ιu) ιz ℝ)
    (barQc : Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ) (μ δt : ℝ)
    {Λ_stages Λv_stages : Fin s → Matrix ιx ιx ℝ}
    {Ωm_stages Ωq_stages : Fin s → Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ}
    (hΛ : T.IsStageSolution (fun X ↦ Ac * X) δt 1 Λ_stages)
    (hΛv : T.IsStageSolution (fun X ↦ (V * Ac) * X) δt 1 Λv_stages)
    (hΩm : T.IsStageSolution (fun X ↦ tdHcm Ac V B1c B2c μ * X) δt 1 Ωm_stages)
    (hΩq : T.IsStageSolution (fun X ↦ tdHcq Ac V B1c B2c μ * X) δt 1 Ωq_stages)
    (yk : OdeDiscretizationIterate ιx ιu ιz) :
    let f := prop2OdeField Ac V B1c B2c barMc barQc μ
    let stages_k :=
      alg1Stages T δt V B1c B2c barMc barQc Λ_stages Λv_stages Ωm_stages Ωq_stages yk
    T.IsStageSolution f δt yk stages_k ∧
      T.stageOut f δt yk stages_k =
        alg1Step
          (rkLambda T Ac δt Λ_stages) (rkLambda T (V * Ac) δt Λv_stages)
          (rkTheta T Λ_stages) (rkTheta T Λv_stages)
          (rkLambda T (tdHcq Ac V B1c B2c μ) δt Ωq_stages)
          (rkLambda T (tdHcm Ac V B1c B2c μ) δt Ωm_stages)
          (rkTildeB1c δt B1c) (rkTildeB2c δt V B1c B2c)
          (rkTildeMc T δt Ωm_stages barMc) (rkTildeQc T δt Ωq_stages barQc) yk := by
  intro f stages_k
  refine ⟨T.isStageSolution_iff_forall.mpr fun i ↦ ?_, ?_⟩
  · ext : 1
    · simp only [OdeDiscretizationIterate.add_matA, OdeDiscretizationIterate.smul_matA,
        OdeDiscretizationIterate.sum_matA, f, stages_k, prop2OdeField_def, alg1Stages_def]
      exact linear_stage_mul_right hΛ yk.matA i
    · simp only [OdeDiscretizationIterate.add_matB1, OdeDiscretizationIterate.smul_matB1,
        OdeDiscretizationIterate.sum_matB1, f, stages_k, prop2OdeField_def, alg1Stages_def,
        rkThetaStages_apply, rkTildeB1c_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_mul,
        Matrix.mul_assoc]
    · simp only [OdeDiscretizationIterate.add_matAv, OdeDiscretizationIterate.smul_matAv,
        OdeDiscretizationIterate.sum_matAv, f, stages_k, prop2OdeField_def, alg1Stages_def]
      exact linear_stage_mul_right hΛv yk.matAv i
    · simp only [OdeDiscretizationIterate.add_matB2, OdeDiscretizationIterate.smul_matB2,
        OdeDiscretizationIterate.sum_matB2, f, stages_k, prop2OdeField_def, alg1Stages_def,
        rkThetaStages_apply, rkTildeB2c_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_mul,
        Matrix.mul_assoc]
    · simp only [OdeDiscretizationIterate.add_matHq, OdeDiscretizationIterate.smul_matHq,
        OdeDiscretizationIterate.sum_matHq, f, stages_k, prop2OdeField_def, alg1Stages_def]
      exact linear_stage_mul_right hΩq yk.matHq i
    · simp only [OdeDiscretizationIterate.add_matHm, OdeDiscretizationIterate.smul_matHm,
        OdeDiscretizationIterate.sum_matHm, f, stages_k, prop2OdeField_def, alg1Stages_def]
      exact linear_stage_mul_right hΩm yk.matHm i
    · simp only [OdeDiscretizationIterate.add_matM, OdeDiscretizationIterate.smul_matM,
        OdeDiscretizationIterate.sum_matM, f, stages_k, prop2OdeField_def, alg1Stages_def]
    · simp only [OdeDiscretizationIterate.add_matQ, OdeDiscretizationIterate.smul_matQ,
        OdeDiscretizationIterate.sum_matQ, f, stages_k, prop2OdeField_def, alg1Stages_def]
  · rw [T.stageOut_apply]
    ext : 1
    · simp only [OdeDiscretizationIterate.add_matA, OdeDiscretizationIterate.smul_matA,
        OdeDiscretizationIterate.sum_matA, f, stages_k, prop2OdeField_def, alg1Stages_def,
        alg1Step_def]
      exact linear_out_mul_right T Ac δt Λ_stages yk.matA
    · simp only [OdeDiscretizationIterate.add_matB1, OdeDiscretizationIterate.smul_matB1,
        OdeDiscretizationIterate.sum_matB1, f, stages_k, prop2OdeField_def, alg1Stages_def,
        alg1Step_def, rkTheta_def, rkTildeB1c_def, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.sum_mul, Matrix.mul_assoc]
    · simp only [OdeDiscretizationIterate.add_matAv, OdeDiscretizationIterate.smul_matAv,
        OdeDiscretizationIterate.sum_matAv, f, stages_k, prop2OdeField_def, alg1Stages_def,
        alg1Step_def]
      exact linear_out_mul_right T (V * Ac) δt Λv_stages yk.matAv
    · simp only [OdeDiscretizationIterate.add_matB2, OdeDiscretizationIterate.smul_matB2,
        OdeDiscretizationIterate.sum_matB2, f, stages_k, prop2OdeField_def, alg1Stages_def,
        alg1Step_def, rkTheta_def, rkTildeB2c_def, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.sum_mul, Matrix.mul_assoc]
    · simp only [OdeDiscretizationIterate.add_matHq, OdeDiscretizationIterate.smul_matHq,
        OdeDiscretizationIterate.sum_matHq, f, stages_k, prop2OdeField_def, alg1Stages_def,
        alg1Step_def]
      exact linear_out_mul_right T (tdHcq Ac V B1c B2c μ) δt Ωq_stages yk.matHq
    · simp only [OdeDiscretizationIterate.add_matHm, OdeDiscretizationIterate.smul_matHm,
        OdeDiscretizationIterate.sum_matHm, f, stages_k, prop2OdeField_def, alg1Stages_def,
        alg1Step_def]
      exact linear_out_mul_right T (tdHcm Ac V B1c B2c μ) δt Ωm_stages yk.matHm
    · simp only [OdeDiscretizationIterate.add_matM, OdeDiscretizationIterate.smul_matM,
        OdeDiscretizationIterate.sum_matM, f, stages_k, prop2OdeField_def, alg1Stages_def,
        alg1Step_def, rkTildeMc_def, Matrix.transpose_mul, Matrix.mul_smul,
        Matrix.mul_sum, Matrix.mul_assoc]
    · simp only [OdeDiscretizationIterate.add_matQ, OdeDiscretizationIterate.smul_matQ,
        OdeDiscretizationIterate.sum_matQ, f, stages_k, prop2OdeField_def, alg1Stages_def,
        alg1Step_def, rkTildeQc_def, Matrix.transpose_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]

/-- For an explicit Butcher tableau `T`, one explicit Runge–Kutta step `T.explicitStep` of
`prop2OdeField` coincides identically with `alg1Step` evaluated at `rkExplicitLinearStages`. -/
theorem alg1_explicitStep_eq [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    {T : ButcherTableau s} (hT : T.IsExplicit)
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (barMc : Matrix (ιx ⊕ ιu) ιz ℝ) (barQc : Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ) (μ δt : ℝ)
    (yk : OdeDiscretizationIterate ιx ιu ιz) :
    let Λ_s := rkExplicitLinearStages T Ac δt
    let Λv_s := rkExplicitLinearStages T (V * Ac) δt
    let Ωm_s := rkExplicitLinearStages T (tdHcm Ac V B1c B2c μ) δt
    let Ωq_s := rkExplicitLinearStages T (tdHcq Ac V B1c B2c μ) δt
    T.explicitStep (prop2OdeField Ac V B1c B2c barMc barQc μ) δt yk =
      alg1Step (rkLambda T Ac δt Λ_s) (rkLambda T (V * Ac) δt Λv_s)
        (rkTheta T Λ_s) (rkTheta T Λv_s)
        (rkLambda T (tdHcq Ac V B1c B2c μ) δt Ωq_s)
        (rkLambda T (tdHcm Ac V B1c B2c μ) δt Ωm_s)
        (rkTildeB1c δt B1c) (rkTildeB2c δt V B1c B2c)
        (rkTildeMc T δt Ωm_s barMc) (rkTildeQc T δt Ωq_s barQc) yk := by
  intro Λ_s Λv_s Ωm_s Ωq_s
  obtain ⟨hsol, hout⟩ :=
    alg1_stageSolution_and_stageOut_eq T Ac V B1c B2c barMc barQc μ δt
      (isStageSolution_rkExplicitLinearStages hT Ac δt)
      (isStageSolution_rkExplicitLinearStages hT (V * Ac) δt)
      (isStageSolution_rkExplicitLinearStages hT (tdHcm Ac V B1c B2c μ) δt)
      (isStageSolution_rkExplicitLinearStages hT (tdHcq Ac V B1c B2c μ) δt) yk
  have hstages := T.eq_explicitStages_of_isStageSolution hT hsol
  rw [T.explicitStep_apply, ← hstages, hout]

/-- When `T.IsExplicit`, `N` iterations of the constant-coefficient matrix update `alg1Step` from
`alg1Init` coincide with `T.explicitRollout` of `prop2OdeField` at constant step size `δt`. -/
theorem alg1_explicitRollout_eq [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    {T : ButcherTableau s} (hT : T.IsExplicit)
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (barMc : Matrix (ιx ⊕ ιu) ιz ℝ) (barQc : Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ) (μ δt : ℝ)
    (N : ℕ) :
    let Λ_s := rkExplicitLinearStages T Ac δt
    let Λv_s := rkExplicitLinearStages T (V * Ac) δt
    let Ωm_s := rkExplicitLinearStages T (tdHcm Ac V B1c B2c μ) δt
    let Ωq_s := rkExplicitLinearStages T (tdHcq Ac V B1c B2c μ) δt
    (alg1Step (rkLambda T Ac δt Λ_s) (rkLambda T (V * Ac) δt Λv_s)
        (rkTheta T Λ_s) (rkTheta T Λv_s)
        (rkLambda T (tdHcq Ac V B1c B2c μ) δt Ωq_s)
        (rkLambda T (tdHcm Ac V B1c B2c μ) δt Ωm_s)
        (rkTildeB1c δt B1c) (rkTildeB2c δt V B1c B2c)
        (rkTildeMc T δt Ωm_s barMc) (rkTildeQc T δt Ωq_s barQc))^[N] alg1Init =
      T.explicitRollout (prop2OdeField Ac V B1c B2c barMc barQc μ) (fun _ ↦ δt) alg1Init N := by
  intro Λ_s Λv_s Ωm_s Ωq_s
  rw [T.explicitRollout_const_step]
  have hfun :
      alg1Step (rkLambda T Ac δt Λ_s) (rkLambda T (V * Ac) δt Λv_s)
        (rkTheta T Λ_s) (rkTheta T Λv_s)
        (rkLambda T (tdHcq Ac V B1c B2c μ) δt Ωq_s)
        (rkLambda T (tdHcm Ac V B1c B2c μ) δt Ωm_s)
        (rkTildeB1c δt B1c) (rkTildeB2c δt V B1c B2c)
        (rkTildeMc T δt Ωm_s barMc) (rkTildeQc T δt Ωq_s barQc) =
      T.explicitStep (prop2OdeField Ac V B1c B2c barMc barQc μ) δt := by
    funext yk
    exact (alg1_explicitStep_eq hT Ac V B1c B2c barMc barQc μ δt yk).symm
  rw [hfun]

/-- Closed-form power-sum expressions for all eight matrices after `k` iterations of `alg1Step`
starting from `alg1Init`. -/
theorem alg1_iter_closed_form [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (Λ Λv Θ1 Θ2 : Matrix ιx ιx ℝ)
    (Ωq Ωm : Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ)
    (tildeB1c tildeB2c : Matrix ιx ιu ℝ)
    (tildeMc : Matrix ((ιx ⊕ ιu) × Fin 3) ιz ℝ)
    (tildeQc : Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ) (k : ℕ) :
    (alg1Step Λ Λv Θ1 Θ2 Ωq Ωm tildeB1c tildeB2c tildeMc tildeQc)^[k] alg1Init =
      ⟨Λ ^ k,
        Θ1 * (∑ r ∈ Finset.range k, Λ ^ r) * tildeB1c,
        Λv ^ k,
        Θ2 * (∑ r ∈ Finset.range k, Λv ^ r) * tildeB2c,
        Ωq ^ k,
        Ωm ^ k,
        (tdE2 (ιx ⊕ ιu))ᵀ * (∑ r ∈ Finset.range k, (Ωm ^ r)ᵀ) * tildeMc,
        (tdE2 (ιx ⊕ ιu))ᵀ *
          (∑ r ∈ Finset.range k, (Ωq ^ r)ᵀ * tildeQc * (Ωq ^ r)) *
          tdE2 (ιx ⊕ ιu)⟩ := by
  induction k with
  | zero =>
    ext <;> simp [alg1Init_def]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    ext : 1
    · simp only [alg1Step_def, pow_succ']
    · simp only [alg1Step_def, Finset.sum_range_succ, Matrix.mul_add, Matrix.add_mul]
    · simp only [alg1Step_def, pow_succ']
    · simp only [alg1Step_def, Finset.sum_range_succ, Matrix.mul_add, Matrix.add_mul]
    · simp only [alg1Step_def, pow_succ']
    · simp only [alg1Step_def, pow_succ']
    · simp only [alg1Step_def, Finset.sum_range_succ, Matrix.mul_add, Matrix.add_mul]
    · simp only [alg1Step_def, Finset.sum_range_succ, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_assoc]

/-- Fixed-time-step `N`-step discretization output `(A_N, B_{1,N} + B_{2,N}, M_N, Q_N)` given
arbitrary stage-coefficient families `(Λ_stages, Λv_stages, Ωm_stages, Ωq_stages)` at step size
`δt = Ts / N`. -/
noncomputable def alg1DiscretizeWithStages [Fintype ιx] [DecidableEq ιx] [Fintype ιu]
    [DecidableEq ιu] [Fintype ιz] (T : ButcherTableau s)
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ Ts : ℝ) (N : ℕ)
    (Λ_stages Λv_stages : Fin s → Matrix ιx ιx ℝ)
    (Ωm_stages Ωq_stages : Fin s → Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ) :
    Matrix ιx ιx ℝ × Matrix ιx ιu ℝ ×
      Matrix (ιx ⊕ ιu) ιz ℝ × Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ :=
  let δt := Ts / (N : ℝ)
  let yN :=
    (alg1Step
      (rkLambda T Ac δt Λ_stages) (rkLambda T (V * Ac) δt Λv_stages)
      (rkTheta T Λ_stages) (rkTheta T Λv_stages)
      (rkLambda T (tdHcq Ac V B1c B2c μ) δt Ωq_stages)
      (rkLambda T (tdHcm Ac V B1c B2c μ) δt Ωm_stages)
      (rkTildeB1c δt B1c) (rkTildeB2c δt V B1c B2c)
      (rkTildeMc T δt Ωm_stages (tdBarMc Cc Do Qc))
      (rkTildeQc T δt Ωq_stages (tdBarQc Cc Do Qc)))^[N] alg1Init
  (yN.matA, yN.matB1 + yN.matB2, yN.matM, yN.matQ)

/-- Definitional unfolding of `alg1DiscretizeWithStages`. -/
lemma alg1DiscretizeWithStages_def [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιz] (T : ButcherTableau s)
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ Ts : ℝ) (N : ℕ)
    (Λ_stages Λv_stages : Fin s → Matrix ιx ιx ℝ)
    (Ωm_stages Ωq_stages : Fin s → Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ) :
    alg1DiscretizeWithStages T Ac V B1c B2c Cc Do Qc μ Ts N
        Λ_stages Λv_stages Ωm_stages Ωq_stages =
      let δt := Ts / (N : ℝ)
      let yN :=
        (alg1Step
          (rkLambda T Ac δt Λ_stages) (rkLambda T (V * Ac) δt Λv_stages)
          (rkTheta T Λ_stages) (rkTheta T Λv_stages)
          (rkLambda T (tdHcq Ac V B1c B2c μ) δt Ωq_stages)
          (rkLambda T (tdHcm Ac V B1c B2c μ) δt Ωm_stages)
          (rkTildeB1c δt B1c) (rkTildeB2c δt V B1c B2c)
          (rkTildeMc T δt Ωm_stages (tdBarMc Cc Do Qc))
          (rkTildeQc T δt Ωq_stages (tdBarQc Cc Do Qc)))^[N] alg1Init
      (yN.matA, yN.matB1 + yN.matB2, yN.matM, yN.matQ) := by
  rfl

/-- Fixed-time-step `N`-step Runge–Kutta discretization output `(A, B_o, M, Q)` using the
explicit stage-coefficient recursion `rkExplicitLinearStages` with step size `δt = Ts / N`. -/
noncomputable def alg1Discretize [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιz] (T : ButcherTableau s)
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ Ts : ℝ) (N : ℕ) :
    Matrix ιx ιx ℝ × Matrix ιx ιu ℝ ×
      Matrix (ιx ⊕ ιu) ιz ℝ × Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ :=
  let δt := Ts / (N : ℝ)
  alg1DiscretizeWithStages T Ac V B1c B2c Cc Do Qc μ Ts N
    (rkExplicitLinearStages T Ac δt)
    (rkExplicitLinearStages T (V * Ac) δt)
    (rkExplicitLinearStages T (tdHcm Ac V B1c B2c μ) δt)
    (rkExplicitLinearStages T (tdHcq Ac V B1c B2c μ) δt)

/-- Definitional unfolding of `alg1Discretize`. -/
lemma alg1Discretize_def [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιz] (T : ButcherTableau s)
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ Ts : ℝ) (N : ℕ) :
    alg1Discretize T Ac V B1c B2c Cc Do Qc μ Ts N =
      let δt := Ts / (N : ℝ)
      alg1DiscretizeWithStages T Ac V B1c B2c Cc Do Qc μ Ts N
        (rkExplicitLinearStages T Ac δt)
        (rkExplicitLinearStages T (V * Ac) δt)
        (rkExplicitLinearStages T (tdHcm Ac V B1c B2c μ) δt)
        (rkExplicitLinearStages T (tdHcq Ac V B1c B2c μ) δt) := by
  rfl

end FixedStepODEMethod

/-! ### 3. Classical Four-Stage Explicit Runge–Kutta Tableau Bridge -/

section ClassicRK4Bridge

/-- Classical four-stage explicit Runge–Kutta Butcher tableau with subdiagonal entries
`a_{1,0} = 1 / 2`, `a_{2,1} = 1 / 2`, `a_{3,2} = 1`, weights `![1 / 6, 1 / 3, 1 / 3, 1 / 6]`, and
nodes `![0, 1 / 2, 1 / 2, 1]`. -/
noncomputable def classicRK4Tableau : ButcherTableau 4 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 1, 0 => 1 / 2
    | 2, 1 => 1 / 2
    | 3, 2 => 1
    | _, _ => 0
  weights := ![1 / 6, 1 / 3, 1 / 3, 1 / 6]
  nodes := ![0, 1 / 2, 1 / 2, 1]

/-- Definitional unfolding of `classicRK4Tableau`. -/
lemma classicRK4Tableau_def :
    classicRK4Tableau =
      ⟨Matrix.of fun i j ↦
          match i.1, j.1 with
          | 1, 0 => 1 / 2
          | 2, 1 => 1 / 2
          | 3, 2 => 1
          | _, _ => 0,
        ![1 / 6, 1 / 3, 1 / 3, 1 / 6],
        ![0, 1 / 2, 1 / 2, 1]⟩ := by
  rfl

/-- Upper-triangular and diagonal entries `i ≤ j` of `classicRK4Tableau.matrix` vanish. -/
@[simp, grind =]
lemma classicRK4Tableau_matrix_of_le {i j : Fin 4} (hij : i ≤ j) :
    classicRK4Tableau.matrix i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [classicRK4Tableau]

/-- The classical four-stage Runge–Kutta Butcher tableau is explicit
(`a_{i,j} = 0` for `i ≤ j`). -/
theorem classicRK4Tableau_isExplicit : classicRK4Tableau.IsExplicit :=
  fun _ _ hij ↦ classicRK4Tableau_matrix_of_le hij

/-- The classical four-stage Runge–Kutta Butcher tableau is node-consistent. -/
theorem classicRK4Tableau_isNodeConsistent : classicRK4Tableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  rw [Fin.sum_univ_four]
  fin_cases i <;> norm_num [classicRK4Tableau]

private lemma classicRK4Tableau_explicitStages_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (h : ℝ) (y : E) :
    classicRK4Tableau.explicitStages f h y 0 = y ∧
      classicRK4Tableau.explicitStages f h y 1 =
        y + (h / 2) • rk4Stage1 (fun _ ↦ f) 0 y ∧
      classicRK4Tableau.explicitStages f h y 2 =
        y + (h / 2) • rk4Stage2 (fun _ ↦ f) h 0 y ∧
      classicRK4Tableau.explicitStages f h y 3 =
        y + h • rk4Stage3 (fun _ ↦ f) h 0 y := by
  have h0 : classicRK4Tableau.explicitStages f h y 0 = y :=
    classicRK4Tableau.explicitStages_zero f h y
  have h1 : classicRK4Tableau.explicitStages f h y 1 =
      y + (h / 2) • rk4Stage1 (fun _ ↦ f) 0 y := by
    rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_four]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).1 = 3 from rfl, Nat.lt_irrefl, ↓reduceIte,
      show ¬ (2 < 1) by omega, show ¬ (3 < 1) by omega, Nat.zero_lt_one,
      h0, add_zero, rk4Stage1_apply]
    change y + h • ((1 / 2 : ℝ) • f y) = y + (h / 2) • f y
    module
  have h2 : classicRK4Tableau.explicitStages f h y 2 =
      y + (h / 2) • rk4Stage2 (fun _ ↦ f) h 0 y := by
    rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_four]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).1 = 3 from rfl, Nat.lt_irrefl, ↓reduceIte,
      show 0 < 2 by omega, show 1 < 2 by omega, show ¬ (3 < 2) by omega,
      h1, add_zero, rk4Stage2_apply]
    change y + h • ((0 : ℝ) • _ + (1 / 2 : ℝ) • f (y + (h / 2) • rk4Stage1 (fun _ ↦ f) 0 y)) = _
    module
  have h3 : classicRK4Tableau.explicitStages f h y 3 =
      y + h • rk4Stage3 (fun _ ↦ f) h 0 y := by
    rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_four]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).1 = 3 from rfl, Nat.lt_irrefl, ↓reduceIte,
      show 0 < 3 by omega, show 1 < 3 by omega, show 2 < 3 by omega,
      h2, add_zero, rk4Stage3_apply]
    change y + h • ((0 : ℝ) • _ + (0 : ℝ) • _ +
        (1 : ℝ) • f (y + (h / 2) • rk4Stage2 (fun _ ↦ f) h 0 y)) = _
    module
  exact ⟨h0, h1, h2, h3⟩

/-- Over every real vector space `E`, `classicRK4Tableau.explicitStep` on an autonomous vector
field `f : E → E` coincides identically with `rk4Step (fun _ ↦ f) h 0 y`. -/
theorem classicRK4Tableau_explicitStep_eq_rk4Step (E : Type*) [AddCommGroup E] [Module ℝ E]
    (f : E → E) (h : ℝ) (y : E) :
    classicRK4Tableau.explicitStep f h y = rk4Step (fun _ ↦ f) h 0 y := by
  obtain ⟨h0, h1, h2, h3⟩ := classicRK4Tableau_explicitStages_eq f h y
  rw [ButcherTableau.explicitStep_eq_add_smul, Fin.sum_univ_four, h0, h1, h2, h3,
    rk4Step_apply, rk4Increment_apply]
  change y + h • ((1 / 6 : ℝ) • f y +
      (1 / 3 : ℝ) • f (y + (h / 2) • rk4Stage1 (fun _ ↦ f) 0 y) +
      (1 / 3 : ℝ) • f (y + (h / 2) • rk4Stage2 (fun _ ↦ f) h 0 y) +
      (1 / 6 : ℝ) • f (y + h • rk4Stage3 (fun _ ↦ f) h 0 y)) = _
  rw [← rk4Stage1_apply (fun _ ↦ f) 0 y, ← rk4Stage2_apply (fun _ ↦ f) h 0 y,
    ← rk4Stage3_apply (fun _ ↦ f) h 0 y, ← rk4Stage4_apply (fun _ ↦ f) h 0 y]
  module

/-- Constant-step `classicRK4Tableau.explicitRollout` coincides for every step count `k : ℕ` with
`rk4Trajectory (fun _ ↦ f) h 0 y k`. -/
theorem classicRK4Tableau_explicitRollout_eq_rk4Trajectory (E : Type*) [AddCommGroup E]
    [Module ℝ E] (f : E → E) (h : ℝ) (y : E) (k : ℕ) :
    classicRK4Tableau.explicitRollout f (fun _ ↦ h) y k = rk4Trajectory (fun _ ↦ f) h 0 y k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [ButcherTableau.explicitRollout_succ, ih,
      classicRK4Tableau_explicitStep_eq_rk4Step E f h, rk4Trajectory_succ,
      rk4Step_autonomous_eq f h 0 (0 + (m : ℝ) * h)]

end ClassicRK4Bridge

end Papers.arxiv_2407_18769
