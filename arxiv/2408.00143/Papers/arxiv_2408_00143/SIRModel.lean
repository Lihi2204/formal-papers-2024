module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhargav Karamched, Jack Schmidt, David
   Murrugarra, "Observability of complex systems via conserved quantities", arXiv:2408.00143v2,
   https://arxiv.org/abs/2408.00143v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2408_00143.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constant-Population SIR Model: Observability, Embeddings, and Inference Digraphs

This module formalizes Section 1, Example 3 (Eqs. `\ref{eq:sir}` and `\ref{eq:sir2}`) and
Section 3.1 (*Constant Population SIR Model*, Eqs. `\ref{eq:jacobian}` and
`\ref{eq:jacobian_embedding}`, and Subsubsection 3.1.1) of Bhargav Karamched, Jack Schmidt, and
David Murrugarra, *"Observability of complex systems via conserved quantities"*
(`arXiv:2408.00143`), under standard Lean axioms:

1. **SIR dynamics, total population conservation, and algebraic recovery**:
   - The three-compartment ODE vector field `sirField β lam` for $(S, I, R)$ and conservation of
     total population `sirTotalPop x = x 0 + x 1 + x 2` (`sirTotalPop_isConservedQuantity`).
   - The augmented system `sirAugmentedField β lam` in $(S, I, N)$ coordinates and explicit
     algebraic state recovery of $S$ and $R$ from $(I, \dot{I}, N)$ (`sir_algebraic_recovery`).
2. **Differential embedding $\Phi$ for $R(t)$, Jacobians, and bijectivity**:
   - Exact agreement of `sirPhi β lam` with the zeroth, first, and second Lie derivatives of $R$
     along `sirField β lam` (`diffEmbedding_sirField_R_eq_sirPhi`).
   - Exact Fréchet Jacobian matrix `sirPhiJacobian β lam x` and the paper's scaled Jacobian
     matrix `sirPaperJacobian β lam x`, their determinant formulas (`-lam ^ 2 * β * x 1` and
     `-8 * lam ^ 2 * β * x 1`), invertibility for `β ≠ 0`, `lam ≠ 0`, `x 1 ≠ 0`, explicit inverse
     `sirPhiInv β lam`, and bijectivity `sirPhi_bijOn` between `{x | x 1 ≠ 0}` and `{y | y 1 ≠ 0}`.
3. **Unreduced vs. conserved-quantity reduced $I$-embeddings and commutative diagram**:
   - Non-injectivity of the unreduced $I$-embedding `sirPsi β lam` (`not_injective_sirPsi`),
     invariance of trajectories under shifts in $R$ (`sirField_shift_R_isTrajectory`), and
     non-observability of $I$ without fixing $N$ (`not_isObservableOn_sirField_I_equilibria`).
   - Injectivity of `sirPsi β lam` on each level set `{x | sirTotalPop x = N ∧ x 1 ≠ 0}`
     (`sirPsi_injOn_levelSet`), observability of $I$ on level sets
     (`isObservableOn_sirField_I_levelSet`), the conserved-quantity reduced vector field
     `sirReducedIField β lam N` and embedding `sirPsiReduced β lam N`, the exact Jacobian
     `sirPsiReducedJacobian β lam N x` and its determinant formula, and the commutative triangle
     `sirPhiHat β lam ∘ sirPhi β lam = sirPsi β lam` on `{x | x 1 ≠ 0}`.
4. **Inference digraph source-node transformations (Subsubsection 3.1.1)**:
   - Uniqueness of $R$ (`j = 2`) as source node in `inferenceDigraph (sirField β lam)`, shift of
     the unique source node to $I$ (`j = 1`) in `inferenceDigraph (sirReducedIField β lam N)`, and
     symmetric shift to $S$ (`j = 0`) in `inferenceDigraph (sirReducedSField β lam N)`.

## Formalization notes

See `README.md#formalization-notes` (§§2–3): Eq. (9) scales rows 2 and 3 of the
exact Lie-derivative Jacobian by `2` and `4` (preserving the nonvanishing determinant locus), the
surjectivity preimage formula on line 330 has `S = c / (β * b) + lam / β` (without an extra `lam`
factor in the denominator), and Eq. (10) omits `+ lam` in entry `(2, 1)`
and drops rank along `(β * S - lam)^2 + β * (N - S - R) * (β * S + lam) = 0`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2408_00143

/-! ### 1. Constant-Population SIR Vector Field and Total Population Conservation -/

section SIRDynamics

/-- Vector field of the constant-population SIR model (Eq. `\ref{eq:sir}`):
`dS/dt = -β * S * I`, `dI/dt = β * S * I - lam * I`, `dR/dt = lam * I`,
with state coordinates `x 0 = S`, `x 1 = I`, `x 2 = R`. -/
def sirField (β lam : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-β * x 0 * x 1, β * x 0 * x 1 - lam * x 1, lam * x 1]

@[simp]
theorem sirField_zero (β lam : ℝ) (x : Fin 3 → ℝ) :
    sirField β lam x 0 = -β * x 0 * x 1 :=
  rfl

@[simp]
theorem sirField_one (β lam : ℝ) (x : Fin 3 → ℝ) :
    sirField β lam x 1 = β * x 0 * x 1 - lam * x 1 :=
  rfl

@[simp]
theorem sirField_two (β lam : ℝ) (x : Fin 3 → ℝ) :
    sirField β lam x 2 = lam * x 1 :=
  rfl

/-- Total population `N(S, I, R) = S + I + R`. -/
def sirTotalPop (x : Fin 3 → ℝ) : ℝ :=
  x 0 + x 1 + x 2

@[simp]
theorem sirTotalPop_apply (x : Fin 3 → ℝ) :
    sirTotalPop x = x 0 + x 1 + x 2 :=
  rfl

/-- Coordinate projection `x ↦ x k` as a continuous linear functional on `Fin 3 → ℝ`. -/
noncomputable def sirCoordCLM (k : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k

private theorem hasFDerivAt_coord (k : Fin 3) (x : Fin 3 → ℝ) :
    HasFDerivAt (fun z : Fin 3 → ℝ ↦ z k) (sirCoordCLM k) x :=
  (sirCoordCLM k).hasFDerivAt

/-- The continuous linear functional corresponding to `sirTotalPop`. -/
private noncomputable def sirTotalPopCLM : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  sirCoordCLM 0 + sirCoordCLM 1 + sirCoordCLM 2

private theorem sirTotalPop_eq_clm : sirTotalPop = ⇑sirTotalPopCLM := by
  ext x
  simp [sirTotalPopCLM, sirCoordCLM]

/-- Total population satisfies the differential invariance condition `DN(z)(f(z)) = 0`. -/
theorem sirTotalPop_isConservedByFDeriv (β lam : ℝ) :
    IsConservedByFDeriv (sirField β lam) sirTotalPop := by
  intro z
  rw [sirTotalPop_eq_clm, sirTotalPopCLM.fderiv]
  simp only [sirTotalPopCLM, sirCoordCLM, add_apply,
    ContinuousLinearMap.proj_apply, sirField_zero, sirField_one, sirField_two]
  ring

/-- Total population `N = S + I + R` is a conserved quantity of the SIR vector field. -/
theorem sirTotalPop_isConservedQuantity (β lam : ℝ) :
    IsConservedQuantity (sirField β lam) sirTotalPop :=
  isConservedQuantity_of_isConservedByFDeriv
    (fun z ↦ by rw [sirTotalPop_eq_clm]; exact sirTotalPopCLM.differentiableAt)
    (sirTotalPop_isConservedByFDeriv β lam)

/-- Augmented SIR vector field in `(S, I, N)` coordinates (Eq. `\ref{eq:sir2}`):
`dS/dt = -β * S * I`, `dI/dt = β * S * I - lam * I`, `dN/dt = 0`. -/
def sirAugmentedField (β lam : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-β * x 0 * x 1, β * x 0 * x 1 - lam * x 1, 0]

@[simp]
theorem sirAugmentedField_zero (β lam : ℝ) (x : Fin 3 → ℝ) :
    sirAugmentedField β lam x 0 = -β * x 0 * x 1 :=
  rfl

@[simp]
theorem sirAugmentedField_one (β lam : ℝ) (x : Fin 3 → ℝ) :
    sirAugmentedField β lam x 1 = β * x 0 * x 1 - lam * x 1 :=
  rfl

@[simp]
theorem sirAugmentedField_two (β lam : ℝ) (x : Fin 3 → ℝ) :
    sirAugmentedField β lam x 2 = 0 :=
  rfl

/-- The third coordinate `N` is conserved under `sirAugmentedField`. -/
theorem sirAugmentedField_third_isConservedQuantity (β lam : ℝ) :
    IsConservedQuantity (sirAugmentedField β lam) (fun x ↦ x 2) := by
  refine isConservedQuantity_of_isConservedByFDeriv
    (fun _ ↦ (sirCoordCLM 2).differentiableAt) fun z ↦ ?_
  rw [(hasFDerivAt_coord 2 z).fderiv]
  simp [sirCoordCLM]

/-- Explicit algebraic recovery of `S` and `R` from `(I, dI/dt, N)` (Example 3, line 166):
when `β ≠ 0` and `i ≠ 0`, setting `s = ((di / i) + lam) / β` and `r = N - i - s` yields
`β * s * i - lam * i = di` and `s + i + r = N`, and `(s, r)` is uniquely determined. -/
theorem sir_algebraic_recovery {β lam i di N : ℝ} (hβ : β ≠ 0) (hi : i ≠ 0) :
    let s := ((di / i) + lam) / β
    let r := N - i - s
    (β * s * i - lam * i = di ∧ s + i + r = N) ∧
      ∀ s' r' : ℝ, β * s' * i - lam * i = di → s' + i + r' = N → s' = s ∧ r' = r := by
  dsimp only
  refine ⟨⟨?_, by ring⟩, fun s' r' hdi hN ↦ ?_⟩
  · field_simp
    ring
  · have hs' : s' = ((di / i) + lam) / β := by
      have h2 : s' * (β * i) = di + lam * i := by linarith
      have hβi : β * i ≠ 0 := mul_ne_zero hβ hi
      have h3 : s' = (di + lam * i) / (β * i) := eq_div_of_mul_eq hβi h2
      rw [h3]
      field_simp
    refine ⟨hs', by linarith⟩

end SIRDynamics

/-! ### 2. Lie Derivatives of `R`, Jacobians, and Bijectivity of `Φ` -/

section PhiEmbedding

/-- Differential embedding `Φ(S, I, R) = (R, lam * I, lam * (β * S * I - lam * I))` generated by
observing the recovered compartment `R(t)` (Section 3.1, line 315). -/
def sirPhi (β lam : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 2, lam * x 1, lam * (β * x 0 * x 1 - lam * x 1)]

@[simp]
theorem sirPhi_zero (β lam : ℝ) (x : Fin 3 → ℝ) :
    sirPhi β lam x 0 = x 2 :=
  rfl

@[simp]
theorem sirPhi_one (β lam : ℝ) (x : Fin 3 → ℝ) :
    sirPhi β lam x 1 = lam * x 1 :=
  rfl

@[simp]
theorem sirPhi_two (β lam : ℝ) (x : Fin 3 → ℝ) :
    sirPhi β lam x 2 = lam * (β * x 0 * x 1 - lam * x 1) :=
  rfl

/-- Zeroth Lie derivative of `R` along `sirField β lam`. -/
theorem lieDeriv_sirField_R_zero (β lam : ℝ) (x : Fin 3 → ℝ) :
    lieDeriv (sirField β lam) 0 (fun z ↦ z 2) x = x 2 :=
  rfl

/-- First Lie derivative of `R` along `sirField β lam` equals `lam * I`. -/
theorem lieDeriv_sirField_R_one (β lam : ℝ) (x : Fin 3 → ℝ) :
    lieDeriv (sirField β lam) 1 (fun z ↦ z 2) x = lam * x 1 := by
  rw [lieDeriv_succ, lieDeriv_zero, (hasFDerivAt_coord 2 x).fderiv]
  simp [sirCoordCLM]

/-- Second Lie derivative of `R` along `sirField β lam` equals `lam * (β * S * I - lam * I)`. -/
theorem lieDeriv_sirField_R_two (β lam : ℝ) (x : Fin 3 → ℝ) :
    lieDeriv (sirField β lam) 2 (fun z ↦ z 2) x = lam * (β * x 0 * x 1 - lam * x 1) := by
  rw [lieDeriv_succ]
  have h1 : HasFDerivAt (lieDeriv (sirField β lam) 1 (fun z ↦ z 2)) (lam • sirCoordCLM 1) x := by
    convert (hasFDerivAt_coord 1 x).const_mul lam using 1
    ext z
    exact lieDeriv_sirField_R_one β lam z
  rw [h1.fderiv]
  simp [sirCoordCLM]

/-- The second-order differential embedding of `R` along `sirField β lam` equals `sirPhi β lam`. -/
theorem diffEmbedding_sirField_R_eq_sirPhi (β lam : ℝ) :
    diffEmbedding (sirField β lam) (fun z ↦ z 2) 2 = sirPhi β lam := by
  ext x i
  fin_cases i
  · exact lieDeriv_sirField_R_zero β lam x
  · exact lieDeriv_sirField_R_one β lam x
  · exact lieDeriv_sirField_R_two β lam x

/-- Exact Jacobian matrix `∂Φ/∂(S, I, R)` of `sirPhi β lam`. -/
def sirPhiJacobian (β lam : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 1;
     0, lam, 0;
     lam * β * x 1, lam * (β * x 0 - lam), 0]

/-- Scaled Jacobian matrix `𝒥` written in Eq. `\ref{eq:jacobian}` (line 306) of the paper. -/
def sirPaperJacobian (β lam : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 1;
     0, 2 * lam, 0;
     4 * lam * β * x 1, 4 * lam * (β * x 0 - lam), 0]

/-- Continuous linear map on `Fin 3 → ℝ` represented by a `3 × 3` real matrix `J`. -/
noncomputable def sirMatrixCLM (J : Matrix (Fin 3) (Fin 3) ℝ) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    J i 0 • sirCoordCLM 0 + J i 1 • sirCoordCLM 1 + J i 2 • sirCoordCLM 2

/-- `sirPhiJacobian β lam x` is the exact Fréchet derivative matrix of `sirPhi β lam` at `x`. -/
theorem hasFDerivAt_sirPhi (β lam : ℝ) (x : Fin 3 → ℝ) :
    HasFDerivAt (sirPhi β lam) (sirMatrixCLM (sirPhiJacobian β lam x)) x := by
  dsimp only [sirMatrixCLM]
  rw [hasFDerivAt_pi]
  intro i
  fin_cases i
  · have heq_df : (sirPhiJacobian β lam x ⟨0, by omega⟩ 0 • sirCoordCLM 0 +
        sirPhiJacobian β lam x ⟨0, by omega⟩ 1 • sirCoordCLM 1 +
        sirPhiJacobian β lam x ⟨0, by omega⟩ 2 • sirCoordCLM 2) = sirCoordCLM 2 := by
      ext v
      simp [Fin.zero_eta, sirPhiJacobian, sirCoordCLM]
    rw [heq_df]
    exact hasFDerivAt_coord 2 x
  · have heq_df : (sirPhiJacobian β lam x ⟨1, by omega⟩ 0 • sirCoordCLM 0 +
        sirPhiJacobian β lam x ⟨1, by omega⟩ 1 • sirCoordCLM 1 +
        sirPhiJacobian β lam x ⟨1, by omega⟩ 2 • sirCoordCLM 2) = lam • sirCoordCLM 1 := by
      ext v
      simp [Fin.mk_one, sirPhiJacobian, sirCoordCLM]
    rw [heq_df]
    exact (hasFDerivAt_coord 1 x).const_mul lam
  · have hprod : HasFDerivAt (fun z : Fin 3 → ℝ ↦ z 0 * z 1)
        (x 0 • sirCoordCLM 1 + x 1 • sirCoordCLM 0) x := by
      have hm := (hasFDerivAt_coord 0 x).mul (hasFDerivAt_coord 1 x)
      convert hm using 1
    have hinner : HasFDerivAt (fun z : Fin 3 → ℝ ↦ β * (z 0 * z 1) - lam * z 1)
        (β • (x 0 • sirCoordCLM 1 + x 1 • sirCoordCLM 0) - lam • sirCoordCLM 1) x :=
      (hprod.const_mul β).sub ((hasFDerivAt_coord 1 x).const_mul lam)
    have houter : HasFDerivAt (fun z : Fin 3 → ℝ ↦ lam * (β * (z 0 * z 1) - lam * z 1))
        (lam • (β • (x 0 • sirCoordCLM 1 + x 1 • sirCoordCLM 0) - lam • sirCoordCLM 1)) x :=
      hinner.const_mul lam
    have heq_fn : (fun z : Fin 3 → ℝ ↦ sirPhi β lam z ⟨2, by omega⟩) =
        fun z : Fin 3 → ℝ ↦ lam * (β * (z 0 * z 1) - lam * z 1) := by
      ext z
      simp only [Fin.reduceFinMk, sirPhi_two, mul_assoc]
    have heq_df : (sirPhiJacobian β lam x ⟨2, by omega⟩ 0 • sirCoordCLM 0 +
        sirPhiJacobian β lam x ⟨2, by omega⟩ 1 • sirCoordCLM 1 +
        sirPhiJacobian β lam x ⟨2, by omega⟩ 2 • sirCoordCLM 2) =
        lam • (β • (x 0 • sirCoordCLM 1 + x 1 • sirCoordCLM 0) - lam • sirCoordCLM 1) := by
      ext v
      simp only [Fin.reduceFinMk, sirPhiJacobian, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        sirCoordCLM, ContinuousLinearMap.proj_apply, sub_apply, smul_apply, add_apply, smul_eq_mul]
      ring
    rw [heq_fn, heq_df]
    exact houter

/-- Determinant of the exact Jacobian `sirPhiJacobian β lam x`. -/
theorem det_sirPhiJacobian (β lam : ℝ) (x : Fin 3 → ℝ) :
    Matrix.det (sirPhiJacobian β lam x) = -lam ^ 2 * β * x 1 := by
  rw [Matrix.det_fin_three]
  simp only [sirPhiJacobian, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Determinant of the paper's Jacobian `sirPaperJacobian β lam x` (Eq. `\ref{eq:jacobian}`). -/
theorem det_sirPaperJacobian (β lam : ℝ) (x : Fin 3 → ℝ) :
    Matrix.det (sirPaperJacobian β lam x) = -8 * lam ^ 2 * β * x 1 := by
  rw [Matrix.det_fin_three]
  simp only [sirPaperJacobian, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- `sirPhiJacobian β lam x` has invertible determinant whenever `β ≠ 0`, `lam ≠ 0`, and
`x 1 ≠ 0`. -/
theorem isUnit_det_sirPhiJacobian {β lam : ℝ} {x : Fin 3 → ℝ}
    (hβ : β ≠ 0) (hlam : lam ≠ 0) (hx1 : x 1 ≠ 0) :
    IsUnit (Matrix.det (sirPhiJacobian β lam x)) := by
  rw [det_sirPhiJacobian, isUnit_iff_ne_zero]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hlam)) hβ) hx1

/-- `sirPaperJacobian β lam x` has invertible determinant whenever `β ≠ 0`, `lam ≠ 0`, and
`x 1 ≠ 0` (line 313). -/
theorem isUnit_det_sirPaperJacobian {β lam : ℝ} {x : Fin 3 → ℝ}
    (hβ : β ≠ 0) (hlam : lam ≠ 0) (hx1 : x 1 ≠ 0) :
    IsUnit (Matrix.det (sirPaperJacobian β lam x)) := by
  rw [det_sirPaperJacobian, isUnit_iff_ne_zero]
  have h8 : (-8 : ℝ) ≠ 0 := by norm_num
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h8 (pow_ne_zero 2 hlam)) hβ) hx1

/-- Explicit inverse `Φ⁻¹(a, b, c) = (c / (β * b) + lam / β, b / lam, a)` of `sirPhi β lam` on
`{y | y 1 ≠ 0}` (Section 3.1, line 330). -/
noncomputable def sirPhiInv (β lam : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![y 2 / (β * y 1) + lam / β, y 1 / lam, y 0]

@[simp]
theorem sirPhiInv_zero (β lam : ℝ) (y : Fin 3 → ℝ) :
    sirPhiInv β lam y 0 = y 2 / (β * y 1) + lam / β :=
  rfl

@[simp]
theorem sirPhiInv_one (β lam : ℝ) (y : Fin 3 → ℝ) :
    sirPhiInv β lam y 1 = y 1 / lam :=
  rfl

@[simp]
theorem sirPhiInv_two (β lam : ℝ) (y : Fin 3 → ℝ) :
    sirPhiInv β lam y 2 = y 0 :=
  rfl

/-- Left inverse property `sirPhiInv β lam (sirPhi β lam x) = x` when `β ≠ 0`, `lam ≠ 0`, and
`x 1 ≠ 0`. -/
theorem sirPhiInv_sirPhi {β lam : ℝ} {x : Fin 3 → ℝ}
    (hβ : β ≠ 0) (hlam : lam ≠ 0) (hx1 : x 1 ≠ 0) :
    sirPhiInv β lam (sirPhi β lam x) = x := by
  ext i
  fin_cases i
  · dsimp only [sirPhiInv, sirPhi, Fin.zero_eta]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp
    ring
  · dsimp only [sirPhiInv, sirPhi, Fin.mk_one]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp
  · rfl

/-- Right inverse property `sirPhi β lam (sirPhiInv β lam y) = y` when `β ≠ 0`, `lam ≠ 0`, and
`y 1 ≠ 0`. -/
theorem sirPhi_sirPhiInv {β lam : ℝ} {y : Fin 3 → ℝ}
    (hβ : β ≠ 0) (hlam : lam ≠ 0) (hy1 : y 1 ≠ 0) :
    sirPhi β lam (sirPhiInv β lam y) = y := by
  ext i
  fin_cases i
  · rfl
  · dsimp only [sirPhi, sirPhiInv, Fin.mk_one]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp
  · dsimp only [sirPhi, sirPhiInv, Fin.reduceFinMk]
    simp only [Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp
    ring

/-- Bijectivity of `sirPhi β lam` from `{x | x 1 ≠ 0}` onto `{y | y 1 ≠ 0}` for `β ≠ 0` and
`lam ≠ 0` (Section 3.1, lines 315–332). -/
theorem sirPhi_bijOn {β lam : ℝ} (hβ : β ≠ 0) (hlam : lam ≠ 0) :
    Set.BijOn (sirPhi β lam) {x : Fin 3 → ℝ | x 1 ≠ 0} {y : Fin 3 → ℝ | y 1 ≠ 0} := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [mem_ofPred_eq, sirPhi_one] at hx ⊢
    exact mul_ne_zero hlam hx
  · intro x₁ hx₁ x₂ hx₂ heq
    have h1 := congrArg (sirPhiInv β lam) heq
    rwa [sirPhiInv_sirPhi hβ hlam hx₁, sirPhiInv_sirPhi hβ hlam hx₂] at h1
  · intro y hy
    refine ⟨sirPhiInv β lam y, ?_, sirPhi_sirPhiInv hβ hlam hy⟩
    simp only [mem_ofPred_eq, sirPhiInv_one] at hy ⊢
    exact div_ne_zero hy hlam

/-- Observing `R(t)` renders `sirField β lam` observable on `{x | x 1 ≠ 0}` whenever `β ≠ 0` and
`lam ≠ 0`. -/
theorem isObservableOn_sirField_R {β lam : ℝ} (hβ : β ≠ 0) (hlam : lam ≠ 0)
    {sol : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)}
    (hinit : ∀ x₀ ∈ {x : Fin 3 → ℝ | x 1 ≠ 0}, sol x₀ 0 = x₀)
    (htraj : ∀ x₀ ∈ {x : Fin 3 → ℝ | x 1 ≠ 0}, IsTrajectory (sirField β lam) (sol x₀)) :
    IsObservableOn sol (fun z ↦ z 2) {x : Fin 3 → ℝ | x 1 ≠ 0} := by
  have hdiff : ∀ m ≤ 2, Differentiable ℝ (lieDeriv (sirField β lam) m (fun z ↦ z 2)) := by
    intro m hm x
    have hphi : DifferentiableAt ℝ (sirPhi β lam) x :=
      (hasFDerivAt_sirPhi β lam x).differentiableAt
    have hcomp : DifferentiableAt ℝ
        (fun z : Fin 3 → ℝ ↦ sirPhi β lam z ⟨m, Nat.lt_succ_of_le hm⟩) x :=
      (differentiableAt_pi.mp hphi) ⟨m, Nat.lt_succ_of_le hm⟩
    convert hcomp using 1
    ext z
    exact congrFun (congrFun (diffEmbedding_sirField_R_eq_sirPhi β lam) z)
      ⟨m, Nat.lt_succ_of_le hm⟩
  refine isObservableOn_of_injOn_diffEmbedding hinit htraj hdiff
    (fun m hm ↦ (hdiff m hm).continuous) ?_
  rw [diffEmbedding_sirField_R_eq_sirPhi]
  exact (sirPhi_bijOn hβ hlam).injOn

end PhiEmbedding

/-! ### 3. Unreduced vs. Conserved-Quantity Reduced `I`-Embeddings -/

section PsiEmbedding

/-- Differential embedding `Ψ(S, I, R) = (I, dI/dt, d²I/dt²)` generated by observing the infected
compartment `I(t)` (Section 3.1, line 336). -/
def sirPsi (β lam : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 1, β * x 0 * x 1 - lam * x 1, (β * x 0 - lam) ^ 2 * x 1 - β ^ 2 * x 0 * x 1 ^ 2]

@[simp]
theorem sirPsi_zero (β lam : ℝ) (x : Fin 3 → ℝ) :
    sirPsi β lam x 0 = x 1 :=
  rfl

@[simp]
theorem sirPsi_one (β lam : ℝ) (x : Fin 3 → ℝ) :
    sirPsi β lam x 1 = β * x 0 * x 1 - lam * x 1 :=
  rfl

@[simp]
theorem sirPsi_two (β lam : ℝ) (x : Fin 3 → ℝ) :
    sirPsi β lam x 2 = (β * x 0 - lam) ^ 2 * x 1 - β ^ 2 * x 0 * x 1 ^ 2 :=
  rfl

/-- Zeroth Lie derivative of `I` along `sirField β lam`. -/
theorem lieDeriv_sirField_I_zero (β lam : ℝ) (x : Fin 3 → ℝ) :
    lieDeriv (sirField β lam) 0 (fun z ↦ z 1) x = x 1 :=
  rfl

/-- First Lie derivative of `I` along `sirField β lam` equals `β * S * I - lam * I`. -/
theorem lieDeriv_sirField_I_one (β lam : ℝ) (x : Fin 3 → ℝ) :
    lieDeriv (sirField β lam) 1 (fun z ↦ z 1) x = β * x 0 * x 1 - lam * x 1 := by
  rw [lieDeriv_succ, lieDeriv_zero, (hasFDerivAt_coord 1 x).fderiv]
  simp [sirCoordCLM]

/-- Second Lie derivative of `I` along `sirField β lam` equals
`(β * S - lam) ^ 2 * I - β ^ 2 * S * I ^ 2`. -/
theorem lieDeriv_sirField_I_two (β lam : ℝ) (x : Fin 3 → ℝ) :
    lieDeriv (sirField β lam) 2 (fun z ↦ z 1) x =
      (β * x 0 - lam) ^ 2 * x 1 - β ^ 2 * x 0 * x 1 ^ 2 := by
  rw [lieDeriv_succ]
  have h1_eq : lieDeriv (sirField β lam) 1 (fun z ↦ z 1) =
      fun z : Fin 3 → ℝ ↦ β * (z 0 * z 1) - lam * z 1 := by
    ext z
    simp only [lieDeriv_sirField_I_one]
    ring
  have hprod : HasFDerivAt (fun z : Fin 3 → ℝ ↦ z 0 * z 1)
      (x 0 • sirCoordCLM 1 + x 1 • sirCoordCLM 0) x := by
    have hm := (hasFDerivAt_coord 0 x).mul (hasFDerivAt_coord 1 x)
    convert hm using 1
  have hdiff1 : HasFDerivAt (lieDeriv (sirField β lam) 1 (fun z ↦ z 1))
      (β • (x 0 • sirCoordCLM 1 + x 1 • sirCoordCLM 0) - lam • sirCoordCLM 1) x := by
    rw [h1_eq]
    exact (hprod.const_mul β).sub ((hasFDerivAt_coord 1 x).const_mul lam)
  rw [hdiff1.fderiv]
  simp only [sirCoordCLM, sub_apply, smul_apply, add_apply,
    ContinuousLinearMap.proj_apply, sirField_zero, sirField_one, smul_eq_mul]
  ring

/-- The second-order differential embedding of `I` along `sirField β lam` equals `sirPsi β lam`. -/
theorem diffEmbedding_sirField_I_eq_sirPsi (β lam : ℝ) :
    diffEmbedding (sirField β lam) (fun z ↦ z 1) 2 = sirPsi β lam := by
  ext x i
  fin_cases i
  · exact lieDeriv_sirField_I_zero β lam x
  · exact lieDeriv_sirField_I_one β lam x
  · exact lieDeriv_sirField_I_two β lam x

/-- `sirPsi β lam` is independent of the third coordinate `R`. -/
theorem sirPsi_eq_of_eq_zero_one (β lam : ℝ) {x y : Fin 3 → ℝ}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    sirPsi β lam x = sirPsi β lam y := by
  ext i
  fin_cases i <;> simp [h0, h1]

/-- `sirPsi β lam` fails to be injective on `ℝ³` (line 336): distinct states differing only in `R`
have identical images. -/
theorem not_injective_sirPsi (β lam : ℝ) :
    ¬ Function.Injective (sirPsi β lam) := by
  intro hinj
  have heq : sirPsi β lam ![0, 0, 0] = sirPsi β lam ![0, 0, 1] :=
    sirPsi_eq_of_eq_zero_one β lam rfl rfl
  have h01 : (![0, 0, 0] : Fin 3 → ℝ) = ![0, 0, 1] := hinj heq
  have h2 : (0 : ℝ) = 1 := congrFun h01 2
  norm_num at h2

/-- Shifting the recovered compartment `R` by a constant `c` preserves trajectories of
`sirField β lam` while leaving `(S(t), I(t))` unchanged. -/
theorem sirField_shift_R_isTrajectory {β lam : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : IsTrajectory (sirField β lam) x) (c : ℝ) :
    IsTrajectory (sirField β lam) (fun t ↦ ![x t 0, x t 1, x t 2 + c]) := by
  intro t ht
  rw [hasDerivAt_iff_hasFDerivAt]
  have hf : ContinuousLinearMap.toSpanSingleton ℝ
      (sirField β lam ![x t 0, x t 1, x t 2 + c]) =
      ContinuousLinearMap.pi fun i : Fin 3 ↦
        ContinuousLinearMap.toSpanSingleton ℝ (sirField β lam (x t) i) := by
    refine ContinuousLinearMap.ext fun v ↦ funext fun i ↦ ?_
    fin_cases i <;> simp [sirField]
  rw [hf, hasFDerivAt_pi]
  intro i
  have hxi : HasFDerivAt (fun s ↦ x s i)
      (ContinuousLinearMap.toSpanSingleton ℝ (sirField β lam (x t) i)) t := by
    have hcomp := (hasFDerivAt_coord i (x t)).comp t (hasDerivAt_iff_hasFDerivAt.mp (hx t ht))
    have hdf : (sirCoordCLM i ∘L ContinuousLinearMap.toSpanSingleton ℝ (sirField β lam (x t))) =
        ContinuousLinearMap.toSpanSingleton ℝ (sirField β lam (x t) i) := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [sirCoordCLM]
    rwa [hdf] at hcomp
  fin_cases i
  · exact hxi
  · exact hxi
  · exact hxi.add_const c

/-- Every disease-free state `x₀` (`x₀ 1 = 0`) is an equilibrium of `sirField β lam`, so the
equilibrium flow `fun x₀ _ ↦ x₀` is a trajectory family on `{x | x 1 = 0}` that is not
observable via `I(t)`. -/
theorem not_isObservableOn_sirField_I_equilibria (β lam : ℝ) :
    (∀ x₀ ∈ {x : Fin 3 → ℝ | x 1 = 0}, IsTrajectory (sirField β lam) (fun _ : ℝ ↦ x₀)) ∧
      ¬ IsObservableOn (fun x₀ (_ : ℝ) ↦ x₀) (fun z : Fin 3 → ℝ ↦ z 1)
        {x : Fin 3 → ℝ | x 1 = 0} := by
  refine ⟨fun x₀ hx₀ t _ ↦ ?_, fun hobs ↦ ?_⟩
  · change x₀ 1 = 0 at hx₀
    have hzero : sirField β lam x₀ = 0 := by
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, sirField_zero, hx₀, mul_zero, Pi.zero_apply]
      · simp only [Fin.mk_one, sirField_one, hx₀, mul_zero, sub_self, Pi.zero_apply]
      · simp only [Fin.reduceFinMk, sirField_two, hx₀, mul_zero, Pi.zero_apply]
    rw [hzero]
    exact hasDerivAt_const t x₀
  · have hmem0 : (![0, 0, 0] : Fin 3 → ℝ) ∈ {x : Fin 3 → ℝ | x 1 = 0} := by simp
    have hmem1 : (![0, 0, 1] : Fin 3 → ℝ) ∈ {x : Fin 3 → ℝ | x 1 = 0} := by simp
    have h01 : (![0, 0, 0] : Fin 3 → ℝ) = ![0, 0, 1] := hobs hmem0 hmem1 rfl
    have h2 : (0 : ℝ) = 1 := congrFun h01 2
    norm_num at h2

/-- On each conserved-quantity level set `{x | sirTotalPop x = N ∧ x 1 ≠ 0}`, `sirPsi β lam` is
injective whenever `β ≠ 0`. -/
theorem sirPsi_injOn_levelSet {β : ℝ} (hβ : β ≠ 0) (lam N : ℝ) :
    Set.InjOn (sirPsi β lam) {x : Fin 3 → ℝ | sirTotalPop x = N ∧ x 1 ≠ 0} := by
  rintro x ⟨hxN, hx1⟩ y ⟨hyN, _⟩ heq
  have h1 : x 1 = y 1 := congrFun heq 0
  have h2 : β * x 0 * x 1 - lam * x 1 = β * y 0 * y 1 - lam * y 1 := congrFun heq 1
  rw [← h1] at h2
  have h0 : x 0 = y 0 := by
    have hmul : (β * x 1) * (x 0 - y 0) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hβx | hdiff
    · exact absurd hβx (mul_ne_zero hβ hx1)
    · exact sub_eq_zero.mp hdiff
  have h2' : x 2 = y 2 := by
    simp only [sirTotalPop_apply] at hxN hyN
    linarith
  ext i
  fin_cases i <;> assumption

/-- Knowing the conserved total population `N` renders `sirField β lam` observable from `I(t)` on
each level set `{x | sirTotalPop x = N ∧ x 1 ≠ 0}` whenever `β ≠ 0`. -/
theorem isObservableOn_sirField_I_levelSet {β : ℝ} (hβ : β ≠ 0) (lam N : ℝ)
    {sol : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)}
    (hinit : ∀ x₀ ∈ {x : Fin 3 → ℝ | sirTotalPop x = N ∧ x 1 ≠ 0}, sol x₀ 0 = x₀)
    (htraj : ∀ x₀ ∈ {x : Fin 3 → ℝ | sirTotalPop x = N ∧ x 1 ≠ 0},
      IsTrajectory (sirField β lam) (sol x₀)) :
    IsObservableOn sol (fun z ↦ z 1) {x : Fin 3 → ℝ | sirTotalPop x = N ∧ x 1 ≠ 0} := by
  have hdiff : ∀ m ≤ 2, Differentiable ℝ (lieDeriv (sirField β lam) m (fun z ↦ z 1)) := by
    intro m hm x
    have h0 : DifferentiableAt ℝ (fun z : Fin 3 → ℝ ↦ z 0) x :=
      (hasFDerivAt_coord 0 x).differentiableAt
    have h1coord : DifferentiableAt ℝ (fun z : Fin 3 → ℝ ↦ z 1) x :=
      (hasFDerivAt_coord 1 x).differentiableAt
    have hprod : DifferentiableAt ℝ (fun z : Fin 3 → ℝ ↦ z 0 * z 1) x := h0.mul h1coord
    have h1 : DifferentiableAt ℝ (fun z : Fin 3 → ℝ ↦ β * z 0 * z 1 - lam * z 1) x := by
      have ha : DifferentiableAt ℝ (fun z : Fin 3 → ℝ ↦ β * (z 0 * z 1)) x := hprod.const_mul β
      have hb : DifferentiableAt ℝ (fun z : Fin 3 → ℝ ↦ lam * z 1) x := h1coord.const_mul lam
      convert ha.sub hb using 1
      ext z
      simp [mul_assoc]
    have hlin : DifferentiableAt ℝ (fun z : Fin 3 → ℝ ↦ β * z 0 - lam) x := by
      convert (h0.const_mul β).sub (differentiableAt_const lam) using 1
    have h2 : DifferentiableAt ℝ
        (fun z : Fin 3 → ℝ ↦ (β * z 0 - lam) ^ 2 * z 1 - β ^ 2 * z 0 * z 1 ^ 2) x := by
      have ha : DifferentiableAt ℝ (fun z : Fin 3 → ℝ ↦ (β * z 0 - lam) * (β * z 0 - lam)) x :=
        hlin.mul hlin
      have hb : DifferentiableAt ℝ (fun z : Fin 3 → ℝ ↦ z 1 * z 1) x := h1coord.mul h1coord
      have ht1 : DifferentiableAt ℝ
          (fun z : Fin 3 → ℝ ↦ ((β * z 0 - lam) * (β * z 0 - lam)) * z 1) x := ha.mul h1coord
      have ht2 : DifferentiableAt ℝ (fun z : Fin 3 → ℝ ↦ β ^ 2 * (z 0 * (z 1 * z 1))) x :=
        (h0.mul hb).const_mul (β ^ 2)
      convert ht1.sub ht2 using 1
      ext z
      simp only [Pi.sub_apply]
      ring
    have hpsi : DifferentiableAt ℝ (sirPsi β lam) x := by
      rw [differentiableAt_pi]
      intro i
      fin_cases i
      · exact h1coord
      · exact h1
      · exact h2
    have hcomp : DifferentiableAt ℝ
        (fun z : Fin 3 → ℝ ↦ sirPsi β lam z ⟨m, Nat.lt_succ_of_le hm⟩) x :=
      (differentiableAt_pi.mp hpsi) ⟨m, Nat.lt_succ_of_le hm⟩
    convert hcomp using 1
    ext z
    exact congrFun (congrFun (diffEmbedding_sirField_I_eq_sirPsi β lam) z)
      ⟨m, Nat.lt_succ_of_le hm⟩
  refine isObservableOn_of_injOn_diffEmbedding hinit htraj hdiff
    (fun m hm ↦ (hdiff m hm).continuous) ?_
  rw [diffEmbedding_sirField_I_eq_sirPsi]
  exact sirPsi_injOn_levelSet hβ lam N

/-- Conserved-quantity reduced SIR vector field obtained by substituting `I = N - S - R`
(Section 3.1, lines 340–342). -/
def sirReducedIField (β lam N : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-β * x 0 * (N - x 0 - x 2), (β * x 0 - lam) * (N - x 0 - x 2), lam * (N - x 0 - x 2)]

@[simp]
theorem sirReducedIField_zero (β lam N : ℝ) (x : Fin 3 → ℝ) :
    sirReducedIField β lam N x 0 = -β * x 0 * (N - x 0 - x 2) :=
  rfl

@[simp]
theorem sirReducedIField_one (β lam N : ℝ) (x : Fin 3 → ℝ) :
    sirReducedIField β lam N x 1 = (β * x 0 - lam) * (N - x 0 - x 2) :=
  rfl

@[simp]
theorem sirReducedIField_two (β lam N : ℝ) (x : Fin 3 → ℝ) :
    sirReducedIField β lam N x 2 = lam * (N - x 0 - x 2) :=
  rfl

/-- `sirReducedIField β lam N` agrees with `sirField β lam` on the level set `sirTotalPop x = N`. -/
theorem sirReducedIField_eq_sirField_of_totalPop {β lam N : ℝ} {x : Fin 3 → ℝ}
    (hxN : sirTotalPop x = N) :
    sirReducedIField β lam N x = sirField β lam x := by
  have hx1 : N - x 0 - x 2 = x 1 := by
    simp only [sirTotalPop_apply] at hxN
    linarith
  ext i
  fin_cases i
  · simp [hx1]
  · simp [hx1]; ring
  · simp [hx1]

/-- Conserved-quantity reduced differential embedding `Ψ` obtained by substituting `I = N - S - R`
in the second and third components (Section 3.1, lines 346–350). -/
def sirPsiReduced (β lam N : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 1, (β * x 0 - lam) * (N - x 0 - x 2),
    (β * x 0 - lam) ^ 2 * (N - x 0 - x 2) - β ^ 2 * x 0 * (N - x 0 - x 2) ^ 2]

@[simp]
theorem sirPsiReduced_zero (β lam N : ℝ) (x : Fin 3 → ℝ) :
    sirPsiReduced β lam N x 0 = x 1 :=
  rfl

@[simp]
theorem sirPsiReduced_one (β lam N : ℝ) (x : Fin 3 → ℝ) :
    sirPsiReduced β lam N x 1 = (β * x 0 - lam) * (N - x 0 - x 2) :=
  rfl

@[simp]
theorem sirPsiReduced_two (β lam N : ℝ) (x : Fin 3 → ℝ) :
    sirPsiReduced β lam N x 2 =
      (β * x 0 - lam) ^ 2 * (N - x 0 - x 2) - β ^ 2 * x 0 * (N - x 0 - x 2) ^ 2 :=
  rfl

/-- `sirPsiReduced β lam N` agrees with `sirPsi β lam` on the level set `sirTotalPop x = N`. -/
theorem sirPsiReduced_eq_sirPsi_of_totalPop {β lam N : ℝ} {x : Fin 3 → ℝ}
    (hxN : sirTotalPop x = N) :
    sirPsiReduced β lam N x = sirPsi β lam x := by
  have hx1 : N - x 0 - x 2 = x 1 := by
    simp only [sirTotalPop_apply] at hxN
    linarith
  ext i
  fin_cases i
  · simp
  · simp [hx1]; ring
  · simp [hx1]

/-- Exact Jacobian matrix `∂Ψ/∂(S, I, R)` of `sirPsiReduced β lam N`
(Eq. `\ref{eq:jacobian_embedding}`, lines 354–361). -/
def sirPsiReducedJacobian (β lam N : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0;
     β * (N - 2 * x 0 - x 2) + lam, 0, lam - β * x 0;
     (β * x 0 - lam) * (2 * β * (N - x 0 - x 2) - β * x 0 + lam) +
       β ^ 2 * (N - x 0 - x 2) * (3 * x 0 + x 2 - N),
     0,
     -(β * x 0 - lam) ^ 2 + 2 * β ^ 2 * x 0 * (N - x 0 - x 2)]

/-- `sirPsiReducedJacobian β lam N x` is the exact Fréchet derivative matrix of
`sirPsiReduced β lam N` at `x`. -/
theorem hasFDerivAt_sirPsiReduced (β lam N : ℝ) (x : Fin 3 → ℝ) :
    HasFDerivAt (sirPsiReduced β lam N) (sirMatrixCLM (sirPsiReducedJacobian β lam N x)) x := by
  dsimp only [sirMatrixCLM]
  rw [hasFDerivAt_pi]
  intro i
  set L1 : (Fin 3 → ℝ) →L[ℝ] ℝ := β • sirCoordCLM 0
  set L2 : (Fin 3 → ℝ) →L[ℝ] ℝ := -sirCoordCLM 0 - sirCoordCLM 2
  have h1 : HasFDerivAt (fun z : Fin 3 → ℝ ↦ β * z 0 - lam) L1 x := by
    have hraw := ((hasFDerivAt_coord 0 x).const_mul β).sub (hasFDerivAt_const lam x)
    have hfn : ((fun z : Fin 3 → ℝ ↦ β * z 0) - fun _ : Fin 3 → ℝ ↦ lam) =
        fun z : Fin 3 → ℝ ↦ β * z 0 - lam := rfl
    have hdf : (β • sirCoordCLM 0 - (0 : (Fin 3 → ℝ) →L[ℝ] ℝ)) = L1 := by simp [L1]
    rwa [hfn, hdf] at hraw
  have h2 : HasFDerivAt (fun z : Fin 3 → ℝ ↦ N - z 0 - z 2) L2 x := by
    have hraw := ((hasFDerivAt_const N x).sub (hasFDerivAt_coord 0 x)).sub (hasFDerivAt_coord 2 x)
    have hfn : (((fun _ : Fin 3 → ℝ ↦ N) - fun z : Fin 3 → ℝ ↦ z 0) -
        fun z : Fin 3 → ℝ ↦ z 2) = fun z : Fin 3 → ℝ ↦ N - z 0 - z 2 := rfl
    have hdf : (((0 : (Fin 3 → ℝ) →L[ℝ] ℝ) - sirCoordCLM 0) - sirCoordCLM 2) = L2 := by
      simp [L2]
    rwa [hfn, hdf] at hraw
  fin_cases i
  · have heq_df : (sirPsiReducedJacobian β lam N x ⟨0, by omega⟩ 0 • sirCoordCLM 0 +
        sirPsiReducedJacobian β lam N x ⟨0, by omega⟩ 1 • sirCoordCLM 1 +
        sirPsiReducedJacobian β lam N x ⟨0, by omega⟩ 2 • sirCoordCLM 2) = sirCoordCLM 1 := by
      ext v
      simp [Fin.zero_eta, sirPsiReducedJacobian, sirCoordCLM]
    rw [heq_df]
    exact hasFDerivAt_coord 1 x
  · have heq_df : (sirPsiReducedJacobian β lam N x ⟨1, by omega⟩ 0 • sirCoordCLM 0 +
        sirPsiReducedJacobian β lam N x ⟨1, by omega⟩ 1 • sirCoordCLM 1 +
        sirPsiReducedJacobian β lam N x ⟨1, by omega⟩ 2 • sirCoordCLM 2) =
        ((β * x 0 - lam) • L2 + (N - x 0 - x 2) • L1) := by
      ext v
      simp only [Fin.mk_one, sirPsiReducedJacobian, Matrix.of_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        L1, L2, sirCoordCLM, ContinuousLinearMap.proj_apply,
        add_apply, smul_apply, sub_apply, neg_apply, smul_eq_mul]
      ring
    rw [heq_df]
    exact h1.mul h2
  · have h1sq : HasFDerivAt (fun z : Fin 3 → ℝ ↦ (β * z 0 - lam) ^ 2)
        ((2 * (β * x 0 - lam)) • L1) x := by
      have hraw := h1.mul h1
      have hfn : ((fun z : Fin 3 → ℝ ↦ β * z 0 - lam) * fun z : Fin 3 → ℝ ↦ β * z 0 - lam) =
          fun z : Fin 3 → ℝ ↦ (β * z 0 - lam) ^ 2 := by
        ext z
        simp only [Pi.mul_apply, sq]
      have hdf : ((β * x 0 - lam) • L1 + (β * x 0 - lam) • L1) =
          (2 * (β * x 0 - lam)) • L1 := by
        ext v
        simp only [add_apply, smul_apply, smul_eq_mul]
        ring
      rwa [hfn, hdf] at hraw
    have h2sq : HasFDerivAt (fun z : Fin 3 → ℝ ↦ (N - z 0 - z 2) ^ 2)
        ((2 * (N - x 0 - x 2)) • L2) x := by
      have hraw := h2.mul h2
      have hfn : ((fun z : Fin 3 → ℝ ↦ N - z 0 - z 2) * fun z : Fin 3 → ℝ ↦ N - z 0 - z 2) =
          fun z : Fin 3 → ℝ ↦ (N - z 0 - z 2) ^ 2 := by
        ext z
        simp only [Pi.mul_apply, sq]
      have hdf : ((N - x 0 - x 2) • L2 + (N - x 0 - x 2) • L2) =
          (2 * (N - x 0 - x 2)) • L2 := by
        ext v
        simp only [add_apply, smul_apply, smul_eq_mul]
        ring
      rwa [hfn, hdf] at hraw
    have hterm1 : HasFDerivAt (fun z : Fin 3 → ℝ ↦ (β * z 0 - lam) ^ 2 * (N - z 0 - z 2))
        ((β * x 0 - lam) ^ 2 • L2 + (N - x 0 - x 2) • ((2 * (β * x 0 - lam)) • L1)) x :=
      h1sq.mul h2
    have hterm2 : HasFDerivAt (fun z : Fin 3 → ℝ ↦ β ^ 2 * (z 0 * (N - z 0 - z 2) ^ 2))
        (β ^ 2 • (x 0 • ((2 * (N - x 0 - x 2)) • L2) + (N - x 0 - x 2) ^ 2 • sirCoordCLM 0)) x :=
      ((hasFDerivAt_coord 0 x).mul h2sq).const_mul (β ^ 2)
    have hdiff : HasFDerivAt
        (fun z : Fin 3 → ℝ ↦
          (β * z 0 - lam) ^ 2 * (N - z 0 - z 2) - β ^ 2 * z 0 * (N - z 0 - z 2) ^ 2)
        (((β * x 0 - lam) ^ 2 • L2 + (N - x 0 - x 2) • ((2 * (β * x 0 - lam)) • L1)) -
          β ^ 2 •
            (x 0 • ((2 * (N - x 0 - x 2)) • L2) + (N - x 0 - x 2) ^ 2 • sirCoordCLM 0)) x := by
      have hraw := hterm1.sub hterm2
      have hfn : ((fun z : Fin 3 → ℝ ↦ (β * z 0 - lam) ^ 2 * (N - z 0 - z 2)) -
          fun z : Fin 3 → ℝ ↦ β ^ 2 * (z 0 * (N - z 0 - z 2) ^ 2)) =
          fun z : Fin 3 → ℝ ↦
            (β * z 0 - lam) ^ 2 * (N - z 0 - z 2) - β ^ 2 * z 0 * (N - z 0 - z 2) ^ 2 := by
        ext z
        simp only [Pi.sub_apply, mul_assoc]
      rwa [hfn] at hraw
    have heq_df : (sirPsiReducedJacobian β lam N x ⟨2, by omega⟩ 0 • sirCoordCLM 0 +
        sirPsiReducedJacobian β lam N x ⟨2, by omega⟩ 1 • sirCoordCLM 1 +
        sirPsiReducedJacobian β lam N x ⟨2, by omega⟩ 2 • sirCoordCLM 2) =
        (((β * x 0 - lam) ^ 2 • L2 + (N - x 0 - x 2) • ((2 * (β * x 0 - lam)) • L1)) -
          β ^ 2 • (x 0 • ((2 * (N - x 0 - x 2)) • L2) +
            (N - x 0 - x 2) ^ 2 • sirCoordCLM 0)) := by
      ext v
      simp only [Fin.reduceFinMk, sirPsiReducedJacobian, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        L1, L2, sirCoordCLM, ContinuousLinearMap.proj_apply,
        sub_apply, add_apply, smul_apply, neg_apply, smul_eq_mul]
      ring
    rw [heq_df]
    exact hdiff

/-- Exact determinant of `sirPsiReducedJacobian β lam N x`. -/
theorem det_sirPsiReducedJacobian (β lam N : ℝ) (x : Fin 3 → ℝ) :
    Matrix.det (sirPsiReducedJacobian β lam N x) =
      -β * (N - x 0 - x 2) *
        ((β * x 0 - lam) ^ 2 + β * (N - x 0 - x 2) * (β * x 0 + lam)) := by
  rw [Matrix.det_fin_three]
  simp only [sirPsiReducedJacobian, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- In the positive epidemic regime (`β > 0`, `lam > 0`, `S ≥ 0`, `I = N - S - R > 0`),
`sirPsiReducedJacobian β lam N x` has strictly negative (hence invertible) determinant. -/
theorem isUnit_det_sirPsiReducedJacobian_pos {β lam N : ℝ} {x : Fin 3 → ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hS : 0 ≤ x 0) (hI : 0 < N - x 0 - x 2) :
    IsUnit (Matrix.det (sirPsiReducedJacobian β lam N x)) := by
  rw [det_sirPsiReducedJacobian, isUnit_iff_ne_zero]
  have h1 : 0 ≤ (β * x 0 - lam) ^ 2 := sq_nonneg _
  have h2 : 0 < β * (N - x 0 - x 2) * (β * x 0 + lam) := by
    have : 0 < β * x 0 + lam := by nlinarith
    positivity
  have h3 : 0 < (β * x 0 - lam) ^ 2 + β * (N - x 0 - x 2) * (β * x 0 + lam) := by linarith
  have h4 : -β * (N - x 0 - x 2) < 0 := by nlinarith
  exact ne_of_lt (mul_neg_of_neg_of_pos h4 h3)

/-- Transition map `Φ̂ = Ψ ∘ Φ⁻¹` relating the `R`-embedding `Φ` and `I`-embedding `Ψ`
(Section 3.1, lines 364–373). -/
noncomputable def sirPhiHat (β lam : ℝ) : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
  sirPsi β lam ∘ sirPhiInv β lam

/-- Commutative diagram identity `sirPhiHat β lam (sirPhi β lam x) = sirPsi β lam x` on
`{x | x 1 ≠ 0}` for `β ≠ 0` and `lam ≠ 0` (lines 364–373). -/
theorem sirPhiHat_comp_sirPhi_eq_on {β lam : ℝ} (hβ : β ≠ 0) (hlam : lam ≠ 0) :
    Set.EqOn (sirPhiHat β lam ∘ sirPhi β lam) (sirPsi β lam) {x : Fin 3 → ℝ | x 1 ≠ 0} := by
  intro x hx
  simp only [Function.comp_apply, sirPhiHat]
  rw [sirPhiInv_sirPhi hβ hlam hx]

/-- On the level-set image `sirPhi β lam '' {x | sirTotalPop x = N ∧ x 1 ≠ 0}`, `sirPhiHat β lam`
is injective whenever `β ≠ 0` and `lam ≠ 0`. -/
theorem sirPhiHat_injOn_levelSet_image {β lam : ℝ} (hβ : β ≠ 0) (hlam : lam ≠ 0) (N : ℝ) :
    Set.InjOn (sirPhiHat β lam)
      (sirPhi β lam '' {x : Fin 3 → ℝ | sirTotalPop x = N ∧ x 1 ≠ 0}) := by
  rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ heq
  change (sirPhiHat β lam ∘ sirPhi β lam) x₁ = (sirPhiHat β lam ∘ sirPhi β lam) x₂ at heq
  rw [sirPhiHat_comp_sirPhi_eq_on hβ hlam hx₁.2,
    sirPhiHat_comp_sirPhi_eq_on hβ hlam hx₂.2] at heq
  rw [sirPsi_injOn_levelSet hβ lam N hx₁ hx₂ heq]

end PsiEmbedding

/-! ### 4. SIR Inference Digraph Source Nodes (Subsubsection 3.1.1) -/

section SIRInferenceDigraph

/-- In the inference digraph of the unreduced SIR model `sirField β lam` with `β ≠ 0` and
`lam ≠ 0`, the recovered compartment `R` (`j = 2`) is the unique source node
(Subsubsection 3.1.1, line 378). -/
theorem isSourceNode_sirField_iff {β lam : ℝ} (hβ : β ≠ 0) (hlam : lam ≠ 0) (j : Fin 3) :
    isSourceNode (inferenceDigraph (sirField β lam)) j ↔ j = 2 := by
  rw [isSourceNode_inferenceDigraph_iff]
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, iff_false, not_forall]
    refine ⟨0, ![0, 1, 0], 1, ?_⟩
    simp [sirField, hβ]
  · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, iff_false, not_forall]
    refine ⟨2, ![0, 0, 0], 1, ?_⟩
    simp [sirField, hlam]
  · simp only [Fin.reduceFinMk, Fin.isValue, iff_true]
    intro i x v
    fin_cases i <;> simp [sirField, Function.update]

/-- After eliminating `I = N - S - R` via the conserved population `N`, the infected compartment `I`
(`j = 1`) becomes the unique source node in `inferenceDigraph (sirReducedIField β lam N)` when
`β ≠ 0` and `lam ≠ 0` (Subsubsection 3.1.1, line 378). -/
theorem isSourceNode_sirReducedIField_iff {β lam : ℝ} (hβ : β ≠ 0) (hlam : lam ≠ 0)
    (N : ℝ) (j : Fin 3) :
    isSourceNode (inferenceDigraph (sirReducedIField β lam N)) j ↔ j = 1 := by
  rw [isSourceNode_inferenceDigraph_iff]
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, iff_false, not_forall]
    by_cases hN : N = 1
    · refine ⟨0, ![0, 0, 0], 2, ?_⟩
      suffices h : -β * 2 * (N - 2 - 0) ≠ -β * 0 * (N - 0 - 0) by
        simpa only [Fin.isValue, sirReducedIField_zero, Function.update_self, Matrix.cons_val_two,
          Matrix.cons_val_zero, Matrix.cons_val]
      intro h
      subst hN
      have : 2 * β = 0 := by linarith
      exact hβ (by linarith)
    · refine ⟨0, ![0, 0, 0], 1, ?_⟩
      suffices h : -β * 1 * (N - 1 - 0) ≠ -β * 0 * (N - 0 - 0) by
        simpa only [Fin.isValue, sirReducedIField_zero, Function.update_self, Matrix.cons_val_two,
          Matrix.cons_val_zero, Matrix.cons_val]
      intro h
      have : β * (N - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with hβ0 | hN1
      · exact hβ hβ0
      · exact hN (sub_eq_zero.mp hN1)
  · simp only [Fin.mk_one, Fin.isValue, iff_true]
    intro i x v
    fin_cases i <;> simp [sirReducedIField, Function.update]
  · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, iff_false, not_forall]
    refine ⟨2, ![0, 0, 0], 1, ?_⟩
    suffices h : lam * (N - 0 - 1) ≠ lam * (N - 0 - 0) by
      simpa only [Fin.isValue, sirReducedIField_two, ne_eq, Fin.reduceEq, not_false_eq_true,
        Function.update_of_ne, Matrix.cons_val_zero, Function.update_self, Matrix.cons_val_two,
        Matrix.cons_val]
    intro h
    have : lam = 0 := by linarith
    exact hlam this

/-- Symmetrically reduced SIR vector field obtained by substituting `S = N - R - I`
(Subsubsection 3.1.1, line 378). -/
def sirReducedSField (β lam N : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-β * (N - x 1 - x 2) * x 1,
    β * (N - x 1 - x 2) * x 1 - lam * x 1,
    lam * x 1]

@[simp]
theorem sirReducedSField_zero (β lam N : ℝ) (x : Fin 3 → ℝ) :
    sirReducedSField β lam N x 0 = -β * (N - x 1 - x 2) * x 1 :=
  rfl

@[simp]
theorem sirReducedSField_one (β lam N : ℝ) (x : Fin 3 → ℝ) :
    sirReducedSField β lam N x 1 = β * (N - x 1 - x 2) * x 1 - lam * x 1 :=
  rfl

@[simp]
theorem sirReducedSField_two (β lam N : ℝ) (x : Fin 3 → ℝ) :
    sirReducedSField β lam N x 2 = lam * x 1 :=
  rfl

/-- `sirReducedSField β lam N` agrees with `sirField β lam` on the level set `sirTotalPop x = N`. -/
theorem sirReducedSField_eq_sirField_of_totalPop {β lam N : ℝ} {x : Fin 3 → ℝ}
    (hxN : sirTotalPop x = N) :
    sirReducedSField β lam N x = sirField β lam x := by
  have hx0 : N - x 1 - x 2 = x 0 := by
    simp only [sirTotalPop_apply] at hxN
    linarith
  ext i
  fin_cases i <;> simp [hx0]

/-- After eliminating `S = N - R - I` via the conserved population `N`, the susceptible compartment
`S` (`j = 0`) becomes the unique source node in `inferenceDigraph (sirReducedSField β lam N)` when
`β ≠ 0` and `lam ≠ 0` (Subsubsection 3.1.1, line 378). -/
theorem isSourceNode_sirReducedSField_iff {β lam : ℝ} (hβ : β ≠ 0) (hlam : lam ≠ 0)
    (N : ℝ) (j : Fin 3) :
    isSourceNode (inferenceDigraph (sirReducedSField β lam N)) j ↔ j = 0 := by
  rw [isSourceNode_inferenceDigraph_iff]
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, iff_true]
    intro i x v
    fin_cases i <;> simp [sirReducedSField, Function.update]
  · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, iff_false, not_forall]
    refine ⟨2, ![0, 0, 0], 1, ?_⟩
    simp [sirReducedSField, hlam]
  · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, iff_false, not_forall]
    refine ⟨0, ![0, 1, 0], 1, ?_⟩
    suffices h : -β * (N - 1 - 1) * 1 ≠ -β * (N - 1 - 0) * 1 by
      simpa only [Fin.isValue, sirReducedSField_zero, ne_eq, Fin.reduceEq, not_false_eq_true,
        Function.update_of_ne, Matrix.cons_val_one, Matrix.cons_val_zero, Function.update_self,
        Matrix.cons_val]
    intro h
    have : β = 0 := by linarith
    exact hβ this

end SIRInferenceDigraph

end Papers.arxiv_2408_00143
