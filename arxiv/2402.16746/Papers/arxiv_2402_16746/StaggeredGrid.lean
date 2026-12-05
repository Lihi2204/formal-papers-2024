module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinmay Patwardhan, Martin Frank, Jonas
   Kusch, "Asymptotic-preserving and energy stable dynamical low-rank approximation for thermal
   radiative transfer equations", arXiv:2402.16746v1, https://arxiv.org/abs/2402.16746v1, DOI:
   https://doi.org/10.1137/24M1646303. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16746.PnQuadrature

/-!
# Periodic and Zero-Boundary Staggered Grid Operators and Stability Lemmas

Formalizes the spatial staggered-grid finite-difference operators, discrete L² norms, summation
of squares, summation by parts, upwind advection positivity, and repaired boundedness estimates
from Sections 3.1, 3.2, 4.1.2, and Appendix A of `arXiv:2402.16746`.

## Main declarations

- `cellSpacing`, `diffPlus`, `diffMinus`, `diffZero`, `deltaZero`: equidistant grid spacing
  `Δx = 1 / N_x` and periodic staggered difference operators `D⁺`, `D⁻`, `D⁰ = D⁻`, `δ⁰`.
- `advecOp`, `advecOpAdj`: upwind advection operator `L = A⁺ D⁻ + A⁻ D⁺` and negative adjoint
  `A⁺ D⁺ + A⁻ D⁻`.
- `scalarGridNormSq`, `vecGridNormSq`, `matGridNormSq`: discrete spatial L² norms.
- `sum_of_squares`, `sum_of_squares_dotProduct`: polarization identity (`lemma:sumofsquares`).
- `sumByParts_diffPlus`, `sumByParts_diffMinus`, `sumByParts_scalar_deltaZero`,
  `sumByParts_zeroBC`: periodic and zero-boundary summation by parts (`lemma:SumbyParts`,
  `eq:Thm1Eq5`).
- `sum_diffPlus_sq_le`, `boundForDp_zeroBC`: forward-difference L² bound (`lemma:boundforDp`).
- `sum_advecOp_self`, `sum_advecOp_self_nonneg`, `sum_advecOp_step`: advection positivity and
  repaired time-step splitting (`lemma:Positivity`, `eq:Thm1Eq15`).
- `sum_advecOpAdj_sq_le_hat`, `sum_advecOpAdj_sq_le_betaN`: repaired boundedness estimates
  (`lemma:boundedness`).
- `pnPreservation_erratum_counterexample`, `boundedness_erratum_counterexample`,
  `positivity_erratum_counterexample`: explicit counterexamples to source typos on canonical
  carriers.

## Source correspondence

- `main.tex`, Section 3.1, Section 3.2, Section 4.1.2
  (`\label{lemma:sumofsquares}`), and Appendix A (`\label{lemma:SumbyParts}`,
  `\label{lemma:boundforDp}`, `\label{lemma:Positivity}`, `\label{lemma:boundedness}`,
  `\eqref{eq:Thm1Eq5}`, `\eqref{eq:Thm1Eq15}`).

## Source discrepancies

- In `\label{lemma:Positivity}` (`main.tex:1137`), the step-splitting identity has a `+` sign
  before `∑ (g^n - g^{n+1})ᵀ (A⁺ D⁺ + A⁻ D⁻) g^{n+1}`; the true sign is `-` (matching
  `eq:Thm1Eq15` at `main.tex:1260`), as witnessed by `positivity_erratum_counterexample`.
- In `\label{lemma:boundedness}` (`main.tex:1145`), the right-hand side omits the rank-one
  coupling term `(aᵀ D⁺ g)²` inherited from `\label{lemma:PnPreservation}` (`main.tex:1125`),
  failing already for `N = 1`, as witnessed by `boundedness_erratum_counterexample`.
-/

public section

namespace Papers.arxiv_2402_16746

open scoped Matrix

/-! ### 1. Periodic Staggered Grid Operators and Discrete Norms -/

/-- Equidistant spatial cell spacing `Δx = 1 / N_x`. -/
noncomputable def cellSpacing (Nx : ℕ) : ℝ :=
  1 / (Nx : ℝ)

/-- Definitional expansion of `cellSpacing`. -/
theorem cellSpacing_def (Nx : ℕ) : cellSpacing Nx = 1 / (Nx : ℝ) := (rfl)

/-- Positivity `0 < Δx` when `N_x ≠ 0`. -/
theorem cellSpacing_pos (Nx : ℕ) [NeZero Nx] : 0 < cellSpacing Nx := by
  rw [cellSpacing_def]
  have hpos : (0 : ℝ) < Nx := Nat.cast_pos.mpr (NeZero.pos Nx)
  positivity

/-- Nonvanishing `Δx ≠ 0` when `N_x ≠ 0`. -/
theorem cellSpacing_ne_zero (Nx : ℕ) [NeZero Nx] : cellSpacing Nx ≠ 0 :=
  (cellSpacing_pos Nx).ne'

/-- Periodic forward difference `D⁺ φ_i = Δx⁻¹ (φ_{i+1} - φ_i)`. -/
noncomputable def diffPlus {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (φ : Fin Nx → V) (i : Fin Nx) : V :=
  dx⁻¹ • (φ (i + 1) - φ i)

/-- Definitional expansion of `diffPlus`. -/
theorem diffPlus_def {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (φ : Fin Nx → V) :
    diffPlus dx φ = fun i ↦ dx⁻¹ • (φ (i + 1) - φ i) := (rfl)

/-- Entrywise evaluation of `diffPlus`. -/
@[simp] theorem diffPlus_apply {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (φ : Fin Nx → V) (i : Fin Nx) :
    diffPlus dx φ i = dx⁻¹ • (φ (i + 1) - φ i) := (rfl)

/-- Vanishing of `diffPlus` on the zero function. -/
@[simp] theorem diffPlus_zero {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) :
    diffPlus dx (0 : Fin Nx → V) = 0 := by
  ext i; simp

/-- Additivity of `diffPlus`. -/
theorem diffPlus_add {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (φ ψ : Fin Nx → V) :
    diffPlus dx (φ + ψ) = diffPlus dx φ + diffPlus dx ψ := by
  ext i; simp only [diffPlus_apply, Pi.add_apply, ← smul_add]; congr 1; abel

/-- Linearity under subtraction for `diffPlus`. -/
theorem diffPlus_sub {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (φ ψ : Fin Nx → V) :
    diffPlus dx (φ - ψ) = diffPlus dx φ - diffPlus dx ψ := by
  ext i; simp only [diffPlus_apply, Pi.sub_apply, ← smul_sub]; congr 1; abel

/-- Negation property of `diffPlus`. -/
theorem diffPlus_neg {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (φ : Fin Nx → V) :
    diffPlus dx (-φ) = -diffPlus dx φ := by
  ext i; simp only [diffPlus_apply, Pi.neg_apply, ← smul_neg]; congr 1; abel

/-- Scalar homogeneity of `diffPlus`. -/
theorem diffPlus_smul {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx c : ℝ) (φ : Fin Nx → V) :
    diffPlus dx (c • φ) = c • diffPlus dx φ := by
  ext i; simp only [diffPlus_apply, Pi.smul_apply, ← smul_sub, smul_comm dx⁻¹ c]

/-- Periodic backward difference `D⁻ φ_i = Δx⁻¹ (φ_i - φ_{i-1})`. -/
noncomputable def diffMinus {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (φ : Fin Nx → V) (i : Fin Nx) : V :=
  dx⁻¹ • (φ i - φ (i - 1))

/-- Definitional expansion of `diffMinus`. -/
theorem diffMinus_def {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (φ : Fin Nx → V) :
    diffMinus dx φ = fun i ↦ dx⁻¹ • (φ i - φ (i - 1)) := (rfl)

/-- Entrywise evaluation of `diffMinus`. -/
@[simp] theorem diffMinus_apply {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (φ : Fin Nx → V) (i : Fin Nx) :
    diffMinus dx φ i = dx⁻¹ • (φ i - φ (i - 1)) := (rfl)

/-- Vanishing of `diffMinus` on the zero function. -/
@[simp] theorem diffMinus_zero {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) :
    diffMinus dx (0 : Fin Nx → V) = 0 := by
  ext i; simp

/-- Additivity of `diffMinus`. -/
theorem diffMinus_add {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (φ ψ : Fin Nx → V) :
    diffMinus dx (φ + ψ) = diffMinus dx φ + diffMinus dx ψ := by
  ext i; simp only [diffMinus_apply, Pi.add_apply, ← smul_add]; congr 1; abel

/-- Linearity under subtraction for `diffMinus`. -/
theorem diffMinus_sub {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (φ ψ : Fin Nx → V) :
    diffMinus dx (φ - ψ) = diffMinus dx φ - diffMinus dx ψ := by
  ext i; simp only [diffMinus_apply, Pi.sub_apply, ← smul_sub]; congr 1; abel

/-- Negation property of `diffMinus`. -/
theorem diffMinus_neg {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (φ : Fin Nx → V) :
    diffMinus dx (-φ) = -diffMinus dx φ := by
  ext i; simp only [diffMinus_apply, Pi.neg_apply, ← smul_neg]; congr 1; abel

/-- Scalar homogeneity of `diffMinus`. -/
theorem diffMinus_smul {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx c : ℝ) (φ : Fin Nx → V) :
    diffMinus dx (c • φ) = c • diffMinus dx φ := by
  ext i; simp only [diffMinus_apply, Pi.smul_apply, ← smul_sub, smul_comm dx⁻¹ c]

/-- Index shift relating `D⁺` and `D⁻`: `D⁺ φ_i = D⁻ φ_{i+1}`. -/
theorem diffPlus_eq_diffMinus_succ {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (φ : Fin Nx → V) (i : Fin Nx) :
    diffPlus dx φ i = diffMinus dx φ (i + 1) := by
  simp [add_sub_cancel_right]

/-- Index shift relating `D⁻` and `D⁺`: `D⁻ φ_i = D⁺ φ_{i-1}`. -/
theorem diffMinus_eq_diffPlus_pred {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (φ : Fin Nx → V) (i : Fin Nx) :
    diffMinus dx φ i = diffPlus dx φ (i - 1) := by
  simp [sub_add_cancel]

/-- Staggered cell-center difference `D⁰ φ_i = D⁻ φ_i` mapping interface values to centers. -/
noncomputable def diffZero {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (φ : Fin Nx → V) (i : Fin Nx) : V :=
  diffMinus dx φ i

/-- Definitional expansion of `diffZero`. -/
theorem diffZero_def {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (φ : Fin Nx → V) :
    diffZero dx φ = diffMinus dx φ := (rfl)

/-- Entrywise evaluation of `diffZero`. -/
@[simp] theorem diffZero_apply {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (φ : Fin Nx → V) (i : Fin Nx) :
    diffZero dx φ i = dx⁻¹ • (φ i - φ (i - 1)) := (rfl)

/-- Vanishing of `diffZero` on the zero function. -/
@[simp] theorem diffZero_zero {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) :
    diffZero dx (0 : Fin Nx → V) = 0 :=
  diffMinus_zero dx

/-- Additivity of `diffZero`. -/
theorem diffZero_add {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (φ ψ : Fin Nx → V) :
    diffZero dx (φ + ψ) = diffZero dx φ + diffZero dx ψ :=
  diffMinus_add dx φ ψ

/-- Linearity under subtraction for `diffZero`. -/
theorem diffZero_sub {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (φ ψ : Fin Nx → V) :
    diffZero dx (φ - ψ) = diffZero dx φ - diffZero dx ψ :=
  diffMinus_sub dx φ ψ

/-- Negation property of `diffZero`. -/
theorem diffZero_neg {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (φ : Fin Nx → V) :
    diffZero dx (-φ) = -diffZero dx φ :=
  diffMinus_neg dx φ

/-- Scalar homogeneity of `diffZero`. -/
theorem diffZero_smul {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx c : ℝ) (φ : Fin Nx → V) :
    diffZero dx (c • φ) = c • diffZero dx φ :=
  diffMinus_smul dx c φ

/-- Staggered interface difference `δ⁰ u_i = Δx⁻¹ (u_{i+1} - u_i)` mapping center values to
interfaces. -/
noncomputable def deltaZero {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (u : Fin Nx → V) (i : Fin Nx) : V :=
  dx⁻¹ • (u (i + 1) - u i)

/-- Definitional expansion of `deltaZero`. -/
theorem deltaZero_def {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (u : Fin Nx → V) :
    deltaZero dx u = fun i ↦ dx⁻¹ • (u (i + 1) - u i) := (rfl)

/-- Entrywise evaluation of `deltaZero`. -/
@[simp] theorem deltaZero_apply {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (u : Fin Nx → V) (i : Fin Nx) :
    deltaZero dx u i = dx⁻¹ • (u (i + 1) - u i) := (rfl)

/-- Definitional identification `deltaZero dx u = diffPlus dx u`. -/
theorem deltaZero_eq_diffPlus {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (u : Fin Nx → V) :
    deltaZero dx u = diffPlus dx u := (rfl)

/-- Vanishing of `deltaZero` on the zero function. -/
@[simp] theorem deltaZero_zero {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) :
    deltaZero dx (0 : Fin Nx → V) = 0 :=
  diffPlus_zero dx

/-- Additivity of `deltaZero`. -/
theorem deltaZero_add {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (u v : Fin Nx → V) :
    deltaZero dx (u + v) = deltaZero dx u + deltaZero dx v :=
  diffPlus_add dx u v

/-- Linearity under subtraction for `deltaZero`. -/
theorem deltaZero_sub {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (u v : Fin Nx → V) :
    deltaZero dx (u - v) = deltaZero dx u - deltaZero dx v :=
  diffPlus_sub dx u v

/-- Negation property of `deltaZero`. -/
theorem deltaZero_neg {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (u : Fin Nx → V) :
    deltaZero dx (-u) = -deltaZero dx u :=
  diffPlus_neg dx u

/-- Scalar homogeneity of `deltaZero`. -/
theorem deltaZero_smul {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx c : ℝ) (u : Fin Nx → V) :
    deltaZero dx (c • u) = c • deltaZero dx u :=
  diffPlus_smul dx c u

/-- Upwind advection operator `L g_i = A⁺ D⁻ g_i + A⁻ D⁺ g_i`. -/
noncomputable def advecOp {Nx : ℕ} [NeZero Nx] (N : ℕ) (dx : ℝ)
    (g : Fin Nx → Fin N → ℝ) (i : Fin Nx) : Fin N → ℝ :=
  fluxMatrixPos N *ᵥ diffMinus dx g i + fluxMatrixNeg N *ᵥ diffPlus dx g i

/-- Definitional expansion of `advecOp`. -/
theorem advecOp_def {Nx : ℕ} [NeZero Nx] (N : ℕ) (dx : ℝ) (g : Fin Nx → Fin N → ℝ) :
    advecOp N dx g =
      fun i ↦ fluxMatrixPos N *ᵥ diffMinus dx g i + fluxMatrixNeg N *ᵥ diffPlus dx g i := (rfl)

/-- Entrywise evaluation of `advecOp`. -/
@[simp] theorem advecOp_apply {Nx : ℕ} [NeZero Nx] (N : ℕ) (dx : ℝ)
    (g : Fin Nx → Fin N → ℝ) (i : Fin Nx) :
    advecOp N dx g i =
      fluxMatrixPos N *ᵥ diffMinus dx g i + fluxMatrixNeg N *ᵥ diffPlus dx g i := (rfl)

/-- Vanishing of `advecOp` on the zero grid function. -/
@[simp] theorem advecOp_zero {Nx : ℕ} [NeZero Nx] (N : ℕ) (dx : ℝ) :
    advecOp N dx (0 : Fin Nx → Fin N → ℝ) = 0 := by
  ext i k; simp

/-- Additivity of `advecOp`. -/
theorem advecOp_add {Nx : ℕ} [NeZero Nx] (N : ℕ) (dx : ℝ) (g h : Fin Nx → Fin N → ℝ) :
    advecOp N dx (g + h) = advecOp N dx g + advecOp N dx h := by
  ext i k
  simp only [advecOp_apply, diffMinus_add, diffPlus_add, Pi.add_apply, Matrix.mulVec_add]
  ring

/-- Linearity under subtraction for `advecOp`. -/
theorem advecOp_sub {Nx : ℕ} [NeZero Nx] (N : ℕ) (dx : ℝ) (g h : Fin Nx → Fin N → ℝ) :
    advecOp N dx (g - h) = advecOp N dx g - advecOp N dx h := by
  ext i k
  simp only [advecOp_apply, diffMinus_sub, diffPlus_sub, Pi.sub_apply, Matrix.mulVec_sub,
    Pi.add_apply]
  ring

/-- Negation property of `advecOp`. -/
theorem advecOp_neg {Nx : ℕ} [NeZero Nx] (N : ℕ) (dx : ℝ) (g : Fin Nx → Fin N → ℝ) :
    advecOp N dx (-g) = -advecOp N dx g := by
  ext i k
  simp only [advecOp_apply, diffMinus_neg, diffPlus_neg, Pi.neg_apply, Matrix.mulVec_neg,
    Pi.add_apply]
  ring

/-- Scalar homogeneity of `advecOp`. -/
theorem advecOp_smul {Nx : ℕ} [NeZero Nx] (N : ℕ) (dx c : ℝ) (g : Fin Nx → Fin N → ℝ) :
    advecOp N dx (c • g) = c • advecOp N dx g := by
  ext i k
  simp only [advecOp_apply, diffMinus_smul, diffPlus_smul, Pi.smul_apply, Matrix.mulVec_smul,
    Pi.add_apply, smul_eq_mul]
  ring

/-- Negative adjoint advection operator `(A⁺ D⁺ + A⁻ D⁻) g_i`. -/
noncomputable def advecOpAdj {Nx : ℕ} [NeZero Nx] (N : ℕ) (dx : ℝ)
    (g : Fin Nx → Fin N → ℝ) (i : Fin Nx) : Fin N → ℝ :=
  fluxMatrixPos N *ᵥ diffPlus dx g i + fluxMatrixNeg N *ᵥ diffMinus dx g i

/-- Definitional expansion of `advecOpAdj`. -/
theorem advecOpAdj_def {Nx : ℕ} [NeZero Nx] (N : ℕ) (dx : ℝ) (g : Fin Nx → Fin N → ℝ) :
    advecOpAdj N dx g =
      fun i ↦ fluxMatrixPos N *ᵥ diffPlus dx g i + fluxMatrixNeg N *ᵥ diffMinus dx g i := (rfl)

/-- Entrywise evaluation of `advecOpAdj`. -/
@[simp] theorem advecOpAdj_apply {Nx : ℕ} [NeZero Nx] (N : ℕ) (dx : ℝ)
    (g : Fin Nx → Fin N → ℝ) (i : Fin Nx) :
    advecOpAdj N dx g i =
      fluxMatrixPos N *ᵥ diffPlus dx g i + fluxMatrixNeg N *ᵥ diffMinus dx g i := (rfl)

/-- Vanishing of `advecOpAdj` on the zero grid function. -/
@[simp] theorem advecOpAdj_zero {Nx : ℕ} [NeZero Nx] (N : ℕ) (dx : ℝ) :
    advecOpAdj N dx (0 : Fin Nx → Fin N → ℝ) = 0 := by
  ext i k; simp

/-- Additivity of `advecOpAdj`. -/
theorem advecOpAdj_add {Nx : ℕ} [NeZero Nx] (N : ℕ) (dx : ℝ) (g h : Fin Nx → Fin N → ℝ) :
    advecOpAdj N dx (g + h) = advecOpAdj N dx g + advecOpAdj N dx h := by
  ext i k
  simp only [advecOpAdj_apply, diffPlus_add, diffMinus_add, Pi.add_apply, Matrix.mulVec_add]
  ring

/-- Linearity under subtraction for `advecOpAdj`. -/
theorem advecOpAdj_sub {Nx : ℕ} [NeZero Nx] (N : ℕ) (dx : ℝ) (g h : Fin Nx → Fin N → ℝ) :
    advecOpAdj N dx (g - h) = advecOpAdj N dx g - advecOpAdj N dx h := by
  ext i k
  simp only [advecOpAdj_apply, diffPlus_sub, diffMinus_sub, Pi.sub_apply, Matrix.mulVec_sub,
    Pi.add_apply]
  ring

/-- Negation property of `advecOpAdj`. -/
theorem advecOpAdj_neg {Nx : ℕ} [NeZero Nx] (N : ℕ) (dx : ℝ) (g : Fin Nx → Fin N → ℝ) :
    advecOpAdj N dx (-g) = -advecOpAdj N dx g := by
  ext i k
  simp only [advecOpAdj_apply, diffPlus_neg, diffMinus_neg, Pi.neg_apply, Matrix.mulVec_neg,
    Pi.add_apply]
  ring

/-- Scalar homogeneity of `advecOpAdj`. -/
theorem advecOpAdj_smul {Nx : ℕ} [NeZero Nx] (N : ℕ) (dx c : ℝ) (g : Fin Nx → Fin N → ℝ) :
    advecOpAdj N dx (c • g) = c • advecOpAdj N dx g := by
  ext i k
  simp only [advecOpAdj_apply, diffPlus_smul, diffMinus_smul, Pi.smul_apply, Matrix.mulVec_smul,
    Pi.add_apply, smul_eq_mul]
  ring

/-- Discrete squared L² norm `‖u‖² = ∑ i, u_i² Δx` for scalar grid functions. -/
def scalarGridNormSq {Nx : ℕ} (dx : ℝ) (u : Fin Nx → ℝ) : ℝ :=
  ∑ i : Fin Nx, u i ^ 2 * dx

/-- Definitional expansion of `scalarGridNormSq`. -/
theorem scalarGridNormSq_def {Nx : ℕ} (dx : ℝ) (u : Fin Nx → ℝ) :
    scalarGridNormSq dx u = ∑ i : Fin Nx, u i ^ 2 * dx := (rfl)

/-- Nonnegativity `0 ≤ ‖u‖²` when `0 ≤ Δx`. -/
theorem scalarGridNormSq_nonneg {Nx : ℕ} {dx : ℝ} (hdx : 0 ≤ dx) (u : Fin Nx → ℝ) :
    0 ≤ scalarGridNormSq dx u :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg (u i)) hdx

/-- Vanishing of `scalarGridNormSq` on the zero grid function. -/
@[simp] theorem scalarGridNormSq_zero {Nx : ℕ} (dx : ℝ) :
    scalarGridNormSq dx (0 : Fin Nx → ℝ) = 0 := by
  simp [scalarGridNormSq_def]

/-- Quadratic scaling `‖c u‖² = c² ‖u‖²` for `scalarGridNormSq`. -/
theorem scalarGridNormSq_smul {Nx : ℕ} (dx c : ℝ) (u : Fin Nx → ℝ) :
    scalarGridNormSq dx (c • u) = c ^ 2 * scalarGridNormSq dx u := by
  rw [scalarGridNormSq_def, scalarGridNormSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Symmetry under negation `‖-u‖² = ‖u‖²` for `scalarGridNormSq`. -/
@[simp] theorem scalarGridNormSq_neg {Nx : ℕ} (dx : ℝ) (u : Fin Nx → ℝ) :
    scalarGridNormSq dx (-u) = scalarGridNormSq dx u := by
  simp [scalarGridNormSq_def]

/-- Discrete squared L² norm `‖φ‖² = ∑ i, (φ_iᵀ φ_i) Δx` for vector-valued grid functions. -/
def vecGridNormSq {Nx M : ℕ} (dx : ℝ) (g : Fin Nx → Fin M → ℝ) : ℝ :=
  ∑ i : Fin Nx, (g i ⬝ᵥ g i) * dx

/-- Definitional expansion of `vecGridNormSq`. -/
theorem vecGridNormSq_def {Nx M : ℕ} (dx : ℝ) (g : Fin Nx → Fin M → ℝ) :
    vecGridNormSq dx g = ∑ i : Fin Nx, (g i ⬝ᵥ g i) * dx := (rfl)

/-- Nonnegativity `0 ≤ ‖g‖²` when `0 ≤ Δx`. -/
theorem vecGridNormSq_nonneg {Nx M : ℕ} {dx : ℝ} (hdx : 0 ≤ dx) (g : Fin Nx → Fin M → ℝ) :
    0 ≤ vecGridNormSq dx g := by
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ hdx
  exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (g i j)

/-- Vanishing of `vecGridNormSq` on the zero grid function. -/
@[simp] theorem vecGridNormSq_zero {Nx M : ℕ} (dx : ℝ) :
    vecGridNormSq dx (0 : Fin Nx → Fin M → ℝ) = 0 := by
  simp [vecGridNormSq_def]

/-- Quadratic scaling `‖c g‖² = c² ‖g‖²` for `vecGridNormSq`. -/
theorem vecGridNormSq_smul {Nx M : ℕ} (dx c : ℝ) (g : Fin Nx → Fin M → ℝ) :
    vecGridNormSq dx (c • g) = c ^ 2 * vecGridNormSq dx g := by
  rw [vecGridNormSq_def, vecGridNormSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- Symmetry under negation `‖-g‖² = ‖g‖²` for `vecGridNormSq`. -/
@[simp] theorem vecGridNormSq_neg {Nx M : ℕ} (dx : ℝ) (g : Fin Nx → Fin M → ℝ) :
    vecGridNormSq dx (-g) = vecGridNormSq dx g := by
  simp [vecGridNormSq_def]

/-- Quadrature norm preservation `‖v̂‖² = ‖g‖²` (`main.tex:1310`). -/
theorem vecGridNormSq_hatMicVec {Nx : ℕ} (N : ℕ) (dx : ℝ) (g : Fin Nx → Fin N → ℝ) :
    vecGridNormSq dx (fun i ↦ hatMicVec N (g i)) = vecGridNormSq dx g := by
  rw [vecGridNormSq_def, vecGridNormSq_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dotProduct_hatMicVec_self]

/-- Matrix Frobenius-scaled squared norm `‖G‖² = ‖G‖_F² Δx` (`main.tex:605`). -/
def matGridNormSq {M N : ℕ} (dx : ℝ) (G : Matrix (Fin M) (Fin N) ℝ) : ℝ :=
  (∑ i : Fin M, ∑ j : Fin N, G i j ^ 2) * dx

/-- Definitional expansion of `matGridNormSq`. -/
theorem matGridNormSq_def {M N : ℕ} (dx : ℝ) (G : Matrix (Fin M) (Fin N) ℝ) :
    matGridNormSq dx G = (∑ i : Fin M, ∑ j : Fin N, G i j ^ 2) * dx := (rfl)

/-- Nonnegativity `0 ≤ ‖G‖²` when `0 ≤ Δx`. -/
theorem matGridNormSq_nonneg {M N : ℕ} {dx : ℝ} (hdx : 0 ≤ dx)
    (G : Matrix (Fin M) (Fin N) ℝ) :
    0 ≤ matGridNormSq dx G :=
  mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hdx

/-- Vanishing of `matGridNormSq` on the zero matrix. -/
@[simp] theorem matGridNormSq_zero {M N : ℕ} (dx : ℝ) :
    matGridNormSq dx (0 : Matrix (Fin M) (Fin N) ℝ) = 0 := by
  simp [matGridNormSq_def]

/-- Quadratic scaling `‖c G‖² = c² ‖G‖²` for `matGridNormSq`. -/
theorem matGridNormSq_smul {M N : ℕ} (dx c : ℝ) (G : Matrix (Fin M) (Fin N) ℝ) :
    matGridNormSq dx (c • G) = c ^ 2 * matGridNormSq dx G := by
  rw [matGridNormSq_def, matGridNormSq_def, ← mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

/-- Equivalence of matrix Frobenius norm `‖G‖_F² Δx` and row-wise vector grid norm
`∑ i, (G_iᵀ G_i) Δx`. -/
theorem matGridNormSq_eq_vecGridNormSq {M N : ℕ} (dx : ℝ) (G : Matrix (Fin M) (Fin N) ℝ) :
    matGridNormSq dx G = vecGridNormSq dx (fun i ↦ G i) := by
  rw [matGridNormSq_def, vecGridNormSq_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ (sq (G i j))

/-- Periodic telescoping sum `∑ i, D⁺ g_i = 0`. -/
theorem sum_diffPlus_eq_zero {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (g : Fin Nx → V) :
    ∑ i : Fin Nx, diffPlus dx g i = 0 := by
  have hshift : ∑ i : Fin Nx, g (i + 1) = ∑ i : Fin Nx, g i :=
    Fintype.sum_equiv (Equiv.addRight (1 : Fin Nx)) _ _ fun _ ↦ rfl
  simp only [diffPlus_apply, ← Finset.smul_sum, Finset.sum_sub_distrib, hshift, sub_self,
    smul_zero]

/-- Periodic telescoping sum `∑ i, D⁻ g_i = 0`. -/
theorem sum_diffMinus_eq_zero {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (g : Fin Nx → V) :
    ∑ i : Fin Nx, diffMinus dx g i = 0 := by
  have hshift : ∑ i : Fin Nx, g (i - 1) = ∑ i : Fin Nx, g i :=
    Fintype.sum_equiv (Equiv.subRight (1 : Fin Nx)) _ _ fun _ ↦ rfl
  simp only [diffMinus_apply, ← Finset.smul_sum, Finset.sum_sub_distrib, hshift, sub_self,
    smul_zero]

/-- Periodic telescoping sum `∑ i, D⁰ g_i = 0`. -/
theorem sum_diffZero_eq_zero {Nx : ℕ} [NeZero Nx] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (g : Fin Nx → V) :
    ∑ i : Fin Nx, diffZero dx g i = 0 :=
  sum_diffMinus_eq_zero dx g

/-! ### 2. Summation of Squares and Summation by Parts -/

/-- **Property (`lemma:sumofsquares`)**: scalar polarization identity over a finite set `s`. -/
theorem sum_of_squares {ι : Type*} (s : Finset ι) (c d : ι → ℝ) :
    ∑ i ∈ s, c i * d i =
      (1 / 2 : ℝ) * ∑ i ∈ s, c i ^ 2 + (1 / 2 : ℝ) * ∑ i ∈ s, d i ^ 2 -
        (1 / 2 : ℝ) * ∑ i ∈ s, (c i - d i) ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Property (`lemma:sumofsquares`)**: vector `dotProduct` polarization identity over `s`. -/
theorem sum_of_squares_dotProduct {ι : Type*} {n : Type*} [Fintype n]
    (s : Finset ι) (c d : ι → n → ℝ) :
    ∑ i ∈ s, c i ⬝ᵥ d i =
      (1 / 2 : ℝ) * ∑ i ∈ s, (c i ⬝ᵥ c i) + (1 / 2 : ℝ) * ∑ i ∈ s, (d i ⬝ᵥ d i) -
        (1 / 2 : ℝ) * ∑ i ∈ s, ((c i - d i) ⬝ᵥ (c i - d i)) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [dotProduct, Pi.sub_apply]
  simpa only [sq] using sum_of_squares Finset.univ (c i) (d i)

/-- Periodic scalar summation by parts for `D⁺`: `∑ ζ_i D⁺ φ_i = - ∑ D⁻ ζ_i φ_i`. -/
theorem sumByParts_scalar_diffPlus {Nx : ℕ} [NeZero Nx] (dx : ℝ) (ζ φ : Fin Nx → ℝ) :
    ∑ i : Fin Nx, ζ i * diffPlus dx φ i = -∑ i : Fin Nx, diffMinus dx ζ i * φ i := by
  have hshift : ∑ i : Fin Nx, ζ i * φ (i + 1) = ∑ i : Fin Nx, ζ (i - 1) * φ i :=
    Fintype.sum_equiv (Equiv.addRight (1 : Fin Nx)) _ _ fun i ↦ by
      simp [add_sub_cancel_right]
  have hlhs : ∑ i : Fin Nx, ζ i * diffPlus dx φ i =
      dx⁻¹ * (∑ i : Fin Nx, ζ i * φ (i + 1) - ∑ i : Fin Nx, ζ i * φ i) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [diffPlus_apply, smul_eq_mul]
    ring
  have hrhs : -∑ i : Fin Nx, diffMinus dx ζ i * φ i =
      dx⁻¹ * (∑ i : Fin Nx, ζ (i - 1) * φ i - ∑ i : Fin Nx, ζ i * φ i) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [diffMinus_apply, smul_eq_mul]
    ring
  rw [hlhs, hrhs, hshift]

/-- Periodic scalar summation by parts for `D⁻`: `∑ ζ_i D⁻ φ_i = - ∑ D⁺ ζ_i φ_i`. -/
theorem sumByParts_scalar_diffMinus {Nx : ℕ} [NeZero Nx] (dx : ℝ) (ζ φ : Fin Nx → ℝ) :
    ∑ i : Fin Nx, ζ i * diffMinus dx φ i = -∑ i : Fin Nx, diffPlus dx ζ i * φ i := by
  have h := sumByParts_scalar_diffPlus dx φ ζ
  have h1 : ∑ i : Fin Nx, φ i * diffPlus dx ζ i = ∑ i : Fin Nx, diffPlus dx ζ i * φ i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have h2 : ∑ i : Fin Nx, diffMinus dx φ i * ζ i = ∑ i : Fin Nx, ζ i * diffMinus dx φ i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [h1, h2] at h
  linarith

/-- **Periodic staggered summation by parts (`eq:Thm1Eq5`)**:
`∑ g_i δ⁰ u_i = - ∑ D⁰ g_i u_i`. -/
theorem sumByParts_scalar_deltaZero {Nx : ℕ} [NeZero Nx] (dx : ℝ) (g u : Fin Nx → ℝ) :
    ∑ i : Fin Nx, g i * deltaZero dx u i = -∑ i : Fin Nx, diffZero dx g i * u i :=
  sumByParts_scalar_diffPlus dx g u

/-- **Lemma (`lemma:SumbyParts`, periodic `D⁺`)**:
`∑ ζ_i ⬝ᵥ D⁺ φ_i = - ∑ D⁻ ζ_i ⬝ᵥ φ_i`. -/
theorem sumByParts_diffPlus {Nx : ℕ} [NeZero Nx] {n : Type*} [Fintype n]
    (dx : ℝ) (ζ φ : Fin Nx → n → ℝ) :
    ∑ i : Fin Nx, ζ i ⬝ᵥ diffPlus dx φ i = -∑ i : Fin Nx, diffMinus dx ζ i ⬝ᵥ φ i := by
  have hshift : ∑ i : Fin Nx, ζ i ⬝ᵥ φ (i + 1) = ∑ i : Fin Nx, ζ (i - 1) ⬝ᵥ φ i :=
    Fintype.sum_equiv (Equiv.addRight (1 : Fin Nx)) _ _ fun i ↦ by
      simp [add_sub_cancel_right]
  have hlhs : ∑ i : Fin Nx, ζ i ⬝ᵥ diffPlus dx φ i =
      dx⁻¹ * (∑ i : Fin Nx, ζ i ⬝ᵥ φ (i + 1) - ∑ i : Fin Nx, ζ i ⬝ᵥ φ i) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [diffPlus_apply, dotProduct_smul, dotProduct_sub, smul_eq_mul]
    ring
  have hrhs : -∑ i : Fin Nx, diffMinus dx ζ i ⬝ᵥ φ i =
      dx⁻¹ * (∑ i : Fin Nx, ζ (i - 1) ⬝ᵥ φ i - ∑ i : Fin Nx, ζ i ⬝ᵥ φ i) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [diffMinus_apply, smul_dotProduct, sub_dotProduct, smul_eq_mul]
    ring
  rw [hlhs, hrhs, hshift]

/-- **Lemma (`lemma:SumbyParts`, periodic `D⁻`)**:
`∑ ζ_i ⬝ᵥ D⁻ φ_i = - ∑ D⁺ ζ_i ⬝ᵥ φ_i`. -/
theorem sumByParts_diffMinus {Nx : ℕ} [NeZero Nx] {n : Type*} [Fintype n]
    (dx : ℝ) (ζ φ : Fin Nx → n → ℝ) :
    ∑ i : Fin Nx, ζ i ⬝ᵥ diffMinus dx φ i = -∑ i : Fin Nx, diffPlus dx ζ i ⬝ᵥ φ i := by
  have h := sumByParts_diffPlus dx φ ζ
  have h1 : ∑ i : Fin Nx, φ i ⬝ᵥ diffPlus dx ζ i = ∑ i : Fin Nx, diffPlus dx ζ i ⬝ᵥ φ i :=
    Finset.sum_congr rfl fun i _ ↦ dotProduct_comm _ _
  have h2 : ∑ i : Fin Nx, diffMinus dx φ i ⬝ᵥ ζ i = ∑ i : Fin Nx, ζ i ⬝ᵥ diffMinus dx φ i :=
    Finset.sum_congr rfl fun i _ ↦ dotProduct_comm _ _
  rw [h1, h2] at h
  linarith

/-- Integer-indexed forward difference `D⁺ φ_i = Δx⁻¹ (φ_{i+1} - φ_i)` for zero-BC domains. -/
noncomputable def zDiffPlus {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (φ : ℤ → V) (i : ℤ) : V :=
  dx⁻¹ • (φ (i + 1) - φ i)

/-- Definitional expansion of `zDiffPlus`. -/
theorem zDiffPlus_def {V : Type*} [AddCommGroup V] [Module ℝ V] (dx : ℝ) (φ : ℤ → V) :
    zDiffPlus dx φ = fun i ↦ dx⁻¹ • (φ (i + 1) - φ i) := (rfl)

/-- Entrywise evaluation of `zDiffPlus`. -/
@[simp] theorem zDiffPlus_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (φ : ℤ → V) (i : ℤ) :
    zDiffPlus dx φ i = dx⁻¹ • (φ (i + 1) - φ i) := (rfl)

/-- Vanishing of `zDiffPlus` on the zero function. -/
@[simp] theorem zDiffPlus_zero {V : Type*} [AddCommGroup V] [Module ℝ V] (dx : ℝ) :
    zDiffPlus dx (0 : ℤ → V) = 0 := by
  ext i; simp

/-- Additivity of `zDiffPlus`. -/
theorem zDiffPlus_add {V : Type*} [AddCommGroup V] [Module ℝ V] (dx : ℝ) (φ ψ : ℤ → V) :
    zDiffPlus dx (φ + ψ) = zDiffPlus dx φ + zDiffPlus dx ψ := by
  ext i; simp only [zDiffPlus_apply, Pi.add_apply, ← smul_add]; congr 1; abel

/-- Linearity under subtraction for `zDiffPlus`. -/
theorem zDiffPlus_sub {V : Type*} [AddCommGroup V] [Module ℝ V] (dx : ℝ) (φ ψ : ℤ → V) :
    zDiffPlus dx (φ - ψ) = zDiffPlus dx φ - zDiffPlus dx ψ := by
  ext i; simp only [zDiffPlus_apply, Pi.sub_apply, ← smul_sub]; congr 1; abel

/-- Negation property of `zDiffPlus`. -/
theorem zDiffPlus_neg {V : Type*} [AddCommGroup V] [Module ℝ V] (dx : ℝ) (φ : ℤ → V) :
    zDiffPlus dx (-φ) = -zDiffPlus dx φ := by
  ext i; simp only [zDiffPlus_apply, Pi.neg_apply, ← smul_neg]; congr 1; abel

/-- Scalar homogeneity of `zDiffPlus`. -/
theorem zDiffPlus_smul {V : Type*} [AddCommGroup V] [Module ℝ V] (dx c : ℝ) (φ : ℤ → V) :
    zDiffPlus dx (c • φ) = c • zDiffPlus dx φ := by
  ext i; simp only [zDiffPlus_apply, Pi.smul_apply, ← smul_sub, smul_comm dx⁻¹ c]

/-- Integer-indexed backward difference `D⁻ φ_i = Δx⁻¹ (φ_i - φ_{i-1})` for zero-BC domains. -/
noncomputable def zDiffMinus {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (φ : ℤ → V) (i : ℤ) : V :=
  dx⁻¹ • (φ i - φ (i - 1))

/-- Definitional expansion of `zDiffMinus`. -/
theorem zDiffMinus_def {V : Type*} [AddCommGroup V] [Module ℝ V] (dx : ℝ) (φ : ℤ → V) :
    zDiffMinus dx φ = fun i ↦ dx⁻¹ • (φ i - φ (i - 1)) := (rfl)

/-- Entrywise evaluation of `zDiffMinus`. -/
@[simp] theorem zDiffMinus_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dx : ℝ) (φ : ℤ → V) (i : ℤ) :
    zDiffMinus dx φ i = dx⁻¹ • (φ i - φ (i - 1)) := (rfl)

/-- Vanishing of `zDiffMinus` on the zero function. -/
@[simp] theorem zDiffMinus_zero {V : Type*} [AddCommGroup V] [Module ℝ V] (dx : ℝ) :
    zDiffMinus dx (0 : ℤ → V) = 0 := by
  ext i; simp

/-- Additivity of `zDiffMinus`. -/
theorem zDiffMinus_add {V : Type*} [AddCommGroup V] [Module ℝ V] (dx : ℝ) (φ ψ : ℤ → V) :
    zDiffMinus dx (φ + ψ) = zDiffMinus dx φ + zDiffMinus dx ψ := by
  ext i; simp only [zDiffMinus_apply, Pi.add_apply, ← smul_add]; congr 1; abel

/-- Linearity under subtraction for `zDiffMinus`. -/
theorem zDiffMinus_sub {V : Type*} [AddCommGroup V] [Module ℝ V] (dx : ℝ) (φ ψ : ℤ → V) :
    zDiffMinus dx (φ - ψ) = zDiffMinus dx φ - zDiffMinus dx ψ := by
  ext i; simp only [zDiffMinus_apply, Pi.sub_apply, ← smul_sub]; congr 1; abel

/-- Negation property of `zDiffMinus`. -/
theorem zDiffMinus_neg {V : Type*} [AddCommGroup V] [Module ℝ V] (dx : ℝ) (φ : ℤ → V) :
    zDiffMinus dx (-φ) = -zDiffMinus dx φ := by
  ext i; simp only [zDiffMinus_apply, Pi.neg_apply, ← smul_neg]; congr 1; abel

/-- Scalar homogeneity of `zDiffMinus`. -/
theorem zDiffMinus_smul {V : Type*} [AddCommGroup V] [Module ℝ V] (dx c : ℝ) (φ : ℤ → V) :
    zDiffMinus dx (c • φ) = c • zDiffMinus dx φ := by
  ext i; simp only [zDiffMinus_apply, Pi.smul_apply, ← smul_sub, smul_comm dx⁻¹ c]

private lemma sum_Icc_shift_one {V : Type*} [AddCommGroup V] (a b : ℤ) (hab : a ≤ b)
    (f : ℤ → V) :
    ∑ i ∈ Finset.Icc a b, f (i + 1) = (∑ i ∈ Finset.Icc a b, f i) + f (b + 1) - f a := by
  have hbij : ∑ i ∈ Finset.Icc a b, f (i + 1) = ∑ j ∈ Finset.Icc (a + 1) (b + 1), f j := by
    refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
    · intro i _ j _ hij; omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      exact ⟨j - 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
  have h1 : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have h2 : Finset.Icc a (b + 1) = insert a (Finset.Icc (a + 1) (b + 1)) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hn1 : b + 1 ∉ Finset.Icc a b := by simp only [Finset.mem_Icc]; omega
  have hn2 : a ∉ Finset.Icc (a + 1) (b + 1) := by simp only [Finset.mem_Icc]; omega
  have hs1 : ∑ j ∈ Finset.Icc a (b + 1), f j = f (b + 1) + ∑ j ∈ Finset.Icc a b, f j := by
    rw [h1, Finset.sum_insert hn1]
  have hs2 : ∑ j ∈ Finset.Icc a (b + 1), f j = f a + ∑ j ∈ Finset.Icc (a + 1) (b + 1), f j := by
    rw [h2, Finset.sum_insert hn2]
  rw [hbij]
  have hdiff : f a + ∑ j ∈ Finset.Icc (a + 1) (b + 1), f j =
      f (b + 1) + ∑ j ∈ Finset.Icc a b, f j := hs2.symm.trans hs1
  exact eq_sub_of_add_eq' (by rw [add_comm (∑ j ∈ Finset.Icc a b, f j)]; exact hdiff)

/-- Telescoping sum of `zDiffPlus` over `Finset.Icc a b`. -/
theorem sum_Icc_zDiffPlus {V : Type*} [AddCommGroup V] [Module ℝ V]
    {a b : ℤ} (hab : a ≤ b) (dx : ℝ) (φ : ℤ → V) :
    ∑ i ∈ Finset.Icc a b, zDiffPlus dx φ i = dx⁻¹ • (φ (b + 1) - φ a) := by
  simp only [zDiffPlus_apply, ← Finset.smul_sum, Finset.sum_sub_distrib,
    sum_Icc_shift_one a b hab]
  congr 1; abel

/-- Telescoping sum of `zDiffMinus` over `Finset.Icc a b`. -/
theorem sum_Icc_zDiffMinus {V : Type*} [AddCommGroup V] [Module ℝ V]
    {a b : ℤ} (hab : a ≤ b) (dx : ℝ) (φ : ℤ → V) :
    ∑ i ∈ Finset.Icc a b, zDiffMinus dx φ i = dx⁻¹ • (φ b - φ (a - 1)) := by
  have hshift : ∑ i ∈ Finset.Icc a b, zDiffMinus dx φ i =
      ∑ j ∈ Finset.Icc (a - 1) (b - 1), zDiffPlus dx φ j := by
    refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
    · intro i _ j _ hij; omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      exact ⟨j + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro i _; simp [zDiffMinus_apply, zDiffPlus_apply]
  rw [hshift, sum_Icc_zDiffPlus (by omega)]
  simp [sub_add_cancel]

/-- Zero-BC telescoping sum `∑ i ∈ [a, b], zDiffMinus dx φ i = 0` when `φ (a - 1) = 0` and
`φ b = 0`. -/
theorem sum_zDiffMinus_zeroBC {V : Type*} [AddCommGroup V] [Module ℝ V]
    {a b : ℤ} (dx : ℝ) (φ : ℤ → V) (ha : φ (a - 1) = 0) (hb : φ b = 0) :
    ∑ i ∈ Finset.Icc a b, zDiffMinus dx φ i = 0 := by
  by_cases hab : a ≤ b
  · rw [sum_Icc_zDiffMinus hab, ha, hb, sub_zero, smul_zero]
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- Zero-BC telescoping sum over `[a, b + 1]` when `φ` vanishes outside `[a, b]`. -/
theorem sum_zDiffMinus_zeroBC_of_outside {V : Type*} [AddCommGroup V] [Module ℝ V]
    {a b : ℤ} (dx : ℝ) (φ : ℤ → V) (hvan : ∀ i ∉ Finset.Icc a b, φ i = 0) :
    ∑ i ∈ Finset.Icc a (b + 1), zDiffMinus dx φ i = 0 := by
  refine sum_zDiffMinus_zeroBC dx φ (hvan (a - 1) ?_) (hvan (b + 1) ?_) <;>
    simp only [Finset.mem_Icc] <;> omega

/-- Zero-BC telescoping sum `∑ i ∈ [a, b], zDiffPlus dx φ i = 0` when `φ a = 0` and
`φ (b + 1) = 0`. -/
theorem sum_zDiffPlus_zeroBC {V : Type*} [AddCommGroup V] [Module ℝ V]
    {a b : ℤ} (dx : ℝ) (φ : ℤ → V) (ha : φ a = 0) (hb : φ (b + 1) = 0) :
    ∑ i ∈ Finset.Icc a b, zDiffPlus dx φ i = 0 := by
  by_cases hab : a ≤ b
  · rw [sum_Icc_zDiffPlus hab, ha, hb, sub_zero, smul_zero]
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- Boundary-term summation by parts identity for `zDiffPlus` on `Finset.Icc a b`. -/
theorem sumByParts_zDiffPlus_Icc {n : Type*} [Fintype n] {a b : ℤ} (hab : a ≤ b)
    (dx : ℝ) (ζ φ : ℤ → n → ℝ) :
    ∑ i ∈ Finset.Icc a b, ζ i ⬝ᵥ zDiffPlus dx φ i =
      -∑ i ∈ Finset.Icc a b, zDiffMinus dx ζ i ⬝ᵥ φ i +
        dx⁻¹ * (ζ b ⬝ᵥ φ (b + 1) - ζ (a - 1) ⬝ᵥ φ a) := by
  have hshift : ∑ i ∈ Finset.Icc a b, ζ i ⬝ᵥ φ (i + 1) =
      (∑ i ∈ Finset.Icc a b, ζ (i - 1) ⬝ᵥ φ i) + ζ b ⬝ᵥ φ (b + 1) - ζ (a - 1) ⬝ᵥ φ a := by
    have h := sum_Icc_shift_one a b hab (fun j ↦ ζ (j - 1) ⬝ᵥ φ j)
    simpa [add_sub_cancel_right] using h
  have hlhs : ∑ i ∈ Finset.Icc a b, ζ i ⬝ᵥ zDiffPlus dx φ i =
      dx⁻¹ * (∑ i ∈ Finset.Icc a b, ζ i ⬝ᵥ φ (i + 1) - ∑ i ∈ Finset.Icc a b, ζ i ⬝ᵥ φ i) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [zDiffPlus_apply, dotProduct_smul, dotProduct_sub, smul_eq_mul]
    ring
  have hrhs : -∑ i ∈ Finset.Icc a b, zDiffMinus dx ζ i ⬝ᵥ φ i =
      dx⁻¹ * (∑ i ∈ Finset.Icc a b, ζ (i - 1) ⬝ᵥ φ i - ∑ i ∈ Finset.Icc a b, ζ i ⬝ᵥ φ i) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [zDiffMinus_apply, smul_dotProduct, sub_dotProduct, smul_eq_mul]
    ring
  rw [hlhs, hshift, hrhs]
  ring

/-- **Lemma (`lemma:SumbyParts`, zero-BC `D⁺`)**:
`∑ i ∈ [a, b], ζ_i ⬝ᵥ D⁺ φ_i = - ∑ i ∈ [a, b], D⁻ ζ_i ⬝ᵥ φ_i` when `φ (b + 1) = 0` and
`ζ (a - 1) = 0`. -/
theorem sumByParts_zeroBC {n : Type*} [Fintype n] {a b : ℤ}
    (dx : ℝ) (ζ φ : ℤ → n → ℝ) (hφ : φ (b + 1) = 0) (hζ : ζ (a - 1) = 0) :
    ∑ i ∈ Finset.Icc a b, ζ i ⬝ᵥ zDiffPlus dx φ i =
      -∑ i ∈ Finset.Icc a b, zDiffMinus dx ζ i ⬝ᵥ φ i := by
  by_cases hab : a ≤ b
  · rw [sumByParts_zDiffPlus_Icc hab, hφ, hζ]
    simp
  · simp [Finset.Icc_eq_empty (by omega)]

/-- **Lemma (`lemma:SumbyParts`, zero-BC `D⁻`)**:
`∑ i ∈ [a, b], ζ_i ⬝ᵥ D⁻ φ_i = - ∑ i ∈ [a, b], D⁺ ζ_i ⬝ᵥ φ_i` when `ζ (b + 1) = 0` and
`φ (a - 1) = 0`. -/
theorem sumByParts_zDiffMinus_zeroBC {n : Type*} [Fintype n] {a b : ℤ}
    (dx : ℝ) (ζ φ : ℤ → n → ℝ) (hζ : ζ (b + 1) = 0) (hφ : φ (a - 1) = 0) :
    ∑ i ∈ Finset.Icc a b, ζ i ⬝ᵥ zDiffMinus dx φ i =
      -∑ i ∈ Finset.Icc a b, zDiffPlus dx ζ i ⬝ᵥ φ i := by
  have h := sumByParts_zeroBC dx φ ζ hζ hφ
  have h1 : ∑ i ∈ Finset.Icc a b, φ i ⬝ᵥ zDiffPlus dx ζ i =
      ∑ i ∈ Finset.Icc a b, zDiffPlus dx ζ i ⬝ᵥ φ i :=
    Finset.sum_congr rfl fun i _ ↦ dotProduct_comm _ _
  have h2 : ∑ i ∈ Finset.Icc a b, zDiffMinus dx φ i ⬝ᵥ ζ i =
      ∑ i ∈ Finset.Icc a b, ζ i ⬝ᵥ zDiffMinus dx φ i :=
    Finset.sum_congr rfl fun i _ ↦ dotProduct_comm _ _
  rw [h1, h2] at h
  linarith

/-- Zero-BC summation by parts under compact support inside `Finset.Icc a b`. -/
theorem sumByParts_zeroBC_of_outside {n : Type*} [Fintype n] {a b : ℤ}
    (dx : ℝ) (ζ φ : ℤ → n → ℝ) (hvan : ∀ i ∉ Finset.Icc a b, ζ i = 0 ∧ φ i = 0) :
    ∑ i ∈ Finset.Icc a b, ζ i ⬝ᵥ zDiffPlus dx φ i =
      -∑ i ∈ Finset.Icc a b, zDiffMinus dx ζ i ⬝ᵥ φ i := by
  refine sumByParts_zeroBC dx ζ φ (hvan (b + 1) ?_).2 (hvan (a - 1) ?_).1 <;>
    simp only [Finset.mem_Icc] <;> omega

/-! ### 3. Difference Bound, Advection Positivity, and Repaired Boundedness -/

/-- **Lemma (`lemma:boundforDp`, scalar form)**:
`∑ i, (D⁺ u_i)² ≤ (4 / Δx²) ∑ i, u_i²` for `Δx ≠ 0`. -/
theorem sum_diffPlus_scalar_sq_le {Nx : ℕ} [NeZero Nx] (dx : ℝ) (hdx : dx ≠ 0)
    (u : Fin Nx → ℝ) :
    ∑ i : Fin Nx, diffPlus dx u i ^ 2 ≤ (4 / dx ^ 2) * ∑ i : Fin Nx, u i ^ 2 := by
  have hpt : ∀ i : Fin Nx, (u (i + 1) - u i) ^ 2 ≤ 2 * u (i + 1) ^ 2 + 2 * u i ^ 2 := by
    intro i; linarith [sq_nonneg (u (i + 1) + u i)]
  have hshift : ∑ i : Fin Nx, u (i + 1) ^ 2 = ∑ i : Fin Nx, u i ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight (1 : Fin Nx)) _ _ fun _ ↦ rfl
  have hsum : ∑ i : Fin Nx, (u (i + 1) - u i) ^ 2 ≤ 4 * ∑ i : Fin Nx, u i ^ 2 := by
    calc ∑ i : Fin Nx, (u (i + 1) - u i) ^ 2
        ≤ ∑ i : Fin Nx, (2 * u (i + 1) ^ 2 + 2 * u i ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hpt i
      _ = 2 * ∑ i : Fin Nx, u (i + 1) ^ 2 + 2 * ∑ i : Fin Nx, u i ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 4 * ∑ i : Fin Nx, u i ^ 2 := by rw [hshift]; ring
  calc ∑ i : Fin Nx, diffPlus dx u i ^ 2
      = (dx⁻¹) ^ 2 * ∑ i : Fin Nx, (u (i + 1) - u i) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [diffPlus_apply, smul_eq_mul, mul_pow]
    _ ≤ (dx⁻¹) ^ 2 * (4 * ∑ i : Fin Nx, u i ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = (4 / dx ^ 2) * ∑ i : Fin Nx, u i ^ 2 := by field_simp [hdx]

/-- **Lemma (`lemma:boundforDp`, vector form)**:
`∑ i, (D⁺ φ_i)ᵀ (D⁺ φ_i) ≤ (4 / Δx²) ∑ i, φ_iᵀ φ_i` for `Δx ≠ 0`. -/
theorem sum_diffPlus_sq_le {Nx : ℕ} [NeZero Nx] {n : Type*} [Fintype n]
    (dx : ℝ) (hdx : dx ≠ 0) (φ : Fin Nx → n → ℝ) :
    ∑ i : Fin Nx, diffPlus dx φ i ⬝ᵥ diffPlus dx φ i ≤
      (4 / dx ^ 2) * ∑ i : Fin Nx, φ i ⬝ᵥ φ i := by
  simp only [dotProduct]
  rw [Finset.sum_comm]
  have hswap : (4 / dx ^ 2) * ∑ i : Fin Nx, ∑ k : n, φ i k * φ i k =
      ∑ k : n, (4 / dx ^ 2) * ∑ i : Fin Nx, φ i k * φ i k := by
    rw [Finset.sum_comm, Finset.mul_sum]
  rw [hswap]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simpa only [sq, diffPlus_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] using
    sum_diffPlus_scalar_sq_le dx hdx (fun i ↦ φ i k)

/-- **Lemma (`lemma:boundforDp`, zero-BC vector form)**:
`∑ i ∈ [a, b], (D⁺ φ_i)ᵀ (D⁺ φ_i) ≤ (4 / Δx²) ∑ i ∈ [a, b], φ_iᵀ φ_i` when `φ (b + 1) = 0`
and `Δx ≠ 0`. -/
theorem boundForDp_zeroBC {n : Type*} [Fintype n] {a b : ℤ}
    (dx : ℝ) (hdx : dx ≠ 0) (φ : ℤ → n → ℝ) (hφ : φ (b + 1) = 0) :
    ∑ i ∈ Finset.Icc a b, zDiffPlus dx φ i ⬝ᵥ zDiffPlus dx φ i ≤
      (4 / dx ^ 2) * ∑ i ∈ Finset.Icc a b, φ i ⬝ᵥ φ i := by
  by_cases hab : a ≤ b
  · have hpt : ∀ i ∈ Finset.Icc a b,
        (φ (i + 1) - φ i) ⬝ᵥ (φ (i + 1) - φ i) ≤
          2 * (φ (i + 1) ⬝ᵥ φ (i + 1)) + 2 * (φ i ⬝ᵥ φ i) := by
      intro i _
      have hnonneg : 0 ≤ (φ (i + 1) + φ i) ⬝ᵥ (φ (i + 1) + φ i) :=
        Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
      rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (φ i) (φ (i + 1))]
        at hnonneg
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (φ i) (φ (i + 1))]
      linarith
    have hshift : ∑ i ∈ Finset.Icc a b, φ (i + 1) ⬝ᵥ φ (i + 1) ≤
        ∑ i ∈ Finset.Icc a b, φ i ⬝ᵥ φ i := by
      rw [sum_Icc_shift_one a b hab (fun j ↦ φ j ⬝ᵥ φ j), hφ, dotProduct_zero, add_zero]
      have hnonneg : 0 ≤ φ a ⬝ᵥ φ a := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
      linarith
    have hsum : ∑ i ∈ Finset.Icc a b, (φ (i + 1) - φ i) ⬝ᵥ (φ (i + 1) - φ i) ≤
        4 * ∑ i ∈ Finset.Icc a b, φ i ⬝ᵥ φ i := by
      calc ∑ i ∈ Finset.Icc a b, (φ (i + 1) - φ i) ⬝ᵥ (φ (i + 1) - φ i)
          ≤ ∑ i ∈ Finset.Icc a b, (2 * (φ (i + 1) ⬝ᵥ φ (i + 1)) + 2 * (φ i ⬝ᵥ φ i)) :=
            Finset.sum_le_sum hpt
        _ = 2 * ∑ i ∈ Finset.Icc a b, φ (i + 1) ⬝ᵥ φ (i + 1) +
              2 * ∑ i ∈ Finset.Icc a b, φ i ⬝ᵥ φ i := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 4 * ∑ i ∈ Finset.Icc a b, φ i ⬝ᵥ φ i := by linarith
    calc ∑ i ∈ Finset.Icc a b, zDiffPlus dx φ i ⬝ᵥ zDiffPlus dx φ i
        = (dx⁻¹) ^ 2 * ∑ i ∈ Finset.Icc a b, (φ (i + 1) - φ i) ⬝ᵥ (φ (i + 1) - φ i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [zDiffPlus_apply, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
      _ ≤ (dx⁻¹) ^ 2 * (4 * ∑ i ∈ Finset.Icc a b, φ i ⬝ᵥ φ i) :=
            mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
      _ = (4 / dx ^ 2) * ∑ i ∈ Finset.Icc a b, φ i ⬝ᵥ φ i := by field_simp [hdx]
  · simp [Finset.Icc_eq_empty (by omega)]

/-- Zero-BC difference bound under compact support inside `Finset.Icc a b` (`Δx ≠ 0`). -/
theorem boundForDp_zeroBC_of_outside {n : Type*} [Fintype n] {a b : ℤ}
    (dx : ℝ) (hdx : dx ≠ 0) (φ : ℤ → n → ℝ) (hvan : ∀ i ∉ Finset.Icc a b, φ i = 0) :
    ∑ i ∈ Finset.Icc a b, zDiffPlus dx φ i ⬝ᵥ zDiffPlus dx φ i ≤
      (4 / dx ^ 2) * ∑ i ∈ Finset.Icc a b, φ i ⬝ᵥ φ i := by
  refine boundForDp_zeroBC dx hdx φ (hvan (b + 1) ?_)
  simp only [Finset.mem_Icc]
  omega

private lemma diffPlus_mulVec_comm {Nx : ℕ} [NeZero Nx] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (dx : ℝ) (g : Fin Nx → Fin n → ℝ) (i : Fin Nx) :
    diffPlus dx (fun j ↦ A *ᵥ g j) i = A *ᵥ diffPlus dx g i := by
  simp only [diffPlus_apply, Matrix.mulVec_smul, Matrix.mulVec_sub]

private lemma diffMinus_mulVec_comm {Nx : ℕ} [NeZero Nx] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (dx : ℝ) (g : Fin Nx → Fin n → ℝ) (i : Fin Nx) :
    diffMinus dx (fun j ↦ A *ᵥ g j) i = A *ᵥ diffMinus dx g i := by
  simp only [diffMinus_apply, Matrix.mulVec_smul, Matrix.mulVec_sub]

/-- Adjoint relation for `advecOp`: `∑ ζ_i ⬝ᵥ L φ_i = - ∑ φ_i ⬝ᵥ (A⁺ D⁺ + A⁻ D⁻) ζ_i`. -/
theorem sum_dotProduct_advecOp {Nx : ℕ} [NeZero Nx] (N : ℕ) (dx : ℝ)
    (ζ φ : Fin Nx → Fin N → ℝ) :
    ∑ i : Fin Nx, ζ i ⬝ᵥ advecOp N dx φ i =
      -∑ i : Fin Nx, φ i ⬝ᵥ advecOpAdj N dx ζ i := by
  have hpos : ∑ i : Fin Nx, ζ i ⬝ᵥ (fluxMatrixPos N *ᵥ diffMinus dx φ i) =
      -∑ i : Fin Nx, φ i ⬝ᵥ (fluxMatrixPos N *ᵥ diffPlus dx ζ i) := by
    calc ∑ i : Fin Nx, ζ i ⬝ᵥ (fluxMatrixPos N *ᵥ diffMinus dx φ i)
        = ∑ i : Fin Nx, (fluxMatrixPos N *ᵥ ζ i) ⬝ᵥ diffMinus dx φ i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, fluxMatrixPos_transpose]
      _ = -∑ i : Fin Nx, diffPlus dx (fun j ↦ fluxMatrixPos N *ᵥ ζ j) i ⬝ᵥ φ i :=
            sumByParts_diffMinus dx (fun j ↦ fluxMatrixPos N *ᵥ ζ j) φ
      _ = -∑ i : Fin Nx, φ i ⬝ᵥ (fluxMatrixPos N *ᵥ diffPlus dx ζ i) := by
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [diffPlus_mulVec_comm, dotProduct_comm]
  have hneg : ∑ i : Fin Nx, ζ i ⬝ᵥ (fluxMatrixNeg N *ᵥ diffPlus dx φ i) =
      -∑ i : Fin Nx, φ i ⬝ᵥ (fluxMatrixNeg N *ᵥ diffMinus dx ζ i) := by
    calc ∑ i : Fin Nx, ζ i ⬝ᵥ (fluxMatrixNeg N *ᵥ diffPlus dx φ i)
        = ∑ i : Fin Nx, (fluxMatrixNeg N *ᵥ ζ i) ⬝ᵥ diffPlus dx φ i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, fluxMatrixNeg_transpose]
      _ = -∑ i : Fin Nx, diffMinus dx (fun j ↦ fluxMatrixNeg N *ᵥ ζ j) i ⬝ᵥ φ i :=
            sumByParts_diffPlus dx (fun j ↦ fluxMatrixNeg N *ᵥ ζ j) φ
      _ = -∑ i : Fin Nx, φ i ⬝ᵥ (fluxMatrixNeg N *ᵥ diffMinus dx ζ i) := by
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [diffMinus_mulVec_comm, dotProduct_comm]
  simp only [advecOp_apply, advecOpAdj_apply, dotProduct_add, Finset.sum_add_distrib]
  linarith

/-- **Lemma (`lemma:Positivity`, Part 1)**:
`∑ g_i ⬝ᵥ L g_i = (Δx / 2) ∑ (D⁺ g_i) ⬝ᵥ (|A| *ᵥ D⁺ g_i)`. -/
theorem sum_advecOp_self {Nx : ℕ} [NeZero Nx] (N : ℕ) (dx : ℝ)
    (g : Fin Nx → Fin N → ℝ) :
    ∑ i : Fin Nx, g i ⬝ᵥ advecOp N dx g i =
      (dx / 2) * ∑ i : Fin Nx, diffPlus dx g i ⬝ᵥ (absFluxMatrix N *ᵥ diffPlus dx g i) := by
  by_cases hdx : dx = 0
  · subst hdx; simp [advecOp_apply, diffMinus_apply, diffPlus_apply]
  · have hpos_shift : ∑ i : Fin Nx, g i ⬝ᵥ (fluxMatrixPos N *ᵥ diffMinus dx g i) =
        ∑ i : Fin Nx, g (i + 1) ⬝ᵥ (fluxMatrixPos N *ᵥ diffPlus dx g i) :=
      (Fintype.sum_equiv (Equiv.addRight (1 : Fin Nx))
        (fun i ↦ g (i + 1) ⬝ᵥ (fluxMatrixPos N *ᵥ diffPlus dx g i))
        (fun i ↦ g i ⬝ᵥ (fluxMatrixPos N *ᵥ diffMinus dx g i))
        fun i ↦ by rw [diffPlus_eq_diffMinus_succ]; rfl).symm
    have hpos_sbp : ∑ i : Fin Nx, g i ⬝ᵥ (fluxMatrixPos N *ᵥ diffMinus dx g i) =
        -∑ i : Fin Nx, g i ⬝ᵥ (fluxMatrixPos N *ᵥ diffPlus dx g i) := by
      calc ∑ i : Fin Nx, g i ⬝ᵥ (fluxMatrixPos N *ᵥ diffMinus dx g i)
          = ∑ i : Fin Nx, (fluxMatrixPos N *ᵥ g i) ⬝ᵥ diffMinus dx g i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, fluxMatrixPos_transpose]
        _ = -∑ i : Fin Nx, diffPlus dx (fun j ↦ fluxMatrixPos N *ᵥ g j) i ⬝ᵥ g i :=
              sumByParts_diffMinus dx (fun j ↦ fluxMatrixPos N *ᵥ g j) g
        _ = -∑ i : Fin Nx, g i ⬝ᵥ (fluxMatrixPos N *ᵥ diffPlus dx g i) := by
              congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [diffPlus_mulVec_comm, dotProduct_comm]
    have hpos_eq : 2 * ∑ i : Fin Nx, g i ⬝ᵥ (fluxMatrixPos N *ᵥ diffMinus dx g i) =
        dx * ∑ i : Fin Nx, diffPlus dx g i ⬝ᵥ (fluxMatrixPos N *ᵥ diffPlus dx g i) := by
      calc 2 * ∑ i : Fin Nx, g i ⬝ᵥ (fluxMatrixPos N *ᵥ diffMinus dx g i)
          = ∑ i : Fin Nx, g (i + 1) ⬝ᵥ (fluxMatrixPos N *ᵥ diffPlus dx g i) -
              ∑ i : Fin Nx, g i ⬝ᵥ (fluxMatrixPos N *ᵥ diffPlus dx g i) := by linarith
        _ = ∑ i : Fin Nx, (g (i + 1) - g i) ⬝ᵥ (fluxMatrixPos N *ᵥ diffPlus dx g i) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ (sub_dotProduct _ _ _).symm
        _ = dx * ∑ i : Fin Nx, diffPlus dx g i ⬝ᵥ (fluxMatrixPos N *ᵥ diffPlus dx g i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hsmul : g (i + 1) - g i = dx • diffPlus dx g i := by
              rw [diffPlus_apply, smul_smul, mul_inv_cancel₀ hdx, one_smul]
            rw [hsmul, smul_dotProduct, smul_eq_mul]
    have hneg_sbp : ∑ i : Fin Nx, g i ⬝ᵥ (fluxMatrixNeg N *ᵥ diffPlus dx g i) =
        -∑ i : Fin Nx, g (i + 1) ⬝ᵥ (fluxMatrixNeg N *ᵥ diffPlus dx g i) := by
      calc ∑ i : Fin Nx, g i ⬝ᵥ (fluxMatrixNeg N *ᵥ diffPlus dx g i)
          = ∑ i : Fin Nx, (fluxMatrixNeg N *ᵥ g i) ⬝ᵥ diffPlus dx g i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, fluxMatrixNeg_transpose]
        _ = -∑ i : Fin Nx, diffMinus dx (fun j ↦ fluxMatrixNeg N *ᵥ g j) i ⬝ᵥ g i :=
              sumByParts_diffPlus dx (fun j ↦ fluxMatrixNeg N *ᵥ g j) g
        _ = -∑ i : Fin Nx, g i ⬝ᵥ (fluxMatrixNeg N *ᵥ diffMinus dx g i) := by
              congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [diffMinus_mulVec_comm, dotProduct_comm]
        _ = -∑ i : Fin Nx, g (i + 1) ⬝ᵥ (fluxMatrixNeg N *ᵥ diffPlus dx g i) := by
              congr 1
              exact (Fintype.sum_equiv (Equiv.addRight (1 : Fin Nx))
                (fun i ↦ g (i + 1) ⬝ᵥ (fluxMatrixNeg N *ᵥ diffPlus dx g i))
                (fun i ↦ g i ⬝ᵥ (fluxMatrixNeg N *ᵥ diffMinus dx g i))
                fun i ↦ by rw [diffPlus_eq_diffMinus_succ]; rfl).symm
    have hneg_eq : 2 * ∑ i : Fin Nx, g i ⬝ᵥ (fluxMatrixNeg N *ᵥ diffPlus dx g i) =
        -dx * ∑ i : Fin Nx, diffPlus dx g i ⬝ᵥ (fluxMatrixNeg N *ᵥ diffPlus dx g i) := by
      calc 2 * ∑ i : Fin Nx, g i ⬝ᵥ (fluxMatrixNeg N *ᵥ diffPlus dx g i)
          = ∑ i : Fin Nx, g i ⬝ᵥ (fluxMatrixNeg N *ᵥ diffPlus dx g i) -
              ∑ i : Fin Nx, g (i + 1) ⬝ᵥ (fluxMatrixNeg N *ᵥ diffPlus dx g i) := by linarith
        _ = -∑ i : Fin Nx, (g (i + 1) - g i) ⬝ᵥ (fluxMatrixNeg N *ᵥ diffPlus dx g i) := by
            rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [sub_dotProduct]; ring
        _ = -dx * ∑ i : Fin Nx, diffPlus dx g i ⬝ᵥ (fluxMatrixNeg N *ᵥ diffPlus dx g i) := by
            rw [neg_mul, Finset.mul_sum]; congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hsmul : g (i + 1) - g i = dx • diffPlus dx g i := by
              rw [diffPlus_apply, smul_smul, mul_inv_cancel₀ hdx, one_smul]
            rw [hsmul, smul_dotProduct, smul_eq_mul]
    have hcomb : ∑ i : Fin Nx, diffPlus dx g i ⬝ᵥ (absFluxMatrix N *ᵥ diffPlus dx g i) =
        ∑ i : Fin Nx, diffPlus dx g i ⬝ᵥ (fluxMatrixPos N *ᵥ diffPlus dx g i) -
          ∑ i : Fin Nx, diffPlus dx g i ⬝ᵥ (fluxMatrixNeg N *ᵥ diffPlus dx g i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [absFluxMatrix_eq_pos_sub_neg, Matrix.sub_mulVec, dotProduct_sub]
    simp only [advecOp_apply, dotProduct_add, Finset.sum_add_distrib]
    linear_combination (1 / 2 : ℝ) * hpos_eq + (1 / 2 : ℝ) * hneg_eq - (dx / 2) * hcomb

/-- Nonnegativity `0 ≤ ∑ g_i ⬝ᵥ L g_i` when `0 ≤ Δx` (`lemma:Positivity`). -/
theorem sum_advecOp_self_nonneg {Nx : ℕ} [NeZero Nx] (N : ℕ) {dx : ℝ} (hdx : 0 ≤ dx)
    (g : Fin Nx → Fin N → ℝ) :
    0 ≤ ∑ i : Fin Nx, g i ⬝ᵥ advecOp N dx g i := by
  rw [sum_advecOp_self]
  refine mul_nonneg (by linarith) ?_
  exact Finset.sum_nonneg fun i _ ↦ dotProduct_absFluxMatrix_nonneg N (diffPlus dx g i)

/-- **Repaired Lemma (`lemma:Positivity`, Part 2 / `eq:Thm1Eq15`)**:
`∑ g₁_i ⬝ᵥ L g₀_i = (Δx / 2) ∑ D⁺ g₁_i ⬝ᵥ (|A| *ᵥ D⁺ g₁_i)`
`- ∑ (g₀_i - g₁_i) ⬝ᵥ (A⁺ D⁺ + A⁻ D⁻) g₁_i` (repairs the `+` sign typo in `main.tex:1137`
to match `eq:Thm1Eq15` at `main.tex:1260`). -/
theorem sum_advecOp_step {Nx : ℕ} [NeZero Nx] (N : ℕ) (dx : ℝ)
    (g₀ g₁ : Fin Nx → Fin N → ℝ) :
    ∑ i : Fin Nx, g₁ i ⬝ᵥ advecOp N dx g₀ i =
      (dx / 2) * ∑ i : Fin Nx, diffPlus dx g₁ i ⬝ᵥ (absFluxMatrix N *ᵥ diffPlus dx g₁ i) -
        ∑ i : Fin Nx, (g₀ i - g₁ i) ⬝ᵥ advecOpAdj N dx g₁ i := by
  have hg : g₀ = g₁ + (g₀ - g₁) := by ext i k; simp
  have hsplit : ∑ i : Fin Nx, g₁ i ⬝ᵥ advecOp N dx g₀ i =
      ∑ i : Fin Nx, g₁ i ⬝ᵥ advecOp N dx g₁ i +
        ∑ i : Fin Nx, g₁ i ⬝ᵥ advecOp N dx (g₀ - g₁) i := by
    conv_lhs => rw [hg, advecOp_add]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.add_apply, dotProduct_add]
  rw [hsplit, sum_advecOp_self, sum_dotProduct_advecOp]
  simp only [Pi.sub_apply]
  ring

/-- **Repaired Lemma (`lemma:boundedness`, quadrature-diagonal form)**:
`∑ ‖(A⁺ D⁺ + A⁻ D⁻) g_i‖² ≤ 2 ∑ v̂(D⁺ g_i)ᵀ M² v̂(D⁺ g_i)`. -/
theorem sum_advecOpAdj_sq_le_hat {Nx : ℕ} [NeZero Nx] (N : ℕ) (dx : ℝ)
    (g : Fin Nx → Fin N → ℝ) :
    ∑ i : Fin Nx, advecOpAdj N dx g i ⬝ᵥ advecOpAdj N dx g i ≤
      2 * ∑ i : Fin Nx, hatMicVec N (diffPlus dx g i) ⬝ᵥ
        ((nodeDiagMatrix N ^ 2) *ᵥ hatMicVec N (diffPlus dx g i)) := by
  have hpt : ∀ i : Fin Nx,
      advecOpAdj N dx g i ⬝ᵥ advecOpAdj N dx g i ≤
        2 * ((fluxMatrixPos N *ᵥ diffPlus dx g i) ⬝ᵥ (fluxMatrixPos N *ᵥ diffPlus dx g i)) +
          2 * ((fluxMatrixNeg N *ᵥ diffMinus dx g i) ⬝ᵥ
            (fluxMatrixNeg N *ᵥ diffMinus dx g i)) := by
    intro i
    let u := fluxMatrixPos N *ᵥ diffPlus dx g i
    let v := fluxMatrixNeg N *ᵥ diffMinus dx g i
    have hnonneg : 0 ≤ (u - v) ⬝ᵥ (u - v) := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm v u] at hnonneg
    change (u + v) ⬝ᵥ (u + v) ≤ 2 * (u ⬝ᵥ u) + 2 * (v ⬝ᵥ v)
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm v u]
    linarith
  have hshift :
      ∑ i : Fin Nx, (fluxMatrixNeg N *ᵥ diffMinus dx g i) ⬝ᵥ
          (fluxMatrixNeg N *ᵥ diffMinus dx g i) =
        ∑ i : Fin Nx, (fluxMatrixNeg N *ᵥ diffPlus dx g i) ⬝ᵥ
          (fluxMatrixNeg N *ᵥ diffPlus dx g i) :=
    (Fintype.sum_equiv (Equiv.addRight (1 : Fin Nx))
      (fun i ↦ (fluxMatrixNeg N *ᵥ diffPlus dx g i) ⬝ᵥ (fluxMatrixNeg N *ᵥ diffPlus dx g i))
      (fun i ↦ (fluxMatrixNeg N *ᵥ diffMinus dx g i) ⬝ᵥ (fluxMatrixNeg N *ᵥ diffMinus dx g i))
      fun i ↦ by rw [diffPlus_eq_diffMinus_succ]; rfl).symm
  have hsqPos : ∀ d : Fin N → ℝ,
      (fluxMatrixPos N *ᵥ d) ⬝ᵥ (fluxMatrixPos N *ᵥ d) =
        d ⬝ᵥ ((fluxMatrixPos N ^ 2) *ᵥ d) := by
    intro d
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, fluxMatrixPos_transpose,
      Matrix.mulVec_mulVec, ← sq, dotProduct_comm]
  have hsqNeg : ∀ d : Fin N → ℝ,
      (fluxMatrixNeg N *ᵥ d) ⬝ᵥ (fluxMatrixNeg N *ᵥ d) =
        d ⬝ᵥ ((fluxMatrixNeg N ^ 2) *ᵥ d) := by
    intro d
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, fluxMatrixNeg_transpose,
      Matrix.mulVec_mulVec, ← sq, dotProduct_comm]
  calc ∑ i : Fin Nx, advecOpAdj N dx g i ⬝ᵥ advecOpAdj N dx g i
      ≤ ∑ i : Fin Nx,
          (2 * ((fluxMatrixPos N *ᵥ diffPlus dx g i) ⬝ᵥ (fluxMatrixPos N *ᵥ diffPlus dx g i)) +
            2 * ((fluxMatrixNeg N *ᵥ diffMinus dx g i) ⬝ᵥ
              (fluxMatrixNeg N *ᵥ diffMinus dx g i))) :=
        Finset.sum_le_sum fun i _ ↦ hpt i
    _ = 2 * ∑ i : Fin Nx, (fluxMatrixPos N *ᵥ diffPlus dx g i) ⬝ᵥ
            (fluxMatrixPos N *ᵥ diffPlus dx g i) +
          2 * ∑ i : Fin Nx, (fluxMatrixNeg N *ᵥ diffMinus dx g i) ⬝ᵥ
            (fluxMatrixNeg N *ᵥ diffMinus dx g i) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 2 * ∑ i : Fin Nx, (diffPlus dx g i) ⬝ᵥ
            (((fluxMatrixPos N) ^ 2 + (fluxMatrixNeg N) ^ 2) *ᵥ diffPlus dx g i) := by
        rw [hshift, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hsqPos, hsqNeg, Matrix.add_mulVec, dotProduct_add]; ring
    _ ≤ 2 * ∑ i : Fin Nx, hatMicVec N (diffPlus dx g i) ⬝ᵥ
          ((nodeDiagMatrix N ^ 2) *ᵥ hatMicVec N (diffPlus dx g i)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by norm_num)
        exact dotProduct_fluxMatrixPos_sq_add_neg_sq_le N (diffPlus dx g i)

/-- **Repaired Lemma (`lemma:boundedness`, sharp factor `2`, flux-plus-coupling form)**:
`∑ ‖(A⁺ D⁺ + A⁻ D⁻) g_i‖² ≤ 2 ∑ ((D⁺ g_i)ᵀ A² (D⁺ g_i) + (aᵀ D⁺ g_i)²)`. -/
theorem sum_advecOpAdj_sq_le_flux_add {Nx : ℕ} [NeZero Nx] (N : ℕ) (dx : ℝ)
    (g : Fin Nx → Fin N → ℝ) :
    ∑ i : Fin Nx, advecOpAdj N dx g i ⬝ᵥ advecOpAdj N dx g i ≤
      2 * ∑ i : Fin Nx,
        (diffPlus dx g i ⬝ᵥ ((fluxMatrix N ^ 2) *ᵥ diffPlus dx g i) +
          (scaledCouplingVec N ⬝ᵥ diffPlus dx g i) ^ 2) := by
  refine (sum_advecOpAdj_sq_le_hat N dx g).trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (pnPreservation_fluxMatrixSq_add N (diffPlus dx g i)).symm

/-- **Repaired Lemma (`lemma:boundedness`, `2 β_N` flux-plus-coupling form)**:
`∑ ‖(A⁺ D⁺ + A⁻ D⁻) g_i‖² ≤ 2 β_N ∑ ((D⁺ g_i)ᵀ A² (D⁺ g_i) + (aᵀ D⁺ g_i)²)`. -/
theorem sum_advecOpAdj_sq_le_betaN {Nx : ℕ} [NeZero Nx] (N : ℕ) (dx : ℝ)
    (g : Fin Nx → Fin N → ℝ) :
    ∑ i : Fin Nx, advecOpAdj N dx g i ⬝ᵥ advecOpAdj N dx g i ≤
      2 * betaN N * ∑ i : Fin Nx,
        (diffPlus dx g i ⬝ᵥ ((fluxMatrix N ^ 2) *ᵥ diffPlus dx g i) +
          (scaledCouplingVec N ⬝ᵥ diffPlus dx g i) ^ 2) := by
  have hnonneg : 0 ≤ ∑ i : Fin Nx,
      (diffPlus dx g i ⬝ᵥ ((fluxMatrix N ^ 2) *ᵥ diffPlus dx g i) +
        (scaledCouplingVec N ⬝ᵥ diffPlus dx g i) ^ 2) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [pnPreservation_fluxMatrixSq_add, sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, nodeDiagMatrix_def, Matrix.diagonal_transpose]
    exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
  have hbeta : 1 ≤ betaN N := le_trans (by norm_num) (two_le_betaN N)
  calc ∑ i : Fin Nx, advecOpAdj N dx g i ⬝ᵥ advecOpAdj N dx g i
      ≤ 2 * ∑ i : Fin Nx,
          (diffPlus dx g i ⬝ᵥ ((fluxMatrix N ^ 2) *ᵥ diffPlus dx g i) +
            (scaledCouplingVec N ⬝ᵥ diffPlus dx g i) ^ 2) :=
        sum_advecOpAdj_sq_le_flux_add N dx g
    _ = 2 * 1 * ∑ i : Fin Nx,
          (diffPlus dx g i ⬝ᵥ ((fluxMatrix N ^ 2) *ᵥ diffPlus dx g i) +
            (scaledCouplingVec N ⬝ᵥ diffPlus dx g i) ^ 2) := by ring
    _ ≤ 2 * betaN N * ∑ i : Fin Nx,
          (diffPlus dx g i ⬝ᵥ ((fluxMatrix N ^ 2) *ᵥ diffPlus dx g i) +
            (scaledCouplingVec N ⬝ᵥ diffPlus dx g i) ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbeta (by norm_num)) hnonneg

/-! ### 4. Source Discrepancy Counterexamples -/

private lemma fluxMatrix_one_eq_zero : fluxMatrix 1 = 0 := by
  ext i j
  rw [Fin.eq_zero i, Fin.eq_zero j, fluxMatrix_apply]
  simp

private lemma one_third_le_absFluxMatrix_one :
    (1 / 3 : ℝ) ≤ (![1] : Fin 1 → ℝ) ⬝ᵥ (absFluxMatrix 1 *ᵥ ![1]) := by
  let g : Fin 1 → ℝ := ![1]
  have ha : (scaledCouplingVec 1 ⬝ᵥ g) ^ 2 = 1 / 3 := by
    have hdot : scaledCouplingVec 1 ⬝ᵥ g = legendreRecA 0 := by
      simp [g, dotProduct, scaledCouplingVec_apply]
    rw [hdot, legendreRecA_zero]; norm_num
  have hM2 : hatMicVec 1 g ⬝ᵥ ((nodeDiagMatrix 1 ^ 2) *ᵥ hatMicVec 1 g) = 1 / 3 := by
    have h := pnPreservation_fluxMatrixSq_add 1 g
    rw [fluxMatrix_one_eq_zero, zero_pow (by norm_num), Matrix.zero_mulVec, dotProduct_zero,
      zero_add, ha] at h
    exact h.symm
  have hle : hatMicVec 1 g ⬝ᵥ ((nodeDiagMatrix 1 ^ 2) *ᵥ hatMicVec 1 g) ≤
      hatMicVec 1 g ⬝ᵥ (absNodeDiagMatrix 1 *ᵥ hatMicVec 1 g) := by
    have hM2_diag : nodeDiagMatrix 1 ^ 2 = Matrix.diagonal (fun k ↦ glNode 1 k ^ 2) := by
      rw [sq, nodeDiagMatrix_def, Matrix.diagonal_mul_diagonal]
      congr 1; ext k; ring
    rw [hM2_diag, absNodeDiagMatrix_def, dotProduct, dotProduct]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simp only [Matrix.mulVec_diagonal]
    have hsq_le : glNode 1 k ^ 2 ≤ |glNode 1 k| := by
      rw [← sq_abs (glNode 1 k), sq]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_glNode_lt_one 1 k).le
    have h1 : hatMicVec 1 g k * (glNode 1 k ^ 2 * hatMicVec 1 g k) =
        hatMicVec 1 g k ^ 2 * glNode 1 k ^ 2 := by ring
    have h2 : hatMicVec 1 g k * (|glNode 1 k| * hatMicVec 1 g k) =
        hatMicVec 1 g k ^ 2 * |glNode 1 k| := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)
  rw [pnPreservation_absFluxMatrix]
  linarith

/-- **Counterexample to unpatched `lemma:PnPreservation` (`main.tex:1125`)**:
for `N = 1` and `g = ![1]`, `gᵀ A² g = 0 < 1/3 = v̂ᵀ M² v̂`. -/
theorem pnPreservation_erratum_counterexample :
    let g : Fin 1 → ℝ := ![1]
    g ⬝ᵥ ((fluxMatrix 1 ^ 2) *ᵥ g) <
      hatMicVec 1 g ⬝ᵥ ((nodeDiagMatrix 1 ^ 2) *ᵥ hatMicVec 1 g) := by
  intro g
  have ha : 0 < (scaledCouplingVec 1 ⬝ᵥ g) ^ 2 := by
    have hdot : scaledCouplingVec 1 ⬝ᵥ g = legendreRecA 0 := by
      simp [g, dotProduct, scaledCouplingVec_apply]
    rw [hdot, legendreRecA_zero]; positivity
  linarith [pnPreservation_fluxMatrixSq_add 1 g]

/-- **Counterexample to unpatched `lemma:boundedness` (`main.tex:1145`)**:
for `N = 1`, `Nx = 2`, `dx = 1`, and `g = ![ ![1], ![0] ]`,
`2 β₁ ∑ (D⁺ g)ᵀ A² (D⁺ g) = 0 < ∑ ‖(A⁺ D⁺ + A⁻ D⁻) g‖²`. -/
theorem boundedness_erratum_counterexample :
    let g : Fin 2 → Fin 1 → ℝ := ![ ![1], ![0] ]
    2 * betaN 1 * ∑ i : Fin 2, diffPlus 1 g i ⬝ᵥ ((fluxMatrix 1 ^ 2) *ᵥ diffPlus 1 g i) <
      ∑ i : Fin 2, advecOpAdj 1 1 g i ⬝ᵥ advecOpAdj 1 1 g i := by
  intro g
  have hrhs : ∑ i : Fin 2, diffPlus 1 g i ⬝ᵥ ((fluxMatrix 1 ^ 2) *ᵥ diffPlus 1 g i) = 0 := by
    simp [fluxMatrix_one_eq_zero]
  rw [hrhs, mul_zero]
  have hpos_eq : fluxMatrixPos 1 = (1 / 2 : ℝ) • absFluxMatrix 1 := by
    have h1 := fluxMatrix_eq_pos_add_neg 1
    have h2 := absFluxMatrix_eq_pos_sub_neg 1
    rw [fluxMatrix_one_eq_zero] at h1
    have hneg : fluxMatrixNeg 1 = -fluxMatrixPos 1 := eq_neg_of_add_eq_zero_right h1.symm
    rw [hneg, sub_neg_eq_add, ← two_smul ℝ] at h2
    rw [h2, smul_smul]; norm_num
  have hneg_eq : fluxMatrixNeg 1 = -(1 / 2 : ℝ) • absFluxMatrix 1 := by
    have h1 := fluxMatrix_eq_pos_add_neg 1
    rw [fluxMatrix_one_eq_zero, hpos_eq] at h1
    have := eq_neg_of_add_eq_zero_right h1.symm
    simpa [neg_smul] using this
  have hdp0 : diffPlus (1 : ℝ) g 0 = -(![1] : Fin 1 → ℝ) := by
    ext j; fin_cases j; simp [g, diffPlus_apply]
  have hdm0 : diffMinus (1 : ℝ) g 0 = (![1] : Fin 1 → ℝ) := by
    ext j; fin_cases j; simp [g, diffMinus_apply]
  have hadv0 : advecOpAdj 1 1 g 0 = -(absFluxMatrix 1 *ᵥ ![1]) := by
    rw [advecOpAdj_apply, hdp0, hdm0, hpos_eq, hneg_eq, Matrix.mulVec_neg, Matrix.smul_mulVec,
      Matrix.smul_mulVec]
    ext j
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hdot0 : 0 < advecOpAdj 1 1 g 0 ⬝ᵥ advecOpAdj 1 1 g 0 := by
    have hval : (1 / 3 : ℝ) ≤ (absFluxMatrix 1 *ᵥ ![1]) 0 := by
      simpa [dotProduct] using one_third_le_absFluxMatrix_one
    rw [hadv0, neg_dotProduct, dotProduct_neg, neg_neg, dotProduct, Fin.sum_univ_one]
    have hpos : (0 : ℝ) < (absFluxMatrix 1 *ᵥ ![1]) 0 := by linarith
    exact mul_pos hpos hpos
  have hdot1 : 0 ≤ advecOpAdj 1 1 g 1 ⬝ᵥ advecOpAdj 1 1 g 1 :=
    Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
  rw [Fin.sum_univ_two]
  linarith

/-- **Counterexample to the `+` sign typo in `lemma:Positivity` (`main.tex:1137`)**:
for `N = 1`, `Nx = 2`, `dx = 1`, `g₀ = 0`, and `g₁ = ![ ![1], ![0] ]`,
`∑ g₁ ⬝ᵥ L g₀ = 0 < (dx / 2) ∑ (D⁺ g₁)ᵀ |A| (D⁺ g₁) + ∑ (g₀ - g₁) ⬝ᵥ (A⁺ D⁺ + A⁻ D⁻) g₁`. -/
theorem positivity_erratum_counterexample :
    let g₀ : Fin 2 → Fin 1 → ℝ := 0
    let g₁ : Fin 2 → Fin 1 → ℝ := ![ ![1], ![0] ]
    ∑ i : Fin 2, g₁ i ⬝ᵥ advecOp 1 1 g₀ i <
      (1 / 2 : ℝ) * ∑ i : Fin 2, diffPlus 1 g₁ i ⬝ᵥ (absFluxMatrix 1 *ᵥ diffPlus 1 g₁ i) +
        ∑ i : Fin 2, (g₀ i - g₁ i) ⬝ᵥ advecOpAdj 1 1 g₁ i := by
  intro g₀ g₁
  have hlhs : ∑ i : Fin 2, g₁ i ⬝ᵥ advecOp 1 1 g₀ i = 0 := by
    simp [g₀]
  have hstep := sum_advecOp_step 1 1 g₀ g₁
  rw [hlhs] at hstep
  have hdp1 : diffPlus (1 : ℝ) g₁ 1 = (![1] : Fin 1 → ℝ) := by
    ext j; fin_cases j; simp [g₁, diffPlus_apply]
  have hterm1 : (1 / 3 : ℝ) ≤ diffPlus 1 g₁ 1 ⬝ᵥ (absFluxMatrix 1 *ᵥ diffPlus 1 g₁ 1) := by
    rw [hdp1]; exact one_third_le_absFluxMatrix_one
  have hterm0 : 0 ≤ diffPlus 1 g₁ 0 ⬝ᵥ (absFluxMatrix 1 *ᵥ diffPlus 1 g₁ 0) :=
    dotProduct_absFluxMatrix_nonneg 1 (diffPlus 1 g₁ 0)
  have hP : 0 < (1 / 2 : ℝ) *
      ∑ i : Fin 2, diffPlus 1 g₁ i ⬝ᵥ (absFluxMatrix 1 *ᵥ diffPlus 1 g₁ i) := by
    rw [Fin.sum_univ_two]; linarith
  linarith

end Papers.arxiv_2402_16746
