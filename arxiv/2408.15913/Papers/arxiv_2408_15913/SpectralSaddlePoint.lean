module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondrej Maxian, Aleksandar Donev, "A
   simulation platform for slender, semiflexible, and inextensible fibers with Brownian
   hydrodynamics and steric repulsion", arXiv:2408.15913 (v2; initial submission v1),
   https://arxiv.org/abs/2408.15913v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Spectral Discretization, Constrained Saddle-Point Mobility, and Brownian Fluctuations

This module formalizes the spatial spectral collocation discretization, discrete $L^2$ inner-product
weights, discrete bending energy and force, discrete kinematic operator and constrained saddle-point
system, and single-resistance-solve Brownian fluctuation formulation under standard Lean axioms.

## Main declarations

- **Chebyshev grids and polynomial upsampling**: `NodeIdx`, `KinematicIdx`, `chebyshevType1Node`,
  `chebyshevType1Node_mem_Ioo`, `strictMono_chebyshevType1Node`, `injective_chebyshevType1Node`,
  `upsampleMatrix1D`, `upsampleMatrix3D`, `upsampleMatrix1D_mulVec_eval`,
  `sum_upsampleMatrix1D_row`, `upsampleMatrix1D_mulVec_injective`,
  `upsampleMatrix3D_mulVec_injective`.
- **Discrete $L^2$ weights, anti-aliasing grid independence, and force mobility**:
  `l2Weights1D`, `l2Weights3D`, `isSymm_l2Weights1D`, `posDef_l2Weights1D`, `isSymm_l2Weights3D`,
  `posDef_l2Weights3D`, `l2Weights1D_dotProduct_eval_eq_integral`,
  `l2Weights1D_apply_eq_integral_basis`, `l2Weights1D_eq_of_quadrature_exact`,
  `l2Weights3D_eq_of_quadrature_exact`, `forceFromDensity`, `forceMobility`,
  `dotProduct_l2_mobility_eq_forceMobility`, `posDef_forceMobility_iff`.
- **Discrete bending energy and bending force**: `bendingStiffnessMatrix`, `discreteBendingEnergy`,
  `discreteBendingForce`, `isSymm_bendingStiffnessMatrix`, `posSemidef_bendingStiffnessMatrix`,
  `bendingStiffnessMatrix_mulVec_eq_zero_iff`, `hasFDerivAt_discreteBendingEnergy`,
  `hasGradientAt_discreteBendingEnergy`, `neg_gradient_discreteBendingEnergy`.
- **Kinematic matrix, dimension-$N$ nullspace, and constrained saddle-point mobility**:
  `crossBlockMatrix`, `kinematicMatrix`, `kinematicMatrix_mulVec_eq_zero_iff`,
  `finrank_ker_kinematicMatrix`, `projectedMobility`, `isSymm_projectedMobility`,
  `posSemidef_projectedMobility`, `projectedMobility_mulVec_eq_zero_iff`,
  `IsSaddlePointSolution`, `exists_isSaddlePointSolution_mulVec`,
  `IsSaddlePointSolution.velocity_eq_projectedMobility`,
  `IsSaddlePointSolution.constraintForce_eq`.
- **Overdamped Langevin drift, Gibbs--Boltzmann factor, and Brownian saddle-point solve**:
  `matrixDivergence`, `langevinItoDrift`, `gibbsBoltzmannFactor`, `brownianProjectedFactor`,
  `exists_isSaddlePointSolution_brownian`, `IsSaddlePointSolution.velocity_eq_brownian`,
  `projectedMobility_mul_inv_mul_noise_transpose`, `brownianProjectedFactor_cfcSqrt_eq_mul_invSqrt`,
  `projectedMobility_mul_invSqrt_mul_transpose`.

## Source correspondence

Corresponds to `NonLocalHydroTemporal.tex` (`arXiv:2408.15913v2`):
- Section 2.2 (`\label{sec:SpatDisc}`, lines 288--359) and Section 3.2 (line 451):
  `chebyshevType1Node`, `upsampleMatrix1D`, `upsampleMatrix3D`, `l2Weights1D`, `l2Weights3D`,
  `l2Weights1D_dotProduct_eval_eq_integral`, `l2Weights1D_eq_of_quadrature_exact`,
  `forceFromDensity`, `forceMobility`, `bendingStiffnessMatrix`, `discreteBendingEnergy`,
  `discreteBendingForce`, `crossBlockMatrix`, `kinematicMatrix`, `finrank_ker_kinematicMatrix`,
  `projectedMobility`, `IsSaddlePointSolution`.
- Section 2.3 (`\label{sec:BM}`, lines 360--408):
  `matrixDivergence`, `langevinItoDrift`, `gibbsBoltzmannFactor`, `brownianProjectedFactor`,
  `exists_isSaddlePointSolution_brownian`, `IsSaddlePointSolution.velocity_eq_brownian`,
  `projectedMobility_mul_inv_mul_noise_transpose`, `projectedMobility_mul_invSqrt_mul_transpose`.

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix Polynomial
open scoped Kronecker InnerProductSpace Gradient MatrixOrder Finset

namespace Papers.arxiv_2408_15913

/-! ### 1. Chebyshev Collocation Grids and Polynomial Upsampling Matrices -/

/-- Three-dimensional collocation node index type `Fin Nx × Fin 3` for a grid of `Nx` nodes. -/
abbrev NodeIdx (Nx : ℕ) : Type := Fin Nx × Fin 3

/-- Discrete kinematic degree-of-freedom index type `(Fin N × Fin 3) ⊕ Fin 3` for $N$ tangent
rotation rates $\boldsymbol{\Omega}$ and midpoint velocity $\mathbf{U}_{\mathrm{MP}}$. -/
abbrev KinematicIdx (N : ℕ) : Type := (Fin N × Fin 3) ⊕ Fin 3

/-- Type-1 interior Chebyshev collocation node on $[0, L]$ of grid size $N$:
$s_k = \frac{L}{2}\bigl(1 - \cos\frac{(2k + 1)\pi}{2N}\bigr)$. -/
def chebyshevType1Node (L : ℝ) (N : ℕ) (k : Fin N) : ℝ :=
  (L / 2) * (1 - Real.cos (((2 * (k : ℝ) + 1) * Real.pi) / (2 * (N : ℝ))))
/-- Definitional unfolding of `chebyshevType1Node`. -/
theorem chebyshevType1Node_def (L : ℝ) (N : ℕ) (k : Fin N) :
    chebyshevType1Node L N k =
      (L / 2) * (1 - Real.cos (((2 * (k : ℝ) + 1) * Real.pi) / (2 * (N : ℝ)))) := by rfl

private lemma chebyshevAngle_mem_Ioo {N : ℕ} (k : Fin N) :
    (((2 * (k : ℝ) + 1) * Real.pi) / (2 * (N : ℝ))) ∈ Set.Ioo 0 Real.pi := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt k.isLt)
  have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk1 : (k : ℝ) + 1 ≤ N := by exact_mod_cast k.isLt
  have hden : (0 : ℝ) < 2 * (N : ℝ) := by linarith
  exact ⟨div_pos (mul_pos (by linarith) Real.pi_pos) hden,
    (div_lt_iff₀ hden).mpr (by nlinarith [Real.pi_pos])⟩

/-- Every Type-1 Chebyshev node on $[0, L]$ (for $0 < L$) lies strictly in $(0, L)$. -/
theorem chebyshevType1Node_mem_Ioo {L : ℝ} {N : ℕ} (hL : 0 < L) (k : Fin N) :
    chebyshevType1Node L N k ∈ Set.Ioo 0 L := by
  obtain ⟨hθ0, hθpi⟩ := chebyshevAngle_mem_Ioo k
  have hcos_lt : Real.cos (((2 * (k : ℝ) + 1) * Real.pi) / (2 * (N : ℝ))) < 1 :=
    (Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hθ0.le, hθpi.le⟩ hθ0).trans_eq
      Real.cos_zero
  have hcos_gt : -1 < Real.cos (((2 * (k : ℝ) + 1) * Real.pi) / (2 * (N : ℝ))) :=
    Real.cos_pi.symm.trans_lt
      (Real.strictAntiOn_cos ⟨hθ0.le, hθpi.le⟩ (Set.right_mem_Icc.mpr Real.pi_pos.le) hθpi)
  rw [chebyshevType1Node_def, Set.mem_Ioo]
  constructor <;> nlinarith

/-- The Type-1 Chebyshev nodes on $[0, L]$ are strictly increasing for $0 < L$. -/
theorem strictMono_chebyshevType1Node {L : ℝ} {N : ℕ} (hL : 0 < L) :
    StrictMono (chebyshevType1Node L N) := by
  intro k₁ k₂ hk
  obtain ⟨h10, h1pi⟩ := chebyshevAngle_mem_Ioo k₁
  obtain ⟨h20, h2pi⟩ := chebyshevAngle_mem_Ioo k₂
  have hN : (0 : ℝ) < 2 * (N : ℝ) := by
    have : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt k₁.isLt); linarith
  have hk_real : (k₁ : ℝ) < (k₂ : ℝ) := Nat.cast_lt.mpr hk
  have hang : (((2 * (k₁ : ℝ) + 1) * Real.pi) / (2 * (N : ℝ))) <
      (((2 * (k₂ : ℝ) + 1) * Real.pi) / (2 * (N : ℝ))) :=
    div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) hN
  have hcos := Real.strictAntiOn_cos ⟨h10.le, h1pi.le⟩ ⟨h20.le, h2pi.le⟩ hang
  rw [chebyshevType1Node_def, chebyshevType1Node_def]
  nlinarith

/-- The Type-1 Chebyshev nodes on $[0, L]$ are pairwise distinct (`Function.Injective`) for
$0 < L$. -/
theorem injective_chebyshevType1Node {L : ℝ} {N : ℕ} (hL : 0 < L) :
    Function.Injective (chebyshevType1Node L N) :=
  (strictMono_chebyshevType1Node hL).injective

/-- One-dimensional polynomial resampling (upsampling) matrix evaluating the Lagrange basis of
`nodesIn` at `nodesOut`. -/
def upsampleMatrix1D {Nx Nu : ℕ} (nodesIn : Fin Nx → ℝ) (nodesOut : Fin Nu → ℝ) :
    Matrix (Fin Nu) (Fin Nx) ℝ :=
  Matrix.of fun j i ↦ (Lagrange.basis Finset.univ nodesIn i).eval (nodesOut j)
/-- Definitional unfolding of `upsampleMatrix1D`. -/
theorem upsampleMatrix1D_def {Nx Nu : ℕ} (nodesIn : Fin Nx → ℝ) (nodesOut : Fin Nu → ℝ) :
    upsampleMatrix1D nodesIn nodesOut =
      Matrix.of fun j i ↦ (Lagrange.basis Finset.univ nodesIn i).eval (nodesOut j) := by rfl
/-- Entry `(j, i)` of `upsampleMatrix1D` evaluates the `i`-th Lagrange basis polynomial at
`nodesOut j`. -/
@[simp, grind =] theorem upsampleMatrix1D_apply {Nx Nu : ℕ} (nodesIn : Fin Nx → ℝ)
    (nodesOut : Fin Nu → ℝ) (j : Fin Nu) (i : Fin Nx) :
    upsampleMatrix1D nodesIn nodesOut j i =
      (Lagrange.basis Finset.univ nodesIn i).eval (nodesOut j) := by rfl

/-- Applying `upsampleMatrix1D` to nodal values `v` evaluates the Lagrange interpolant of `v` at
each output node. -/
theorem upsampleMatrix1D_mulVec_eq_eval_interpolate {Nx Nu : ℕ} (nodesIn : Fin Nx → ℝ)
    (nodesOut : Fin Nu → ℝ) (v : Fin Nx → ℝ) :
    upsampleMatrix1D nodesIn nodesOut *ᵥ v =
      fun j ↦ (Lagrange.interpolate Finset.univ nodesIn v).eval (nodesOut j) := by
  ext j
  simp only [mulVec, dotProduct, upsampleMatrix1D_apply, Lagrange.interpolate_apply,
    eval_finsetSum, eval_mul, eval_C, mul_comm]

/-- Resampling a grid onto itself produces the identity matrix whenever the nodes are distinct. -/
theorem upsampleMatrix1D_self {Nx : ℕ} {nodes : Fin Nx → ℝ} (hinj : Function.Injective nodes) :
    upsampleMatrix1D nodes nodes = 1 := by
  ext j i; rw [upsampleMatrix1D_apply, Matrix.one_apply]
  by_cases hji : j = i
  · subst hji; simp [Lagrange.eval_basis_self hinj.injOn (Finset.mem_univ j)]
  · simp [hji, Lagrange.eval_basis_of_ne (Ne.symm hji) (Finset.mem_univ j)]

/-- Exactness of `upsampleMatrix1D` on any polynomial `P` with `P.degree < Nx`. -/
theorem upsampleMatrix1D_mulVec_eval_of_degree_lt {Nx Nu : ℕ} {nodesIn : Fin Nx → ℝ}
    (hinj : Function.Injective nodesIn) (nodesOut : Fin Nu → ℝ) {P : Polynomial ℝ}
    (hP : P.degree < Nx) :
    upsampleMatrix1D nodesIn nodesOut *ᵥ (fun i ↦ P.eval (nodesIn i)) =
      fun j ↦ P.eval (nodesOut j) := by
  rw [upsampleMatrix1D_mulVec_eq_eval_interpolate]
  have hcard : (#(Finset.univ : Finset (Fin Nx)) : WithBot ℕ) = Nx := by simp
  have hinterp : P = Lagrange.interpolate Finset.univ nodesIn (fun i ↦ P.eval (nodesIn i)) :=
    Lagrange.eq_interpolate hinj.injOn (hcard.symm ▸ hP)
  ext j; rw [← hinterp]

/-- Exactness of `upsampleMatrix1D` on any polynomial `P` with `P.natDegree < Nx`. -/
theorem upsampleMatrix1D_mulVec_eval {Nx Nu : ℕ} {nodesIn : Fin Nx → ℝ}
    (hinj : Function.Injective nodesIn) (nodesOut : Fin Nu → ℝ) {P : Polynomial ℝ}
    (hP : P.natDegree < Nx) :
    upsampleMatrix1D nodesIn nodesOut *ᵥ (fun i ↦ P.eval (nodesIn i)) =
      fun j ↦ P.eval (nodesOut j) :=
  upsampleMatrix1D_mulVec_eval_of_degree_lt hinj nodesOut
    (lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr hP))

/-- Each row of `upsampleMatrix1D` sums to `1` when `0 < Nx` and `nodesIn` is injective. -/
theorem sum_upsampleMatrix1D_row {Nx Nu : ℕ} (hNx : 0 < Nx) {nodesIn : Fin Nx → ℝ}
    (hinj : Function.Injective nodesIn) (nodesOut : Fin Nu → ℝ) (j : Fin Nu) :
    ∑ i : Fin Nx, upsampleMatrix1D nodesIn nodesOut j i = 1 := by
  have : Nonempty (Fin Nx) := Fin.pos_iff_nonempty.mp hNx
  simp only [upsampleMatrix1D_apply, ← eval_finsetSum,
    Lagrange.sum_basis hinj.injOn Finset.univ_nonempty, eval_one]

/-- Constant-function preservation under `upsampleMatrix1D` when `0 < Nx` and `nodesIn` is
injective. -/
theorem upsampleMatrix1D_mulVec_const {Nx Nu : ℕ} (hNx : 0 < Nx) {nodesIn : Fin Nx → ℝ}
    (hinj : Function.Injective nodesIn) (nodesOut : Fin Nu → ℝ) (c : ℝ) :
    upsampleMatrix1D nodesIn nodesOut *ᵥ Function.const (Fin Nx) c =
      Function.const (Fin Nu) c := by
  change upsampleMatrix1D nodesIn nodesOut *ᵥ (fun _ ↦ c) = fun _ ↦ c
  simpa only [eval_C] using
    upsampleMatrix1D_mulVec_eval hinj nodesOut (P := Polynomial.C c) (by simpa using hNx)

/-- Injectivity of `upsampleMatrix1D.mulVec` whenever `Nx ≤ Nu` and both grids have distinct
nodes. -/
theorem upsampleMatrix1D_mulVec_injective {Nx Nu : ℕ} (hN : Nx ≤ Nu) {nodesIn : Fin Nx → ℝ}
    {nodesOut : Fin Nu → ℝ} (hinjIn : Function.Injective nodesIn)
    (hinjOut : Function.Injective nodesOut) :
    Function.Injective (upsampleMatrix1D nodesIn nodesOut).mulVec := by
  intro v₁ v₂ hv
  have hsub : upsampleMatrix1D nodesIn nodesOut *ᵥ (v₁ - v₂) = 0 := by rw [mulVec_sub, hv, sub_self]
  let P := Lagrange.interpolate Finset.univ nodesIn (v₁ - v₂)
  have heval_out : ∀ j ∈ (Finset.univ : Finset (Fin Nu)), P.eval (nodesOut j) = 0 := fun j _ ↦ by
    have hj := congrFun (upsampleMatrix1D_mulVec_eq_eval_interpolate nodesIn nodesOut (v₁ - v₂)) j
    rw [hsub, Pi.zero_apply] at hj; exact hj.symm
  have hdeg : P.degree < #(Finset.univ : Finset (Fin Nu)) :=
    lt_of_lt_of_le (Lagrange.degree_interpolate_lt (v₁ - v₂) hinjIn.injOn) (by simp [hN])
  have hP0 : P = 0 :=
    Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hinjOut.injOn hdeg heval_out
  ext i
  have hi := Lagrange.eval_interpolate_at_node (v₁ - v₂) hinjIn.injOn (Finset.mem_univ i)
  change P.eval (nodesIn i) = (v₁ - v₂) i at hi
  rw [hP0, eval_zero, Pi.sub_apply, eq_comm, sub_eq_zero] at hi; exact hi

private lemma kronecker_one_mulVec {m n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (v : n × k → ℝ) (j : m) (a : k) :
    ((A ⊗ₖ (1 : Matrix k k ℝ)) *ᵥ v) (j, a) = (A *ᵥ fun i ↦ v (i, a)) j := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Three-dimensional polynomial upsampling matrix
$\mathbf{E}_{3D} = \mathbf{E}_{1D} \otimes \mathbf{I}_3$ on `(Fin Nu × Fin 3) × (Fin Nx × Fin 3)`.
-/
def upsampleMatrix3D {Nx Nu : ℕ} (nodesIn : Fin Nx → ℝ) (nodesOut : Fin Nu → ℝ) :
    Matrix (Fin Nu × Fin 3) (Fin Nx × Fin 3) ℝ :=
  upsampleMatrix1D nodesIn nodesOut ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ)
/-- Definitional unfolding of `upsampleMatrix3D`. -/
theorem upsampleMatrix3D_def {Nx Nu : ℕ} (nodesIn : Fin Nx → ℝ) (nodesOut : Fin Nu → ℝ) :
    upsampleMatrix3D nodesIn nodesOut =
      upsampleMatrix1D nodesIn nodesOut ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl
/-- Entrywise formula for `upsampleMatrix3D`. -/
@[simp, grind =] theorem upsampleMatrix3D_apply {Nx Nu : ℕ} (nodesIn : Fin Nx → ℝ)
    (nodesOut : Fin Nu → ℝ) (j : Fin Nu) (a : Fin 3) (i : Fin Nx) (b : Fin 3) :
    upsampleMatrix3D nodesIn nodesOut (j, a) (i, b) =
      if a = b then upsampleMatrix1D nodesIn nodesOut j i else 0 := by
  simp only [upsampleMatrix3D_def, kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
/-- Componentwise action of `upsampleMatrix3D` on each Cartesian coordinate. -/
@[simp, grind =] theorem upsampleMatrix3D_mulVec {Nx Nu : ℕ} (nodesIn : Fin Nx → ℝ)
    (nodesOut : Fin Nu → ℝ) (v : Fin Nx × Fin 3 → ℝ) (j : Fin Nu) (a : Fin 3) :
    (upsampleMatrix3D nodesIn nodesOut *ᵥ v) (j, a) =
      (upsampleMatrix1D nodesIn nodesOut *ᵥ fun i ↦ v (i, a)) j :=
  kronecker_one_mulVec (upsampleMatrix1D nodesIn nodesOut) v j a

/-- Resampling a 3D fiber grid onto itself produces the identity matrix when `nodes` is
injective. -/
theorem upsampleMatrix3D_self {Nx : ℕ} {nodes : Fin Nx → ℝ} (hinj : Function.Injective nodes) :
    upsampleMatrix3D nodes nodes = 1 := by
  rw [upsampleMatrix3D_def, upsampleMatrix1D_self hinj, one_kronecker_one]

/-- Exactness of `upsampleMatrix3D` on 3D vector-valued polynomials of componentwise degree
`< Nx`. -/
theorem upsampleMatrix3D_mulVec_eval {Nx Nu : ℕ} {nodesIn : Fin Nx → ℝ}
    (hinj : Function.Injective nodesIn) (nodesOut : Fin Nu → ℝ) (P : Fin 3 → Polynomial ℝ)
    (hP : ∀ a : Fin 3, (P a).natDegree < Nx) :
    upsampleMatrix3D nodesIn nodesOut *ᵥ (fun p ↦ (P p.2).eval (nodesIn p.1)) =
      fun q ↦ (P q.2).eval (nodesOut q.1) := by
  ext ⟨j, a⟩; rw [upsampleMatrix3D_mulVec]
  exact congrFun (upsampleMatrix1D_mulVec_eval hinj nodesOut (hP a)) j

/-- Injectivity of `upsampleMatrix3D.mulVec` whenever `Nx ≤ Nu` and both grids have distinct
nodes. -/
theorem upsampleMatrix3D_mulVec_injective {Nx Nu : ℕ} (hN : Nx ≤ Nu) {nodesIn : Fin Nx → ℝ}
    {nodesOut : Fin Nu → ℝ} (hinjIn : Function.Injective nodesIn)
    (hinjOut : Function.Injective nodesOut) :
    Function.Injective (upsampleMatrix3D nodesIn nodesOut).mulVec := by
  intro v₁ v₂ hv
  have hinj1 := upsampleMatrix1D_mulVec_injective hN hinjIn hinjOut
  ext ⟨i, a⟩
  have ha : upsampleMatrix1D nodesIn nodesOut *ᵥ (fun m ↦ v₁ (m, a)) =
      upsampleMatrix1D nodesIn nodesOut *ᵥ (fun m ↦ v₂ (m, a)) := by
    ext j; simpa only [upsampleMatrix3D_mulVec] using congrFun hv (j, a)
  exact congrFun (hinj1 ha) i

/-! ### 2. Discrete $L^2$ Weights, Anti-Aliasing Grid Independence, and Force Mobility -/

/-- One-dimensional discrete $L^2$ inner-product weights matrix
$\widetilde{\mathbf{W}}_{1D} = \mathbf{E}^T \mathrm{diag}(\mathbf{w}) \mathbf{E}$. -/
def l2Weights1D {Nx Nu : ℕ} (nodesIn : Fin Nx → ℝ) (nodesOut : Fin Nu → ℝ) (w : Fin Nu → ℝ) :
    Matrix (Fin Nx) (Fin Nx) ℝ :=
  (upsampleMatrix1D nodesIn nodesOut)ᵀ * Matrix.diagonal w * upsampleMatrix1D nodesIn nodesOut
/-- Definitional unfolding of `l2Weights1D`. -/
theorem l2Weights1D_def {Nx Nu : ℕ} (nodesIn : Fin Nx → ℝ) (nodesOut : Fin Nu → ℝ)
    (w : Fin Nu → ℝ) :
    l2Weights1D nodesIn nodesOut w =
      (upsampleMatrix1D nodesIn nodesOut)ᵀ * Matrix.diagonal w *
        upsampleMatrix1D nodesIn nodesOut := by rfl

/-- Bilinear form identity for `l2Weights1D` as a weighted quadrature sum of resampled values. -/
theorem dotProduct_l2Weights1D_mulVec {Nx Nu : ℕ} (nodesIn : Fin Nx → ℝ) (nodesOut : Fin Nu → ℝ)
    (w : Fin Nu → ℝ) (x y : Fin Nx → ℝ) :
    x ⬝ᵥ (l2Weights1D nodesIn nodesOut w *ᵥ y) =
      ∑ j : Fin Nu,
        w j * ((upsampleMatrix1D nodesIn nodesOut *ᵥ x) j *
          (upsampleMatrix1D nodesIn nodesOut *ᵥ y) j) := by
  have h1 : l2Weights1D nodesIn nodesOut w *ᵥ y =
      (upsampleMatrix1D nodesIn nodesOut)ᵀ *ᵥ
        (Matrix.diagonal w *ᵥ (upsampleMatrix1D nodesIn nodesOut *ᵥ y)) := by
    rw [l2Weights1D_def, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
  rw [h1, dotProduct_mulVec, vecMul_transpose]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- `l2Weights1D` is unconditionally symmetric. -/
theorem isSymm_l2Weights1D {Nx Nu : ℕ} (nodesIn : Fin Nx → ℝ) (nodesOut : Fin Nu → ℝ)
    (w : Fin Nu → ℝ) : (l2Weights1D nodesIn nodesOut w).IsSymm := by
  rw [Matrix.IsSymm, l2Weights1D_def, transpose_mul, transpose_mul, transpose_transpose,
    diagonal_transpose, Matrix.mul_assoc]

/-- `l2Weights1D` is positive semidefinite whenever the quadrature weights `w` are nonnegative. -/
theorem posSemidef_l2Weights1D {Nx Nu : ℕ} (nodesIn : Fin Nx → ℝ) (nodesOut : Fin Nu → ℝ)
    {w : Fin Nu → ℝ} (hw : ∀ j, 0 ≤ w j) : (l2Weights1D nodesIn nodesOut w).PosSemidef := by
  rw [l2Weights1D_def, ← conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.PosSemidef.diagonal hw).conjTranspose_mul_mul_same
    (upsampleMatrix1D nodesIn nodesOut)

/-- `l2Weights1D` is symmetric positive definite whenever `Nx ≤ Nu`, both node sets are distinct,
and all quadrature weights `w` are strictly positive. -/
theorem posDef_l2Weights1D {Nx Nu : ℕ} (hN : Nx ≤ Nu) {nodesIn : Fin Nx → ℝ}
    {nodesOut : Fin Nu → ℝ} (hinjIn : Function.Injective nodesIn)
    (hinjOut : Function.Injective nodesOut) {w : Fin Nu → ℝ} (hw : ∀ j, 0 < w j) :
    (l2Weights1D nodesIn nodesOut w).PosDef := by
  rw [l2Weights1D_def, ← conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.PosDef.diagonal hw).conjTranspose_mul_mul_same
    (upsampleMatrix1D_mulVec_injective hN hinjIn hinjOut)

/-- Three-dimensional discrete $L^2$ inner-product weights matrix
$\widetilde{\mathbf{W}} = \widetilde{\mathbf{W}}_{1D} \otimes \mathbf{I}_3$. -/
def l2Weights3D {Nx Nu : ℕ} (nodesIn : Fin Nx → ℝ) (nodesOut : Fin Nu → ℝ) (w : Fin Nu → ℝ) :
    Matrix (Fin Nx × Fin 3) (Fin Nx × Fin 3) ℝ :=
  l2Weights1D nodesIn nodesOut w ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ)
/-- Definitional unfolding of `l2Weights3D`. -/
theorem l2Weights3D_def {Nx Nu : ℕ} (nodesIn : Fin Nx → ℝ) (nodesOut : Fin Nu → ℝ)
    (w : Fin Nu → ℝ) :
    l2Weights3D nodesIn nodesOut w =
      l2Weights1D nodesIn nodesOut w ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl
/-- Entrywise formula for `l2Weights3D`. -/
@[simp, grind =] theorem l2Weights3D_apply {Nx Nu : ℕ} (nodesIn : Fin Nx → ℝ)
    (nodesOut : Fin Nu → ℝ) (w : Fin Nu → ℝ) (i₁ : Fin Nx) (a : Fin 3) (i₂ : Fin Nx) (b : Fin 3) :
    l2Weights3D nodesIn nodesOut w (i₁, a) (i₂, b) =
      if a = b then l2Weights1D nodesIn nodesOut w i₁ i₂ else 0 := by
  simp only [l2Weights3D_def, kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
/-- Componentwise action of `l2Weights3D` on each spatial coordinate. -/
@[simp, grind =] theorem l2Weights3D_mulVec {Nx Nu : ℕ} (nodesIn : Fin Nx → ℝ)
    (nodesOut : Fin Nu → ℝ) (w : Fin Nu → ℝ) (v : Fin Nx × Fin 3 → ℝ) (i : Fin Nx) (a : Fin 3) :
    (l2Weights3D nodesIn nodesOut w *ᵥ v) (i, a) =
      (l2Weights1D nodesIn nodesOut w *ᵥ fun j ↦ v (j, a)) i :=
  kronecker_one_mulVec (l2Weights1D nodesIn nodesOut w) v i a

/-- Representation of `l2Weights3D` via `upsampleMatrix3D`:
$\widetilde{\mathbf{W}} = \mathbf{E}_{3D}^T \mathbf{W}_{3D} \mathbf{E}_{3D}$. -/
theorem l2Weights3D_eq_transpose_mul_diagonal_mul {Nx Nu : ℕ} (nodesIn : Fin Nx → ℝ)
    (nodesOut : Fin Nu → ℝ) (w : Fin Nu → ℝ) :
    l2Weights3D nodesIn nodesOut w =
      (upsampleMatrix3D nodesIn nodesOut)ᵀ *
        Matrix.diagonal (fun p : Fin Nu × Fin 3 ↦ w p.1) *
        upsampleMatrix3D nodesIn nodesOut := by
  have hdiag : Matrix.diagonal (fun p : Fin Nu × Fin 3 ↦ w p.1) =
      Matrix.diagonal w ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [← diagonal_one, diagonal_kronecker_diagonal]; ext ⟨j, a⟩ ⟨k, b⟩; simp [Matrix.diagonal]
  have htr : (upsampleMatrix3D nodesIn nodesOut)ᵀ =
      (upsampleMatrix1D nodesIn nodesOut)ᵀ ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [upsampleMatrix3D_def, ← conjTranspose_eq_transpose_of_trivial, conjTranspose_kronecker,
      conjTranspose_one, conjTranspose_eq_transpose_of_trivial]
  rw [htr, hdiag, upsampleMatrix3D_def, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.mul_one, ← l2Weights1D_def, ← l2Weights3D_def]

/-- Kronecker inverse formula for `l2Weights3D`. -/
theorem l2Weights3D_inv {Nx Nu : ℕ} (nodesIn : Fin Nx → ℝ) (nodesOut : Fin Nu → ℝ)
    (w : Fin Nu → ℝ) :
    (l2Weights3D nodesIn nodesOut w)⁻¹ =
      (l2Weights1D nodesIn nodesOut w)⁻¹ ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [l2Weights3D_def]
  let A := l2Weights1D nodesIn nodesOut w
  change (A ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ = A⁻¹ ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ)
  by_cases hA : IsUnit A.det
  · apply Matrix.inv_eq_left_inv
    rw [← mul_kronecker_mul, Matrix.nonsing_inv_mul A hA, Matrix.mul_one, one_kronecker_one]
  · have hA3 : ¬ IsUnit (A ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ)).det := by
      rw [det_kronecker, det_one, one_pow, mul_one, Fintype.card_fin, isUnit_iff_ne_zero]
      rw [isUnit_iff_ne_zero, not_not] at hA
      rw [hA, zero_pow (by decide)]; exact not_not.mpr rfl
    rw [nonsing_inv_apply_not_isUnit _ hA3, nonsing_inv_apply_not_isUnit _ hA, zero_kronecker]

/-- `l2Weights3D` is unconditionally symmetric. -/
theorem isSymm_l2Weights3D {Nx Nu : ℕ} (nodesIn : Fin Nx → ℝ) (nodesOut : Fin Nu → ℝ)
    (w : Fin Nu → ℝ) : (l2Weights3D nodesIn nodesOut w).IsSymm := by
  rw [l2Weights3D_eq_transpose_mul_diagonal_mul, Matrix.IsSymm, transpose_mul, transpose_mul,
    transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

/-- `l2Weights3D` is positive semidefinite whenever the quadrature weights `w` are nonnegative. -/
theorem posSemidef_l2Weights3D {Nx Nu : ℕ} (nodesIn : Fin Nx → ℝ) (nodesOut : Fin Nu → ℝ)
    {w : Fin Nu → ℝ} (hw : ∀ j, 0 ≤ w j) : (l2Weights3D nodesIn nodesOut w).PosSemidef := by
  rw [l2Weights3D_eq_transpose_mul_diagonal_mul, ← conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.PosSemidef.diagonal fun p : Fin Nu × Fin 3 ↦ hw p.1).conjTranspose_mul_mul_same
    (upsampleMatrix3D nodesIn nodesOut)

/-- `l2Weights3D` is symmetric positive definite whenever `Nx ≤ Nu`, both node sets are distinct,
and all quadrature weights `w` are strictly positive. -/
theorem posDef_l2Weights3D {Nx Nu : ℕ} (hN : Nx ≤ Nu) {nodesIn : Fin Nx → ℝ}
    {nodesOut : Fin Nu → ℝ} (hinjIn : Function.Injective nodesIn)
    (hinjOut : Function.Injective nodesOut) {w : Fin Nu → ℝ} (hw : ∀ j, 0 < w j) :
    (l2Weights3D nodesIn nodesOut w).PosDef := by
  rw [l2Weights3D_eq_transpose_mul_diagonal_mul, ← conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.PosDef.diagonal fun p : Fin Nu × Fin 3 ↦ hw p.1).conjTranspose_mul_mul_same
    (upsampleMatrix3D_mulVec_injective hN hinjIn hinjOut)

/-- **Exactness of the discrete $L^2$ inner product on polynomials of degree `< Nx`.**
If `(nodesOut, w)` integrates all polynomials `Q` with `Q.natDegree + 2 ≤ 2 * Nx` exactly on
`[0, L]`, then `l2Weights1D` computes the exact continuum $L^2([0, L])$ inner product of all
polynomials `P₁, P₂` of degree `< Nx`. -/
theorem l2Weights1D_dotProduct_eval_eq_integral {Nx Nu : ℕ} {L : ℝ} {nodesIn : Fin Nx → ℝ}
    (hinj : Function.Injective nodesIn) {nodesOut : Fin Nu → ℝ} {w : Fin Nu → ℝ}
    (hquad : ∀ Q : Polynomial ℝ, Q.natDegree + 2 ≤ 2 * Nx →
      ∑ j : Fin Nu, w j * Q.eval (nodesOut j) = ∫ s in (0 : ℝ)..L, Q.eval s)
    {P₁ P₂ : Polynomial ℝ} (hP₁ : P₁.natDegree < Nx) (hP₂ : P₂.natDegree < Nx) :
    (fun i ↦ P₁.eval (nodesIn i)) ⬝ᵥ
        (l2Weights1D nodesIn nodesOut w *ᵥ fun i ↦ P₂.eval (nodesIn i)) =
      ∫ s in (0 : ℝ)..L, P₁.eval s * P₂.eval s := by
  rw [dotProduct_l2Weights1D_mulVec, upsampleMatrix1D_mulVec_eval hinj nodesOut hP₁,
    upsampleMatrix1D_mulVec_eval hinj nodesOut hP₂]
  have hdeg : (P₁ * P₂).natDegree + 2 ≤ 2 * Nx := by
    have hmul := Polynomial.natDegree_mul_le (p := P₁) (q := P₂); omega
  simpa only [eval_mul] using hquad (P₁ * P₂) hdeg

/-- Under exactness on polynomials with `Q.natDegree + 2 ≤ 2 * Nx`, entry `(i₁, i₂)` of
`l2Weights1D` equals the continuum $L^2([0, L])$ Gram integral of the Lagrange basis on `nodesIn`.
-/
theorem l2Weights1D_apply_eq_integral_basis {Nx Nu : ℕ} {L : ℝ} {nodesIn : Fin Nx → ℝ}
    (hinj : Function.Injective nodesIn) {nodesOut : Fin Nu → ℝ} {w : Fin Nu → ℝ}
    (hquad : ∀ Q : Polynomial ℝ, Q.natDegree + 2 ≤ 2 * Nx →
      ∑ j : Fin Nu, w j * Q.eval (nodesOut j) = ∫ s in (0 : ℝ)..L, Q.eval s)
    (i₁ i₂ : Fin Nx) :
    l2Weights1D nodesIn nodesOut w i₁ i₂ =
      ∫ s in (0 : ℝ)..L,
        (Lagrange.basis Finset.univ nodesIn i₁).eval s *
          (Lagrange.basis Finset.univ nodesIn i₂).eval s := by
  have hNx : 0 < Nx := Nat.zero_lt_of_lt i₁.isLt
  have hdeg : ∀ i : Fin Nx, (Lagrange.basis Finset.univ nodesIn i).natDegree < Nx := fun i ↦ by
    rw [Lagrange.natDegree_basis hinj.injOn (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  have heval_single : ∀ i : Fin Nx,
      (fun m : Fin Nx ↦ (Lagrange.basis Finset.univ nodesIn i).eval (nodesIn m)) =
        Pi.single i 1 := fun i ↦ by
    ext m
    by_cases him : i = m
    · subst him
      rw [Pi.single_eq_same]
      exact Lagrange.eval_basis_self hinj.injOn (Finset.mem_univ i)
    · rw [Pi.single_eq_of_ne (Ne.symm him)]
      exact Lagrange.eval_basis_of_ne him (Finset.mem_univ m)
  have hdot := l2Weights1D_dotProduct_eval_eq_integral hinj hquad (hdeg i₁) (hdeg i₂)
  rwa [heval_single i₁, heval_single i₂, single_dotProduct, one_mul, mulVec_single_one] at hdot

/-- **Anti-aliasing grid-size independence of `l2Weights1D`.**
Any two quadrature rules `(nodesOut₁, w₁)` and `(nodesOut₂, w₂)` (such as a $2 N_x$-node rule and
any oversampled rule with $N_u \ge 2 N_x$) exact on polynomials with `Q.natDegree + 2 ≤ 2 * Nx`
yield the identical matrix `l2Weights1D`. -/
theorem l2Weights1D_eq_of_quadrature_exact {Nx Nu₁ Nu₂ : ℕ} {L : ℝ} {nodesIn : Fin Nx → ℝ}
    (hinj : Function.Injective nodesIn)
    {nodesOut₁ : Fin Nu₁ → ℝ} {w₁ : Fin Nu₁ → ℝ} {nodesOut₂ : Fin Nu₂ → ℝ} {w₂ : Fin Nu₂ → ℝ}
    (hquad₁ : ∀ Q : Polynomial ℝ, Q.natDegree + 2 ≤ 2 * Nx →
      ∑ j : Fin Nu₁, w₁ j * Q.eval (nodesOut₁ j) = ∫ s in (0 : ℝ)..L, Q.eval s)
    (hquad₂ : ∀ Q : Polynomial ℝ, Q.natDegree + 2 ≤ 2 * Nx →
      ∑ j : Fin Nu₂, w₂ j * Q.eval (nodesOut₂ j) = ∫ s in (0 : ℝ)..L, Q.eval s) :
    l2Weights1D nodesIn nodesOut₁ w₁ = l2Weights1D nodesIn nodesOut₂ w₂ := by
  ext i₁ i₂
  rw [l2Weights1D_apply_eq_integral_basis hinj hquad₁ i₁ i₂,
    l2Weights1D_apply_eq_integral_basis hinj hquad₂ i₁ i₂]

/-- **Anti-aliasing grid-size independence of `l2Weights3D`.**
Any two quadrature rules exact on polynomials with `Q.natDegree + 2 ≤ 2 * Nx` yield the identical
3D $L^2$ weights matrix `l2Weights3D`. -/
theorem l2Weights3D_eq_of_quadrature_exact {Nx Nu₁ Nu₂ : ℕ} {L : ℝ} {nodesIn : Fin Nx → ℝ}
    (hinj : Function.Injective nodesIn)
    {nodesOut₁ : Fin Nu₁ → ℝ} {w₁ : Fin Nu₁ → ℝ} {nodesOut₂ : Fin Nu₂ → ℝ} {w₂ : Fin Nu₂ → ℝ}
    (hquad₁ : ∀ Q : Polynomial ℝ, Q.natDegree + 2 ≤ 2 * Nx →
      ∑ j : Fin Nu₁, w₁ j * Q.eval (nodesOut₁ j) = ∫ s in (0 : ℝ)..L, Q.eval s)
    (hquad₂ : ∀ Q : Polynomial ℝ, Q.natDegree + 2 ≤ 2 * Nx →
      ∑ j : Fin Nu₂, w₂ j * Q.eval (nodesOut₂ j) = ∫ s in (0 : ℝ)..L, Q.eval s) :
    l2Weights3D nodesIn nodesOut₁ w₁ = l2Weights3D nodesIn nodesOut₂ w₂ := by
  rw [l2Weights3D_def, l2Weights3D_def, l2Weights1D_eq_of_quadrature_exact hinj hquad₁ hquad₂]

/-- Concrete intended-domain witness on `chebyshevType1Node 1 2` (`Nx = 2`) with a $4$-node
(`Nu = 2 * Nx = 4`) positive-weight quadrature rule on `[0, 1]` satisfying `PosDef` of `l2Weights3D`
and exactness on all polynomials with `Q.natDegree + 2 ≤ 4`. -/
theorem exists_exact_quadrature_chebyshev_two :
    ∃ (nodesOut : Fin 4 → ℝ) (w : Fin 4 → ℝ),
      Function.Injective nodesOut ∧ (∀ j, 0 < w j) ∧
      (l2Weights3D (chebyshevType1Node 1 2) nodesOut w).PosDef ∧
      ∀ Q : Polynomial ℝ, Q.natDegree + 2 ≤ 2 * 2 →
        ∑ j : Fin 4, w j * Q.eval (nodesOut j) = ∫ s in (0 : ℝ)..1, Q.eval s := by
  let nodesOut : Fin 4 → ℝ := ![0, 1 / 3, 2 / 3, 1]
  let w : Fin 4 → ℝ := ![1 / 8, 3 / 8, 3 / 8, 1 / 8]
  have hinjOut : Function.Injective nodesOut := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [nodesOut] at hij ⊢ <;> norm_num at hij
  have hw : ∀ j, 0 < w j := fun j ↦ by fin_cases j <;> simp [w]
  refine ⟨nodesOut, w, hinjOut, hw,
    posDef_l2Weights3D (by decide) (injective_chebyshevType1Node zero_lt_one) hinjOut hw, ?_⟩
  intro Q hQ
  have hQ_expand : ∀ s : ℝ, Q.eval s = Q.coeff 0 + Q.coeff 1 * s + Q.coeff 2 * s ^ 2 := fun s ↦ by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (by omega : Q.natDegree ≤ 2))]
    simp [Finset.sum_range_succ]
  simp_rw [hQ_expand]
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ Q.coeff 0) MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  have h2 : IntervalIntegrable (fun s : ℝ ↦ Q.coeff 1 * s) MeasureTheory.volume 0 1 :=
    (Continuous.mul continuous_const continuous_id).intervalIntegrable 0 1
  have h3 : IntervalIntegrable (fun s : ℝ ↦ Q.coeff 2 * s ^ 2) MeasureTheory.volume 0 1 :=
    (Continuous.mul continuous_const (continuous_pow 2)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow, Fin.sum_univ_four]
  simp only [nodesOut, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num; ring

/-- Conversion of a discrete force density `f` to a collocation force `F = Wt *ᵥ f`. -/
def forceFromDensity {n : Type*} [Fintype n] (Wt : Matrix n n ℝ) (f : n → ℝ) : n → ℝ := Wt *ᵥ f
/-- Definitional unfolding of `forceFromDensity`. -/
theorem forceFromDensity_def {n : Type*} [Fintype n] (Wt : Matrix n n ℝ) (f : n → ℝ) :
    forceFromDensity Wt f = Wt *ᵥ f := by rfl
/-- Coordinate evaluation of `forceFromDensity`. -/
@[simp, grind =] theorem forceFromDensity_apply {n : Type*} [Fintype n] (Wt : Matrix n n ℝ)
    (f : n → ℝ) (i : n) : forceFromDensity Wt f i = (Wt *ᵥ f) i := by rfl

/-- Discrete force-to-velocity mobility matrix $\widetilde{\mathbf{M}} =
\mathbf{M}\widetilde{\mathbf{W}}^{-1}$. -/
def forceMobility {n : Type*} [Fintype n] [DecidableEq n] (M Wt : Matrix n n ℝ) : Matrix n n ℝ :=
  M * Wt⁻¹
/-- Definitional unfolding of `forceMobility`. -/
theorem forceMobility_def {n : Type*} [Fintype n] [DecidableEq n] (M Wt : Matrix n n ℝ) :
    forceMobility M Wt = M * Wt⁻¹ := by rfl

/-- Applying `forceMobility M Wt` to `forceFromDensity Wt f` recovers `M *ᵥ f` when `IsUnit Wt`. -/
theorem forceMobility_mulVec_forceFromDensity {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) {Wt : Matrix n n ℝ} (hWt : IsUnit Wt) (f : n → ℝ) :
    forceMobility M Wt *ᵥ forceFromDensity Wt f = M *ᵥ f := by
  have hdet : IsUnit Wt.det := (isUnit_iff_isUnit_det Wt).mp hWt
  rw [forceMobility_def, forceFromDensity_def, mulVec_mulVec, Matrix.mul_assoc,
    Wt.nonsing_inv_mul hdet, Matrix.mul_one]

/-- Discrete fluid power dissipation identity:
`f ⬝ᵥ (Wt *ᵥ (M *ᵥ f)) = (Wt *ᵥ f) ⬝ᵥ (forceMobility M Wt *ᵥ (Wt *ᵥ f))` for `Wt.PosDef`. -/
theorem dotProduct_l2_mobility_eq_forceMobility {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) {Wt : Matrix n n ℝ} (hWt : Wt.PosDef) (f : n → ℝ) :
    f ⬝ᵥ (Wt *ᵥ (M *ᵥ f)) = (Wt *ᵥ f) ⬝ᵥ (forceMobility M Wt *ᵥ (Wt *ᵥ f)) := by
  have hWt_symm : Wtᵀ = Wt := by rw [← conjTranspose_eq_transpose_of_trivial, hWt.isHermitian.eq]
  calc f ⬝ᵥ (Wt *ᵥ (M *ᵥ f))
      = (f ᵥ* Wt) ⬝ᵥ (M *ᵥ f) := dotProduct_mulVec f Wt (M *ᵥ f)
    _ = (Wtᵀ *ᵥ f) ⬝ᵥ (M *ᵥ f) := by rw [← mulVec_transpose]
    _ = (Wt *ᵥ f) ⬝ᵥ (M *ᵥ f) := by rw [hWt_symm]
    _ = (Wt *ᵥ f) ⬝ᵥ (forceMobility M Wt *ᵥ (Wt *ᵥ f)) := by
          rw [← forceFromDensity_def Wt f, forceMobility_mulVec_forceFromDensity M hWt.isUnit f]

/-- Characterization of `PosDef (forceMobility M Wt)` for `Wt.PosDef` by `Wt`-self-adjointness
(`Wt * M = Mᵀ * Wt`) and strict positivity of dissipated fluid power. -/
theorem posDef_forceMobility_iff {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) {Wt : Matrix n n ℝ} (hWt : Wt.PosDef) :
    (forceMobility M Wt).PosDef ↔
      Wt * M = Mᵀ * Wt ∧ ∀ f : n → ℝ, f ≠ 0 → 0 < f ⬝ᵥ (Wt *ᵥ (M *ᵥ f)) := by
  have hdet : IsUnit Wt.det := (isUnit_iff_isUnit_det Wt).mp hWt.isUnit
  have hWt_symm : Wtᵀ = Wt := by rw [← conjTranspose_eq_transpose_of_trivial, hWt.isHermitian.eq]
  have hinv_symm : (Wt⁻¹)ᵀ = Wt⁻¹ := by rw [transpose_nonsing_inv, hWt_symm]
  have hmul_inv : Wt * Wt⁻¹ = 1 := Wt.mul_nonsing_inv hdet
  have hinv_mul : Wt⁻¹ * Wt = 1 := Wt.nonsing_inv_mul hdet
  rw [posDef_iff_dotProduct_mulVec]
  refine and_congr ?_ ?_
  · rw [isHermitian_iff_isSymm, Matrix.IsSymm, forceMobility_def, transpose_mul, hinv_symm]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · calc Wt * M = Wt * (M * Wt⁻¹) * Wt := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, hinv_mul, mul_one]
        _ = Wt * (Wt⁻¹ * Mᵀ) * Wt := by rw [← h]
        _ = Mᵀ * Wt := by rw [← Matrix.mul_assoc Wt Wt⁻¹, hmul_inv, one_mul]
    · calc Wt⁻¹ * Mᵀ = Wt⁻¹ * (Mᵀ * Wt) * Wt⁻¹ := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, hmul_inv, mul_one]
        _ = Wt⁻¹ * (Wt * M) * Wt⁻¹ := by rw [← h]
        _ = M * Wt⁻¹ := by rw [← Matrix.mul_assoc Wt⁻¹ Wt, hinv_mul, one_mul]
  · refine ⟨fun hpos f hf ↦ ?_, fun hpos F hF ↦ ?_⟩
    · have hWf : Wt *ᵥ f ≠ 0 := fun h0 ↦ hf (hWt.mulVec_injective (by simpa using h0))
      rw [dotProduct_l2_mobility_eq_forceMobility M hWt f]
      simpa only [star_trivial] using hpos hWf
    · let f := Wt⁻¹ *ᵥ F
      have hWf : Wt *ᵥ f = F := by
        change Wt *ᵥ (Wt⁻¹ *ᵥ F) = F; rw [mulVec_mulVec, hmul_inv, one_mulVec]
      have hf : f ≠ 0 := fun hf0 ↦ hF (by rw [← hWf, hf0, mulVec_zero])
      have h := hpos f hf
      rw [dotProduct_l2_mobility_eq_forceMobility M hWt f, hWf] at h
      simpa only [star_trivial] using h

/-! ### 3. Discrete Bending Energy and Force -/

/-- Discrete bending stiffness matrix
$\mathbf{L} = \kappa (\mathbf{D}^2)^T \widetilde{\mathbf{W}} \mathbf{D}^2$. -/
def bendingStiffnessMatrix {n : Type*} [Fintype n] [DecidableEq n] (κ : ℝ) (D Wt : Matrix n n ℝ) :
    Matrix n n ℝ := κ • ((D ^ 2)ᵀ * Wt * (D ^ 2))
/-- Definitional unfolding of `bendingStiffnessMatrix`. -/
theorem bendingStiffnessMatrix_def {n : Type*} [Fintype n] [DecidableEq n] (κ : ℝ)
    (D Wt : Matrix n n ℝ) : bendingStiffnessMatrix κ D Wt = κ • ((D ^ 2)ᵀ * Wt * (D ^ 2)) := by rfl

/-- Symmetry of `bendingStiffnessMatrix` when `Wt` is symmetric. -/
theorem isSymm_bendingStiffnessMatrix {n : Type*} [Fintype n] [DecidableEq n] (κ : ℝ)
    (D : Matrix n n ℝ) {Wt : Matrix n n ℝ} (hWt : Wt.IsSymm) :
    (bendingStiffnessMatrix κ D Wt).IsSymm := by
  rw [Matrix.IsSymm, bendingStiffnessMatrix_def, transpose_smul, transpose_mul, transpose_mul,
    transpose_transpose, hWt.eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of `bendingStiffnessMatrix` for `0 ≤ κ` and `Wt.PosSemidef`. -/
theorem posSemidef_bendingStiffnessMatrix {n : Type*} [Fintype n] [DecidableEq n] {κ : ℝ}
    (hκ : 0 ≤ κ) (D : Matrix n n ℝ) {Wt : Matrix n n ℝ} (hWt : Wt.PosSemidef) :
    (bendingStiffnessMatrix κ D Wt).PosSemidef := by
  rw [bendingStiffnessMatrix_def, ← conjTranspose_eq_transpose_of_trivial]
  exact (hWt.conjTranspose_mul_mul_same (D ^ 2)).smul hκ

/-- Nullspace equivalence `bendingStiffnessMatrix κ D Wt *ᵥ X = 0 ↔ (D ^ 2) *ᵥ X = 0` when
`0 < κ` and `Wt.PosDef`. -/
theorem bendingStiffnessMatrix_mulVec_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    {κ : ℝ} (hκ : 0 < κ) (D : Matrix n n ℝ) {Wt : Matrix n n ℝ} (hWt : Wt.PosDef) (X : n → ℝ) :
    bendingStiffnessMatrix κ D Wt *ᵥ X = 0 ↔ (D ^ 2) *ᵥ X = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [bendingStiffnessMatrix_def, smul_mulVec, smul_eq_zero] at h
    have h0 : ((D ^ 2)ᵀ * Wt * (D ^ 2)) *ᵥ X = 0 := h.resolve_left hκ.ne'
    have hquad : ((D ^ 2) *ᵥ X) ⬝ᵥ (Wt *ᵥ ((D ^ 2) *ᵥ X)) = 0 := by
      calc ((D ^ 2) *ᵥ X) ⬝ᵥ (Wt *ᵥ ((D ^ 2) *ᵥ X))
          = (X ᵥ* (D ^ 2)ᵀ) ⬝ᵥ (Wt *ᵥ ((D ^ 2) *ᵥ X)) := by rw [vecMul_transpose]
        _ = X ⬝ᵥ ((D ^ 2)ᵀ *ᵥ (Wt *ᵥ ((D ^ 2) *ᵥ X))) := (dotProduct_mulVec X (D ^ 2)ᵀ _).symm
        _ = X ⬝ᵥ (((D ^ 2)ᵀ * Wt * (D ^ 2)) *ᵥ X) := by rw [mulVec_mulVec, mulVec_mulVec]
        _ = 0 := by rw [h0, dotProduct_zero]
    by_contra hne
    have hpos := hWt.dotProduct_mulVec_pos hne
    simp only [star_trivial] at hpos
    exact hpos.ne' hquad
  · rw [bendingStiffnessMatrix_def, smul_mulVec, ← mulVec_mulVec, h, mulVec_zero, smul_zero]

/-- Discrete filament bending energy $\mathcal{E}^{(\kappa)}[\mathbf{X}] =
\frac{1}{2}\mathbf{X}^T \mathbf{L}\mathbf{X}$. -/
def discreteBendingEnergy {n : Type*} [Fintype n] (Lmat : Matrix n n ℝ) (X : n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (X ⬝ᵥ (Lmat *ᵥ X))
/-- Definitional unfolding of `discreteBendingEnergy`. -/
theorem discreteBendingEnergy_def {n : Type*} [Fintype n] (Lmat : Matrix n n ℝ) (X : n → ℝ) :
    discreteBendingEnergy Lmat X = (1 / 2 : ℝ) * (X ⬝ᵥ (Lmat *ᵥ X)) := by rfl
/-- Discrete bending energy at zero vanishes. -/
@[simp, grind =] theorem discreteBendingEnergy_zero {n : Type*} [Fintype n] (Lmat : Matrix n n ℝ) :
    discreteBendingEnergy Lmat 0 = 0 := by simp [discreteBendingEnergy_def]

/-- Nonnegativity of `discreteBendingEnergy` for positive-semidefinite `Lmat`. -/
theorem discreteBendingEnergy_nonneg {n : Type*} [Fintype n] {Lmat : Matrix n n ℝ}
    (hL : Lmat.PosSemidef) (X : n → ℝ) : 0 ≤ discreteBendingEnergy Lmat X := by
  rw [discreteBendingEnergy_def]
  exact mul_nonneg (by norm_num) (by simpa only [star_trivial] using hL.dotProduct_mulVec_nonneg X)

/-- Explicit second-derivative form of `discreteBendingEnergy`:
`(κ / 2) * (((D ^ 2) *ᵥ X) ⬝ᵥ (Wt *ᵥ ((D ^ 2) *ᵥ X)))`. -/
theorem discreteBendingEnergy_bendingStiffnessMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (κ : ℝ) (D Wt : Matrix n n ℝ) (X : n → ℝ) :
    discreteBendingEnergy (bendingStiffnessMatrix κ D Wt) X =
      (κ / 2) * (((D ^ 2) *ᵥ X) ⬝ᵥ (Wt *ᵥ ((D ^ 2) *ᵥ X))) := by
  rw [discreteBendingEnergy_def, bendingStiffnessMatrix_def, smul_mulVec, dotProduct_smul,
    smul_eq_mul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  ring

/-- Discrete bending force $\mathbf{F}^{(\kappa)} = -\mathbf{L}\mathbf{X}$. -/
def discreteBendingForce {n : Type*} [Fintype n] (Lmat : Matrix n n ℝ) (X : n → ℝ) : n → ℝ :=
  -(Lmat *ᵥ X)
/-- Definitional unfolding of `discreteBendingForce`. -/
theorem discreteBendingForce_def {n : Type*} [Fintype n] (Lmat : Matrix n n ℝ) (X : n → ℝ) :
    discreteBendingForce Lmat X = -(Lmat *ᵥ X) := by rfl
/-- Coordinate evaluation of `discreteBendingForce`. -/
@[simp, grind =] theorem discreteBendingForce_apply {n : Type*} [Fintype n] (Lmat : Matrix n n ℝ)
    (X : n → ℝ) (i : n) : discreteBendingForce Lmat X i = -(Lmat *ᵥ X) i := by rfl
/-- Discrete bending force at zero vanishes. -/
@[simp, grind =] theorem discreteBendingForce_zero {n : Type*} [Fintype n] (Lmat : Matrix n n ℝ) :
    discreteBendingForce Lmat 0 = 0 := by simp [discreteBendingForce_def]

/-- Exact Fréchet derivative of `discreteBendingEnergy Lmat` on `n → ℝ` for symmetric `Lmat`. -/
theorem hasFDerivAt_discreteBendingEnergy {n : Type*} [Fintype n] {Lmat : Matrix n n ℝ}
    (hL : Lmat.IsSymm) (X : n → ℝ) :
    HasFDerivAt (discreteBendingEnergy Lmat)
      (∑ i : n, (Lmat *ᵥ X) i • (ContinuousLinearMap.proj i : (n → ℝ) →L[ℝ] ℝ)) X := by
  let proj (i : n) : (n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let Lrow (i : n) : (n → ℝ) →L[ℝ] ℝ := ∑ j : n, Lmat i j • proj j
  have hfn : discreteBendingEnergy Lmat =
      fun Y : n → ℝ ↦ (1 / 2 : ℝ) * (∑ i : n, ⇑(proj i) * ⇑(Lrow i)) Y := by
    ext Y
    simp only [discreteBendingEnergy_def, dotProduct, mulVec, proj, Lrow, Finset.sum_apply,
      Pi.mul_apply, sum_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul]
  rw [hfn]
  have hsum := (HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
    ((proj i).hasFDerivAt (x := X)).mul ((Lrow i).hasFDerivAt (x := X))).const_mul (1 / 2 : ℝ)
  refine hsum.congr_fderiv ?_
  ext H
  simp only [proj, Lrow, sum_apply, ContinuousLinearMap.proj_apply, FunLike.coe_add,
    FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsym : ∑ i : n, X i * ∑ j : n, Lmat i j * H j = ∑ i : n, (Lmat *ᵥ X) i * H i := by
    calc ∑ i : n, X i * ∑ j : n, Lmat i j * H j
        = X ⬝ᵥ (Lmat *ᵥ H) := by simp only [dotProduct, mulVec]
      _ = (Lmatᵀ *ᵥ X) ⬝ᵥ H := by rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = ∑ i : n, (Lmat *ᵥ X) i * H i := by rw [hL.eq]; rfl
  rw [Finset.sum_add_distrib, hsym]
  change (1 / 2 : ℝ) * (∑ i : n, (Lmat *ᵥ X) i * H i + ∑ i : n, (Lmat *ᵥ X) i * H i) =
    ∑ i : n, (Lmat *ᵥ X) i * H i
  linarith

/-- Directional action of `fderiv ℝ (discreteBendingEnergy Lmat) X` as the negative inner product
with `discreteBendingForce Lmat X` for symmetric `Lmat`. -/
theorem fderiv_discreteBendingEnergy_apply {n : Type*} [Fintype n] {Lmat : Matrix n n ℝ}
    (hL : Lmat.IsSymm) (X H : n → ℝ) :
    fderiv ℝ (discreteBendingEnergy Lmat) X H = -(discreteBendingForce Lmat X ⬝ᵥ H) := by
  rw [(hasFDerivAt_discreteBendingEnergy hL X).fderiv, discreteBendingForce_def]
  simp only [sum_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, dotProduct, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_neg]

/-- Exact Euclidean gradient of `discreteBendingEnergy Lmat` on `EuclideanSpace ℝ n` for symmetric
`Lmat`. -/
theorem hasGradientAt_discreteBendingEnergy {n : Type*} [Fintype n] {Lmat : Matrix n n ℝ}
    (hL : Lmat.IsSymm) (x : EuclideanSpace ℝ n) :
    HasGradientAt (fun y : EuclideanSpace ℝ n ↦ discreteBendingEnergy Lmat y.ofLp)
      (WithLp.toLp 2 (Lmat *ᵥ x.ofLp)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ n ↦ discreteBendingEnergy Lmat y.ofLp)
      ((∑ i : n, (Lmat *ᵥ x.ofLp) i • (ContinuousLinearMap.proj i : (n → ℝ) →L[ℝ] ℝ)).comp
        (EuclideanSpace.equiv n ℝ).toContinuousLinearMap) x :=
    (hasFDerivAt_discreteBendingEnergy hL x.ofLp).comp x
      (EuclideanSpace.equiv n ℝ).toContinuousLinearMap.hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, EuclideanSpace.equiv,
    PiLp.continuousLinearEquiv_apply, sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Variational force-gradient relation `-∇ E^(κ)(X) = discreteBendingForce Lmat X` on
`EuclideanSpace ℝ n` for symmetric `Lmat`. -/
theorem neg_gradient_discreteBendingEnergy {n : Type*} [Fintype n] {Lmat : Matrix n n ℝ}
    (hL : Lmat.IsSymm) (x : EuclideanSpace ℝ n) :
    -gradient (fun y : EuclideanSpace ℝ n ↦ discreteBendingEnergy Lmat y.ofLp) x =
      WithLp.toLp 2 (discreteBendingForce Lmat x.ofLp) := by
  rw [(hasGradientAt_discreteBendingEnergy hL x).gradient, discreteBendingForce_def]; rfl

/-! ### 4. Kinematic Matrix $\mathbf{K}$, Nullspace Dimension $N$, and Saddle-Point Mobility -/

/-- Block-diagonal $3N \times 3N$ cross-product matrix $\mathbf{C}[\boldsymbol{\tau}]$ applying
`TauCeti.crossProductMatrix ℝ (τ p)` (`v ↦ τ p ⨯₃ v`) on each tangent node `p : Fin N`. -/
def crossBlockMatrix {N : ℕ} (τ : Fin N → Fin 3 → ℝ) :
    Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ :=
  Matrix.of fun (p, i) (q, j) ↦
    if p = q then TauCeti.crossProductMatrix ℝ (τ p) i j else 0
/-- Definitional unfolding of `crossBlockMatrix`. -/
theorem crossBlockMatrix_def {N : ℕ} (τ : Fin N → Fin 3 → ℝ) :
    crossBlockMatrix τ = Matrix.of fun (p, i) (q, j) ↦
      if p = q then TauCeti.crossProductMatrix ℝ (τ p) i j else 0 := by rfl
/-- Diagonal $3 \times 3$ block of `crossBlockMatrix` at tangent node `p`. -/
@[simp, grind =] theorem crossBlockMatrix_apply_same {N : ℕ} (τ : Fin N → Fin 3 → ℝ) (p : Fin N)
    (i j : Fin 3) : crossBlockMatrix τ (p, i) (p, j) = TauCeti.crossProductMatrix ℝ (τ p) i j := by
  simp [crossBlockMatrix_def]
/-- Off-diagonal $3 \times 3$ blocks of `crossBlockMatrix` vanish. -/
@[simp, grind =] theorem crossBlockMatrix_apply_of_ne {N : ℕ} (τ : Fin N → Fin 3 → ℝ)
    {p q : Fin N} (hpq : p ≠ q) (i j : Fin 3) : crossBlockMatrix τ (p, i) (q, j) = 0 := by
  simp [crossBlockMatrix_def, hpq]

/-- `crossBlockMatrix τ` is skew-symmetric. -/
@[simp] theorem transpose_crossBlockMatrix {N : ℕ} (τ : Fin N → Fin 3 → ℝ) :
    (crossBlockMatrix τ)ᵀ = -crossBlockMatrix τ := by
  ext ⟨p, i⟩ ⟨q, j⟩
  by_cases hpq : p = q
  · subst hpq
    simpa [crossBlockMatrix_def] using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i j)
      (TauCeti.transpose_crossProductMatrix (R := ℝ) (τ p))
  · simp [crossBlockMatrix_def, hpq, Ne.symm hpq]

/-- Pointwise cross-product action `(crossBlockMatrix τ *ᵥ Ω) (p, i) = (τ p ⨯₃ Ω_p) i`. -/
@[simp, grind =] theorem crossBlockMatrix_mulVec {N : ℕ} (τ : Fin N → Fin 3 → ℝ)
    (Ω : Fin N × Fin 3 → ℝ) (p : Fin N) (i : Fin 3) :
    (crossBlockMatrix τ *ᵥ Ω) (p, i) = (τ p ⨯₃ fun j ↦ Ω (p, j)) i := by
  rw [← TauCeti.crossProductMatrix_mulVec (R := ℝ) (τ p) (fun j ↦ Ω (p, j))]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, crossBlockMatrix_def, Matrix.of_apply]
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hqp; simp [Ne.symm hqp]
  · intro hp; exact False.elim (hp (Finset.mem_univ p))

/-- Discrete kinematic matrix $\mathbf{K} = \boldsymbol{\mathcal{X}}
\begin{pmatrix} -\mathbf{C}[\boldsymbol{\tau}] & \mathbf{0} \\ \mathbf{0} & \mathbf{I}_3
\end{pmatrix}$. -/
def kinematicMatrix {N : ℕ}
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ) (τ : Fin N → Fin 3 → ℝ) :
    Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ :=
  𝒳 * Matrix.fromBlocks (-crossBlockMatrix τ) 0 0 1
/-- Definitional unfolding of `kinematicMatrix`. -/
theorem kinematicMatrix_def {N : ℕ}
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ) (τ : Fin N → Fin 3 → ℝ) :
    kinematicMatrix 𝒳 τ = 𝒳 * Matrix.fromBlocks (-crossBlockMatrix τ) 0 0 1 := by rfl

/-- Action of `kinematicMatrix 𝒳 τ` on `Sum.elim Ω Ump`. -/
theorem kinematicMatrix_mulVec_sumElim {N : ℕ}
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (τ : Fin N → Fin 3 → ℝ) (Ω : Fin N × Fin 3 → ℝ) (Ump : Fin 3 → ℝ) :
    kinematicMatrix 𝒳 τ *ᵥ Sum.elim Ω Ump =
      𝒳 *ᵥ Sum.elim (-(crossBlockMatrix τ *ᵥ Ω)) Ump := by
  rw [kinematicMatrix_def, ← mulVec_mulVec, fromBlocks_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr, neg_mulVec, zero_mulVec, zero_mulVec, one_mulVec, add_zero, zero_add]

/-- Canonical index bijection between `Fin (N + 1) × Fin 3` and `(Fin N × Fin 3) ⊕ Fin 3`. -/
def nodeKinematicEquiv (N : ℕ) : (Fin (N + 1) × Fin 3) ≃ ((Fin N × Fin 3) ⊕ Fin 3) :=
  ((finSumFinEquiv (m := N) (n := 1)).symm.prodCongr (Equiv.refl (Fin 3))).trans
    ((Equiv.sumProdDistrib (Fin N) (Fin 1) (Fin 3)).trans
      (Equiv.sumCongr (Equiv.refl (Fin N × Fin 3)) (Equiv.uniqueProd (Fin 3) (Fin 1))))

/-- Equivalence between `Function.Injective 𝒳.mulVec` and unit determinant after reindexing by
`nodeKinematicEquiv N`. -/
theorem mulVec_injective_iff_isUnit_det_reindex {N : ℕ}
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ) :
    Function.Injective 𝒳.mulVec ↔
      IsUnit (𝒳.reindex (nodeKinematicEquiv N) (Equiv.refl _)).det := by
  let M : Matrix (KinematicIdx N) (KinematicIdx N) ℝ :=
    𝒳.reindex (nodeKinematicEquiv N) (Equiv.refl _)
  have hinj : Function.Injective 𝒳.mulVec ↔ Function.Injective M.mulVec := by
    refine ⟨fun h u v huv ↦ h ?_, fun h u v huv ↦ h ?_⟩
    · ext p; simpa [M, Matrix.reindex_apply, Matrix.submatrix_apply, mulVec] using
        congrFun huv (nodeKinematicEquiv N p)
    · ext q; simpa [M, Matrix.reindex_apply, Matrix.submatrix_apply, mulVec] using
        congrFun huv ((nodeKinematicEquiv N).symm q)
  rw [hinj, Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]

private lemma cross_eq_zero_iff_exists_smul {u v : Fin 3 → ℝ} (hu : u ≠ 0) :
    u ⨯₃ v = 0 ↔ ∃ c : ℝ, v = c • u := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ by rw [hc, map_smul, cross_self, smul_zero]⟩
  have htriple := cross_cross_eq_smul_sub_smul' u u v
  rw [h, map_zero, eq_comm, sub_eq_zero] at htriple
  have huu : u ⬝ᵥ u ≠ 0 := fun h0 ↦ hu (dotProduct_self_eq_zero.mp h0)
  refine ⟨(u ⬝ᵥ v) / (u ⬝ᵥ u), ?_⟩
  ext i; have hi := congrFun htriple i
  simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
  field_simp [huu]; linarith

/-- **Nullspace characterization of `kinematicMatrix`.**
When `𝒳` is injective (invertible) and every `τ p ≠ 0`, `kinematicMatrix 𝒳 τ *ᵥ α = 0` holds iff
each rotation rate `α_p` is parallel to `τ p` and the midpoint velocity vanishes. -/
theorem kinematicMatrix_mulVec_eq_zero_iff {N : ℕ}
    {𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ}
    (h𝒳 : Function.Injective 𝒳.mulVec) {τ : Fin N → Fin 3 → ℝ} (hτ : ∀ p : Fin N, τ p ≠ 0)
    (α : (Fin N × Fin 3) ⊕ Fin 3 → ℝ) :
    kinematicMatrix 𝒳 τ *ᵥ α = 0 ↔
      (∃ c : Fin N → ℝ, ∀ p : Fin N, (fun i ↦ α (Sum.inl (p, i))) = c p • τ p) ∧
        (∀ i : Fin 3, α (Sum.inr i) = 0) := by
  have hsplit : α = Sum.elim (α ∘ Sum.inl) (α ∘ Sum.inr) := (Sum.elim_comp_inl_inr α).symm
  conv_lhs => rw [hsplit, kinematicMatrix_mulVec_sumElim]
  have hinj_zero :
      𝒳 *ᵥ Sum.elim (-(crossBlockMatrix τ *ᵥ (α ∘ Sum.inl))) (α ∘ Sum.inr) = 0 ↔
        Sum.elim (-(crossBlockMatrix τ *ᵥ (α ∘ Sum.inl))) (α ∘ Sum.inr) = 0 :=
    ⟨fun h ↦ h𝒳 (by simpa only [mulVec_zero] using h), fun h ↦ by rw [h, mulVec_zero]⟩
  have hsum_zero :
      Sum.elim (-(crossBlockMatrix τ *ᵥ (α ∘ Sum.inl))) (α ∘ Sum.inr) = 0 ↔
        crossBlockMatrix τ *ᵥ (α ∘ Sum.inl) = 0 ∧ ∀ i : Fin 3, α (Sum.inr i) = 0 := by
    refine ⟨fun h ↦ ⟨?_, fun i ↦ congrFun h (Sum.inr i)⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
    · ext ⟨p, i⟩; simpa using congrFun h (Sum.inl (p, i))
    · ext (q | i); · simp [h1]
      · exact h2 i
  rw [hinj_zero, hsum_zero]
  refine and_congr ⟨fun hC ↦ ?_, ?_⟩ Iff.rfl
  · have hp : ∀ p : Fin N, ∃ c : ℝ, (fun i ↦ α (Sum.inl (p, i))) = c • τ p := fun p ↦ by
      apply (cross_eq_zero_iff_exists_smul (hτ p)).mp
      ext i; simpa only [crossBlockMatrix_mulVec, Function.comp_apply, Pi.zero_apply] using
        congrFun hC (p, i)
    exact ⟨fun p ↦ (hp p).choose, fun p ↦ (hp p).choose_spec⟩
  · rintro ⟨c, hc⟩; ext ⟨p, i⟩; rw [crossBlockMatrix_mulVec]
    change (τ p ⨯₃ fun j ↦ α (Sum.inl (p, j))) i = 0
    rw [hc p, map_smul, cross_self, smul_zero, Pi.zero_apply]

/-- **Nullspace dimension theorem for `kinematicMatrix`.**
When `𝒳` is injective (invertible) and every `τ p ≠ 0`, `ker (kinematicMatrix 𝒳 τ)` has exact real
dimension `N`. -/
theorem finrank_ker_kinematicMatrix {N : ℕ}
    {𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ}
    (h𝒳 : Function.Injective 𝒳.mulVec) {τ : Fin N → Fin 3 → ℝ} (hτ : ∀ p : Fin N, τ p ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (kinematicMatrix 𝒳 τ).toLin') = N := by
  let φ : (Fin N → ℝ) →ₗ[ℝ] ((Fin N × Fin 3) ⊕ Fin 3 → ℝ) :=
    { toFun := fun c ↦ Sum.elim (fun p ↦ c p.1 * τ p.1 p.2) 0
      map_add' := fun _ _ ↦ by ext (⟨p, i⟩ | i) <;> simp [add_mul]
      map_smul' := fun _ _ ↦ by ext (⟨p, i⟩ | i) <;> simp [mul_assoc] }
  have hφ_inj : Function.Injective φ := by
    intro c₁ c₂ hc; ext p
    have hp : (c₁ p - c₂ p) • τ p = 0 := by
      ext i; have hi := congrFun hc (Sum.inl (p, i))
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul] at hi ⊢
      linarith
    exact sub_eq_zero.mp ((smul_eq_zero.mp hp).resolve_right (hτ p))
  have hrange : LinearMap.range φ = LinearMap.ker (kinematicMatrix 𝒳 τ).toLin' := by
    ext α
    simp only [LinearMap.mem_range, LinearMap.mem_ker, toLin'_apply,
      kinematicMatrix_mulVec_eq_zero_iff h𝒳 hτ]
    refine ⟨fun ⟨c, hc⟩ ↦ hc ▸ ⟨⟨c, fun _ ↦ rfl⟩, fun _ ↦ rfl⟩, fun ⟨⟨c, hc⟩, hr⟩ ↦ ⟨c, ?_⟩⟩
    ext (⟨p, i⟩ | i)
    · exact (congrFun (hc p) i).symm
    · exact (hr i).symm
  have hequiv : (Fin N → ℝ) ≃ₗ[ℝ] LinearMap.ker (kinematicMatrix 𝒳 τ).toLin' :=
    (LinearEquiv.ofInjective φ hφ_inj).trans (LinearEquiv.ofEq _ _ hrange)
  rw [← hequiv.finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- Unit-tangent specialization: when `IsUnit (𝒳.reindex (nodeKinematicEquiv N) (Equiv.refl _)).det`
and `∀ p, τ p ⬝ᵥ τ p = 1`, `Module.finrank ℝ (LinearMap.ker (kinematicMatrix 𝒳 τ).toLin') = N`. -/
theorem finrank_ker_kinematicMatrix_of_unit_tangents {N : ℕ}
    {𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ}
    (h𝒳 : IsUnit (𝒳.reindex (nodeKinematicEquiv N) (Equiv.refl _)).det)
    {τ : Fin N → Fin 3 → ℝ} (hτ : ∀ p : Fin N, τ p ⬝ᵥ τ p = 1) :
    Module.finrank ℝ (LinearMap.ker (kinematicMatrix 𝒳 τ).toLin') = N :=
  finrank_ker_kinematicMatrix ((mulVec_injective_iff_isUnit_det_reindex 𝒳).mpr h𝒳) fun p hp0 ↦ by
    have h1 := hτ p; rw [hp0, zero_dotProduct] at h1; exact zero_ne_one h1

/-! #### Projected Constrained Mobility $\widehat{\mathbf{N}}$ and Discrete Saddle-Point System -/

section SaddlePointSystem

variable {m k : Type*} [Fintype m] [Fintype k]

/-- Solution predicate for the $2 \times 2$ block constrained saddle-point system
`-(Mfor *ᵥ Λ) + K *ᵥ α = rhs ∧ Kᵀ *ᵥ Λ = 0`. -/
def IsSaddlePointSolution (Mfor : Matrix m m ℝ) (K : Matrix m k ℝ) (rhs : m → ℝ)
    (Λ : m → ℝ) (α : k → ℝ) : Prop :=
  -(Mfor *ᵥ Λ) + K *ᵥ α = rhs ∧ Kᵀ *ᵥ Λ = 0
/-- Definitional unfolding of `IsSaddlePointSolution`. -/
theorem isSaddlePointSolution_def (Mfor : Matrix m m ℝ) (K : Matrix m k ℝ) (rhs : m → ℝ)
    (Λ : m → ℝ) (α : k → ℝ) :
    IsSaddlePointSolution Mfor K rhs Λ α ↔ -(Mfor *ᵥ Λ) + K *ᵥ α = rhs ∧ Kᵀ *ᵥ Λ = 0 := by rfl
/-- Characterization of `IsSaddlePointSolution` by its primal and constraint equations. -/
@[simp, grind =] theorem isSaddlePointSolution_iff {Mfor : Matrix m m ℝ} {K : Matrix m k ℝ}
    {rhs : m → ℝ} {Λ : m → ℝ} {α : k → ℝ} :
    IsSaddlePointSolution Mfor K rhs Λ α ↔ -(Mfor *ᵥ Λ) + K *ᵥ α = rhs ∧ Kᵀ *ᵥ Λ = 0 := by rfl

/-- Equivalence between `IsSaddlePointSolution` and the $2 \times 2$ block matrix equation
`Matrix.fromBlocks (-Mfor) K Kᵀ 0 *ᵥ Sum.elim Λ α = Sum.elim rhs 0`. -/
theorem fromBlocks_mulVec_iff_isSaddlePointSolution (Mfor : Matrix m m ℝ) (K : Matrix m k ℝ)
    (rhs : m → ℝ) (Λ : m → ℝ) (α : k → ℝ) :
    Matrix.fromBlocks (-Mfor) K Kᵀ (0 : Matrix k k ℝ) *ᵥ Sum.elim Λ α = Sum.elim rhs 0 ↔
      IsSaddlePointSolution Mfor K rhs Λ α := by
  rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, neg_mulVec, zero_mulVec, add_zero,
    isSaddlePointSolution_iff]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  · ext i; exact congrFun h (Sum.inl i)
  · ext j; exact congrFun h (Sum.inr j)
  · ext (i | j)
    · exact congrFun h1 i
    · exact congrFun h2 j

private lemma mul_gram_pinv_mul_gram (B : Matrix m k ℝ) : B * (Bᴴ * B).pinv * (Bᴴ * B) = B := by
  let A : Matrix k k ℝ := Bᴴ * B
  let Q : Matrix k k ℝ := A.pinv * A
  have hQH : Qᴴ = Q := (isHermitian_pinv_mul A).eq
  have hAQ : A * Q = A := by change A * (A.pinv * A) = A; rw [← Matrix.mul_assoc, mul_pinv_mul_self]
  have hdiff : (B * Q - B)ᴴ * (B * Q - B) = 0 := by
    calc (B * Q - B)ᴴ * (B * Q - B)
        = (Q * Bᴴ - Bᴴ) * (B * Q - B) := by rw [conjTranspose_sub, conjTranspose_mul, hQH]
      _ = Q * ((Bᴴ * B) * Q) - Q * (Bᴴ * B) - (Bᴴ * B) * Q + Bᴴ * B := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
      _ = Q * A - Q * A - A + A := by change Q * (A * Q) - Q * A - A * Q + A = _; rw [hAQ]
      _ = 0 := by abel
  simpa only [A, Q, Matrix.mul_assoc] using sub_eq_zero.mp (conjTranspose_mul_self_eq_zero.mp hdiff)

section DecidableM

variable [DecidableEq m]

/-- Projected constrained mobility matrix
$\widehat{\mathbf{N}} = \mathbf{K}(\mathbf{K}^T \widetilde{\mathbf{M}}^{-1}\mathbf{K})^\dagger
\mathbf{K}^T$. -/
def projectedMobility (Mfor : Matrix m m ℝ) (K : Matrix m k ℝ) : Matrix m m ℝ :=
  K * (Kᵀ * Mfor⁻¹ * K).pinv * Kᵀ
/-- Definitional unfolding of `projectedMobility`. -/
theorem projectedMobility_def (Mfor : Matrix m m ℝ) (K : Matrix m k ℝ) :
    projectedMobility Mfor K = K * (Kᵀ * Mfor⁻¹ * K).pinv * Kᵀ := by rfl

private lemma isSymm_inv_of_posDef {Mfor : Matrix m m ℝ} (hM : Mfor.PosDef) :
    (Mfor⁻¹)ᵀ = Mfor⁻¹ := by
  have h : (Mfor⁻¹)ᴴ = Mfor⁻¹ := hM.inv.isHermitian.eq
  rwa [conjTranspose_eq_transpose_of_trivial] at h

omit [Fintype k] in
private lemma isSymm_schur {Mfor : Matrix m m ℝ} (hM : Mfor.PosDef) (K : Matrix m k ℝ) :
    (Kᵀ * Mfor⁻¹ * K)ᵀ = Kᵀ * Mfor⁻¹ * K := by
  rw [transpose_mul, transpose_mul, transpose_transpose, isSymm_inv_of_posDef hM, Matrix.mul_assoc]

private lemma isSymm_schur_pinv {Mfor : Matrix m m ℝ} (hM : Mfor.PosDef) (K : Matrix m k ℝ) :
    (Kᵀ * Mfor⁻¹ * K).pinv.IsSymm := by
  have hA_herm : (Kᵀ * Mfor⁻¹ * K).IsHermitian := isHermitian_iff_isSymm.mpr (isSymm_schur hM K)
  rw [← isHermitian_iff_isSymm, Matrix.IsHermitian, ← pinv_conjTranspose, hA_herm.eq]

private lemma posSemidef_schur_pinv {Mfor : Matrix m m ℝ} (hM : Mfor.PosDef) (K : Matrix m k ℝ) :
    (Kᵀ * Mfor⁻¹ * K).pinv.PosSemidef := by
  let A := Kᵀ * Mfor⁻¹ * K
  have hA_psd : A.PosSemidef := by
    change (Kᵀ * Mfor⁻¹ * K).PosSemidef
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hM.inv.posSemidef.conjTranspose_mul_mul_same K
  have hpinv_herm : A.pinvᴴ = A.pinv := by
    rw [conjTranspose_eq_transpose_of_trivial, (isSymm_schur_pinv hM K).eq]
  have hfac : A.pinv = A.pinvᴴ * A * A.pinv := by rw [hpinv_herm, pinv_mul_self_mul_pinv]
  rw [hfac]; exact hA_psd.conjTranspose_mul_mul_same A.pinv

private lemma schur_mul_pinv_mul_transpose {Mfor : Matrix m m ℝ} (hM : Mfor.PosDef)
    (K : Matrix m k ℝ) : (Kᵀ * Mfor⁻¹ * K) * (Kᵀ * Mfor⁻¹ * K).pinv * Kᵀ = Kᵀ := by
  let R := hM.invSqrt
  let B := R * K
  let A := Kᵀ * Mfor⁻¹ * K
  have hR_symm : Rᵀ = R := hM.isSymm_invSqrt.eq
  have hBB : Bᴴ * B = A := by
    rw [conjTranspose_eq_transpose_of_trivial]
    calc (R * K)ᵀ * (R * K)
        = Kᵀ * (Rᵀ * R) * K := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = A := by rw [hR_symm, hM.invSqrt_mul_invSqrt]
  have hgram : B * A.pinv * A = B := by simpa only [hBB] using mul_gram_pinv_mul_gram B
  have htr : A * A.pinv * Bᵀ = Bᵀ := by
    calc A * A.pinv * Bᵀ
        = Aᵀ * (A.pinvᵀ * Bᵀ) := by
            rw [isSymm_schur hM K, (isSymm_schur_pinv hM K).eq, Matrix.mul_assoc]
      _ = (B * A.pinv * A)ᵀ := by rw [← transpose_mul, ← transpose_mul]
      _ = Bᵀ := by rw [hgram]
  have hBtr : Bᵀ = Kᵀ * R := by rw [transpose_mul, hR_symm]
  rw [hBtr] at htr
  calc A * A.pinv * Kᵀ
      = (A * A.pinv * (Kᵀ * R)) * CFC.sqrt Mfor := by
          simp only [R, Matrix.mul_assoc, hM.invSqrt_mul_sqrt, Matrix.mul_one]
    _ = (Kᵀ * R) * CFC.sqrt Mfor := by rw [htr]
    _ = Kᵀ := by simp only [R, Matrix.mul_assoc, hM.invSqrt_mul_sqrt, Matrix.mul_one]

/-- Symmetry of `projectedMobility Mfor K` when `Mfor` is positive definite. -/
theorem isSymm_projectedMobility {Mfor : Matrix m m ℝ} (hM : Mfor.PosDef) (K : Matrix m k ℝ) :
    (projectedMobility Mfor K).IsSymm := by
  rw [Matrix.IsSymm, projectedMobility_def, transpose_mul, transpose_mul, transpose_transpose,
    (isSymm_schur_pinv hM K).eq]
  simp only [Matrix.mul_assoc]

/-- Positive semidefiniteness of `projectedMobility Mfor K` when `Mfor` is positive definite. -/
theorem posSemidef_projectedMobility {Mfor : Matrix m m ℝ} (hM : Mfor.PosDef) (K : Matrix m k ℝ) :
    (projectedMobility Mfor K).PosSemidef := by
  rw [projectedMobility_def, ← conjTranspose_eq_transpose_of_trivial]
  exact (posSemidef_schur_pinv hM K).mul_mul_conjTranspose_same K

/-- Kinematic reproduction identity `projectedMobility Mfor K * Mfor⁻¹ * K = K` for `Mfor.PosDef`.
-/
theorem projectedMobility_mul_inv_mul_left {Mfor : Matrix m m ℝ} (hM : Mfor.PosDef)
    (K : Matrix m k ℝ) : projectedMobility Mfor K * Mfor⁻¹ * K = K := by
  let A := Kᵀ * Mfor⁻¹ * K
  calc projectedMobility Mfor K * Mfor⁻¹ * K
      = Kᵀᵀ * (A.pinvᵀ * Aᵀ) := by
          rw [transpose_transpose, isSymm_schur hM K, (isSymm_schur_pinv hM K).eq,
            projectedMobility_def]
          simp only [Matrix.mul_assoc]
    _ = (A * A.pinv * Kᵀ)ᵀ := by rw [← transpose_mul, ← transpose_mul]
    _ = K := by rw [schur_mul_pinv_mul_transpose hM K, transpose_transpose]

/-- Dual kinematic reproduction identity `Kᵀ * Mfor⁻¹ * projectedMobility Mfor K = Kᵀ` for
`Mfor.PosDef`. -/
theorem transpose_mul_inv_mul_projectedMobility {Mfor : Matrix m m ℝ} (hM : Mfor.PosDef)
    (K : Matrix m k ℝ) : Kᵀ * Mfor⁻¹ * projectedMobility Mfor K = Kᵀ := by
  calc Kᵀ * Mfor⁻¹ * projectedMobility Mfor K
      = (Kᵀ * Mfor⁻¹ * K) * (Kᵀ * Mfor⁻¹ * K).pinv * Kᵀ := by
          rw [projectedMobility_def]; simp only [Matrix.mul_assoc]
    _ = Kᵀ := schur_mul_pinv_mul_transpose hM K

/-- Generalized idempotence `projectedMobility Mfor K * Mfor⁻¹ * projectedMobility Mfor K =
projectedMobility Mfor K`. -/
theorem projectedMobility_mul_inv_mul_self (Mfor : Matrix m m ℝ) (K : Matrix m k ℝ) :
    projectedMobility Mfor K * Mfor⁻¹ * projectedMobility Mfor K = projectedMobility Mfor K := by
  calc projectedMobility Mfor K * Mfor⁻¹ * projectedMobility Mfor K
      = K * ((Kᵀ * Mfor⁻¹ * K).pinv * (Kᵀ * Mfor⁻¹ * K) * (Kᵀ * Mfor⁻¹ * K).pinv) * Kᵀ := by
          rw [projectedMobility_def]; simp only [Matrix.mul_assoc]
    _ = projectedMobility Mfor K := by rw [pinv_mul_self_mul_pinv, projectedMobility_def]

/-- Nullspace characterization: for `Mfor.PosDef`,
`projectedMobility Mfor K *ᵥ F = 0 ↔ Kᵀ *ᵥ F = 0`. -/
theorem projectedMobility_mulVec_eq_zero_iff {Mfor : Matrix m m ℝ} (hM : Mfor.PosDef)
    (K : Matrix m k ℝ) (F : m → ℝ) :
    projectedMobility Mfor K *ᵥ F = 0 ↔ Kᵀ *ᵥ F = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [projectedMobility_def, ← mulVec_mulVec, h, mulVec_zero]⟩
  calc Kᵀ *ᵥ F
      = (Kᵀ * Mfor⁻¹ * projectedMobility Mfor K) *ᵥ F := by
          rw [transpose_mul_inv_mul_projectedMobility hM K]
    _ = (Kᵀ * Mfor⁻¹) *ᵥ (projectedMobility Mfor K *ᵥ F) := by rw [← mulVec_mulVec]
    _ = 0 := by rw [h, mulVec_zero]

private lemma exists_and_unique_isSaddlePointSolution_general {Mfor : Matrix m m ℝ}
    (hM : Mfor.PosDef) (K : Matrix m k ℝ) (rhs : m → ℝ) :
    let α₀ := (Kᵀ * Mfor⁻¹ * K).pinv *ᵥ (Kᵀ *ᵥ (Mfor⁻¹ *ᵥ rhs))
    let Λ₀ := Mfor⁻¹ *ᵥ (projectedMobility Mfor K *ᵥ (Mfor⁻¹ *ᵥ rhs) - rhs)
    IsSaddlePointSolution Mfor K rhs Λ₀ α₀ ∧
      (∀ β : k → ℝ, K *ᵥ β = 0 → α₀ ⬝ᵥ β = 0) ∧
      ∀ Λ α, IsSaddlePointSolution Mfor K rhs Λ α →
        K *ᵥ α = projectedMobility Mfor K *ᵥ (Mfor⁻¹ *ᵥ rhs) ∧
          Λ = Mfor⁻¹ *ᵥ (projectedMobility Mfor K *ᵥ (Mfor⁻¹ *ᵥ rhs) - rhs) := by
  intro α₀ Λ₀
  have hdet : IsUnit Mfor.det := (isUnit_iff_isUnit_det Mfor).mp hM.isUnit
  have hmul_inv : Mfor * Mfor⁻¹ = 1 := Mfor.mul_nonsing_inv hdet
  have hinv_mul : Mfor⁻¹ * Mfor = 1 := Mfor.nonsing_inv_mul hdet
  have hKα₀ : K *ᵥ α₀ = projectedMobility Mfor K *ᵥ (Mfor⁻¹ *ᵥ rhs) := by
    simp only [α₀, projectedMobility_def, mulVec_mulVec, Matrix.mul_assoc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [Λ₀]; rw [hKα₀, mulVec_mulVec, hmul_inv, one_mulVec, neg_sub, sub_add_cancel]
  · calc Kᵀ *ᵥ Λ₀
        = Kᵀ *ᵥ (Mfor⁻¹ *ᵥ (projectedMobility Mfor K *ᵥ (Mfor⁻¹ *ᵥ rhs))) -
            Kᵀ *ᵥ (Mfor⁻¹ *ᵥ rhs) := by simp only [Λ₀, mulVec_sub]
      _ = (Kᵀ * Mfor⁻¹ * projectedMobility Mfor K) *ᵥ (Mfor⁻¹ *ᵥ rhs) -
            Kᵀ *ᵥ (Mfor⁻¹ *ᵥ rhs) := by simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = Kᵀ *ᵥ (Mfor⁻¹ *ᵥ rhs) - Kᵀ *ᵥ (Mfor⁻¹ *ᵥ rhs) := by
            rw [transpose_mul_inv_mul_projectedMobility hM K]
      _ = 0 := sub_self _
  · intro β hβ
    let A := Kᵀ * Mfor⁻¹ * K
    have hAβ : A *ᵥ β = 0 := by
      change (Kᵀ * Mfor⁻¹ * K) *ᵥ β = 0; rw [← mulVec_mulVec, hβ, mulVec_zero]
    have hα₀_proj : α₀ = (A.pinv * A) *ᵥ α₀ := by
      calc α₀
          = (A.pinv * A * A.pinv) *ᵥ (Kᵀ *ᵥ (Mfor⁻¹ *ᵥ rhs)) := by
              change A.pinv *ᵥ _ = _; rw [pinv_mul_self_mul_pinv]
        _ = (A.pinv * A) *ᵥ α₀ := by rw [← mulVec_mulVec]
    have hPA_symm : (A.pinv * A)ᵀ = A.pinv * A := by
      rw [← conjTranspose_eq_transpose_of_trivial, (isHermitian_pinv_mul A).eq]
    rw [hα₀_proj, ← vecMul_transpose, hPA_symm, ← dotProduct_mulVec, ← mulVec_mulVec, hAβ,
      mulVec_zero, dotProduct_zero]
  · rintro Λ α ⟨h1, h2⟩
    have hMΛ : Mfor *ᵥ Λ = K *ᵥ α - rhs := by
      ext i; have hi := congrFun h1 i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at hi ⊢; linarith
    have hΛ : Λ = Mfor⁻¹ *ᵥ (K *ᵥ α - rhs) := by
      calc Λ = (Mfor⁻¹ * Mfor) *ᵥ Λ := by rw [hinv_mul, one_mulVec]
        _ = Mfor⁻¹ *ᵥ (Mfor *ᵥ Λ) := by rw [mulVec_mulVec]
        _ = Mfor⁻¹ *ᵥ (K *ᵥ α - rhs) := by rw [hMΛ]
    have hschur : (Kᵀ * Mfor⁻¹ * K) *ᵥ α = Kᵀ *ᵥ (Mfor⁻¹ *ᵥ rhs) := by
      have h0 : Kᵀ *ᵥ (Mfor⁻¹ *ᵥ (K *ᵥ α - rhs)) = 0 := hΛ ▸ h2
      rw [mulVec_sub, mulVec_sub, sub_eq_zero] at h0
      simpa only [mulVec_mulVec, Matrix.mul_assoc] using h0
    have hKα : K *ᵥ α = projectedMobility Mfor K *ᵥ (Mfor⁻¹ *ᵥ rhs) := by
      calc K *ᵥ α
          = (projectedMobility Mfor K * Mfor⁻¹ * K) *ᵥ α := by
              rw [projectedMobility_mul_inv_mul_left hM K]
        _ = (K * (Kᵀ * Mfor⁻¹ * K).pinv) *ᵥ ((Kᵀ * Mfor⁻¹ * K) *ᵥ α) := by
              rw [projectedMobility_def]; simp only [mulVec_mulVec, Matrix.mul_assoc]
        _ = (K * (Kᵀ * Mfor⁻¹ * K).pinv) *ᵥ (Kᵀ *ᵥ (Mfor⁻¹ *ᵥ rhs)) := by rw [hschur]
        _ = projectedMobility Mfor K *ᵥ (Mfor⁻¹ *ᵥ rhs) := by
              rw [projectedMobility_def]; simp only [mulVec_mulVec, Matrix.mul_assoc]
    exact ⟨hKα, by rw [hΛ, hKα]⟩

private lemma inv_mulVec_of_posDef {Mfor : Matrix m m ℝ} (hM : Mfor.PosDef) (F : m → ℝ) :
    Mfor⁻¹ *ᵥ (Mfor *ᵥ F) = F := by
  rw [mulVec_mulVec, Mfor.nonsing_inv_mul ((isUnit_iff_isUnit_det Mfor).mp hM.isUnit), one_mulVec]

/-- Canonical minimum-norm solution `α = (Kᵀ * Mfor⁻¹ * K).pinv *ᵥ (Kᵀ *ᵥ F)` (orthogonal to
`ker K`) and `Λ = Mfor⁻¹ *ᵥ (projectedMobility Mfor K *ᵥ F) - F` for right hand side `Mfor *ᵥ F`. -/
theorem isSaddlePointSolution_canonical_of_posDef {Mfor : Matrix m m ℝ} (hM : Mfor.PosDef)
    (K : Matrix m k ℝ) (F : m → ℝ) :
    let α₀ := (Kᵀ * Mfor⁻¹ * K).pinv *ᵥ (Kᵀ *ᵥ F)
    let Λ₀ := Mfor⁻¹ *ᵥ (projectedMobility Mfor K *ᵥ F) - F
    IsSaddlePointSolution Mfor K (Mfor *ᵥ F) Λ₀ α₀ ∧
      ∀ β : k → ℝ, K *ᵥ β = 0 → α₀ ⬝ᵥ β = 0 := by
  intro α₀ Λ₀
  obtain ⟨hsol, horth, _⟩ := exists_and_unique_isSaddlePointSolution_general hM K (Mfor *ᵥ F)
  have hΛ : Mfor⁻¹ *ᵥ (projectedMobility Mfor K *ᵥ (Mfor⁻¹ *ᵥ (Mfor *ᵥ F)) - Mfor *ᵥ F) = Λ₀ := by
    rw [inv_mulVec_of_posDef hM F, mulVec_sub, inv_mulVec_of_posDef hM F]
  have hα : (Kᵀ * Mfor⁻¹ * K).pinv *ᵥ (Kᵀ *ᵥ (Mfor⁻¹ *ᵥ (Mfor *ᵥ F))) = α₀ := by
    rw [inv_mulVec_of_posDef hM F]
  exact ⟨hΛ ▸ hα ▸ hsol, hα ▸ horth⟩

/-- **Unique constrained velocity theorem.**
For `Mfor.PosDef` and `F : m → ℝ`, every solution `(Λ, α)` of
`IsSaddlePointSolution Mfor K (Mfor *ᵥ F) Λ α` satisfies `K *ᵥ α = projectedMobility Mfor K *ᵥ F`.
-/
theorem IsSaddlePointSolution.velocity_eq_projectedMobility {Mfor : Matrix m m ℝ}
    (hM : Mfor.PosDef) {K : Matrix m k ℝ} {F Λ : m → ℝ} {α : k → ℝ}
    (hsol : IsSaddlePointSolution Mfor K (Mfor *ᵥ F) Λ α) :
    K *ᵥ α = projectedMobility Mfor K *ᵥ F := by
  have h := (exists_and_unique_isSaddlePointSolution_general hM K (Mfor *ᵥ F)).2.2 Λ α hsol
  rw [inv_mulVec_of_posDef hM F] at h; exact h.1

/-- **Unique constraint force theorem.**
For `Mfor.PosDef` and `F : m → ℝ`, every solution `(Λ, α)` of
`IsSaddlePointSolution Mfor K (Mfor *ᵥ F) Λ α` satisfies
`Λ = Mfor⁻¹ *ᵥ (projectedMobility Mfor K *ᵥ F) - F`. -/
theorem IsSaddlePointSolution.constraintForce_eq {Mfor : Matrix m m ℝ} (hM : Mfor.PosDef)
    {K : Matrix m k ℝ} {F Λ : m → ℝ} {α : k → ℝ}
    (hsol : IsSaddlePointSolution Mfor K (Mfor *ᵥ F) Λ α) :
    Λ = Mfor⁻¹ *ᵥ (projectedMobility Mfor K *ᵥ F) - F := by
  have h := (exists_and_unique_isSaddlePointSolution_general hM K (Mfor *ᵥ F)).2.2 Λ α hsol
  rw [h.2, inv_mulVec_of_posDef hM F, mulVec_sub, inv_mulVec_of_posDef hM F]

/-- Free-filament deterministic velocity (`Fext = 0`):
`K *ᵥ α = -(projectedMobility Mfor K *ᵥ (Lmat *ᵥ X))`. -/
theorem IsSaddlePointSolution.velocity_eq_neg_projectedMobility_bending {Mfor Lmat : Matrix m m ℝ}
    (hM : Mfor.PosDef) {K : Matrix m k ℝ} {X Λ : m → ℝ} {α : k → ℝ}
    (hsol : IsSaddlePointSolution Mfor K (Mfor *ᵥ (-(Lmat *ᵥ X))) Λ α) :
    K *ᵥ α = -(projectedMobility Mfor K *ᵥ (Lmat *ᵥ X)) := by
  rw [hsol.velocity_eq_projectedMobility hM, mulVec_neg]

end DecidableM

/-- Existence of a solution `(Λ, α)` to `IsSaddlePointSolution Mfor K (Mfor *ᵥ F) Λ α` for every
force vector `F : m → ℝ` when `Mfor` is positive definite. -/
theorem exists_isSaddlePointSolution_mulVec {Mfor : Matrix m m ℝ} (hM : Mfor.PosDef)
    (K : Matrix m k ℝ) (F : m → ℝ) : ∃ Λ α, IsSaddlePointSolution Mfor K (Mfor *ᵥ F) Λ α := by
  classical exact ⟨_, _, (isSaddlePointSolution_canonical_of_posDef hM K F).1⟩

end SaddlePointSystem

/-! ### 5. Langevin Drift, Gibbs--Boltzmann Weight, and Single-Solve Brownian Fluctuations -/

/-- Divergence $(\partial_{\mathbf{X}} \cdot \mathbf{A})_j = \sum_k \frac{\partial A_{jk}}
{\partial X_k}$ of a state-dependent matrix field `A : EuclideanSpace ℝ n → Matrix n n ℝ`. -/
def matrixDivergence {n : Type*} [Fintype n] [DecidableEq n]
    (A : EuclideanSpace ℝ n → Matrix n n ℝ) (x : EuclideanSpace ℝ n) : n → ℝ :=
  fun j ↦ ∑ k : n, fderiv ℝ (fun y ↦ A y j k) x (EuclideanSpace.single k 1)
/-- Definitional unfolding of `matrixDivergence`. -/
theorem matrixDivergence_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : EuclideanSpace ℝ n → Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    matrixDivergence A x =
      fun j ↦ ∑ k : n, fderiv ℝ (fun y ↦ A y j k) x (EuclideanSpace.single k 1) := by rfl
/-- Coordinate formula for `matrixDivergence`. -/
@[simp, grind =] theorem matrixDivergence_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A : EuclideanSpace ℝ n → Matrix n n ℝ) (x : EuclideanSpace ℝ n) (j : n) :
    matrixDivergence A x j =
      ∑ k : n, fderiv ℝ (fun y ↦ A y j k) x (EuclideanSpace.single k 1) := by rfl
/-- The divergence of a constant matrix field vanishes identically. -/
@[simp] theorem matrixDivergence_const {n : Type*} [Fintype n] [DecidableEq n]
    (A₀ : Matrix n n ℝ) (x : EuclideanSpace ℝ n) : matrixDivergence (fun _ ↦ A₀) x = 0 := by
  ext j; simp [matrixDivergence_apply]

private lemma fderiv_const_mul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : E → ℝ) (x : E) : fderiv ℝ (fun y ↦ c * f y) x = c • fderiv ℝ f x := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hf : DifferentiableAt ℝ f x
    · exact (hf.hasFDerivAt.const_mul c).fderiv
    · have hcf : ¬ DifferentiableAt ℝ (fun y ↦ c * f y) x := fun h ↦ hf <| by
        simpa [inv_mul_cancel_left₀ hc] using h.const_mul c⁻¹
      rw [fderiv_zero_of_not_differentiableAt hcf, fderiv_zero_of_not_differentiableAt hf,
        smul_zero]

/-- Scalar-multiplication homogeneity of `matrixDivergence`. -/
theorem matrixDivergence_smul {n : Type*} [Fintype n] [DecidableEq n] (c : ℝ)
    (A : EuclideanSpace ℝ n → Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    matrixDivergence (fun y ↦ c • A y) x = c • matrixDivergence A x := by
  ext j
  simp only [matrixDivergence_apply, Matrix.smul_apply, smul_eq_mul, fderiv_const_mul_eq,
    FunLike.coe_smul, Pi.smul_apply, Finset.mul_sum]

/-- Additivity of `matrixDivergence` for matrix fields differentiable entrywise at `x`. -/
theorem matrixDivergence_add {n : Type*} [Fintype n] [DecidableEq n]
    {A B : EuclideanSpace ℝ n → Matrix n n ℝ} {x : EuclideanSpace ℝ n}
    (hA : ∀ j k, DifferentiableAt ℝ (fun y ↦ A y j k) x)
    (hB : ∀ j k, DifferentiableAt ℝ (fun y ↦ B y j k) x) :
    matrixDivergence (fun y ↦ A y + B y) x = matrixDivergence A x + matrixDivergence B x := by
  ext j
  simp only [matrixDivergence_apply, Matrix.add_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change fderiv ℝ ((fun y ↦ A y j k) + (fun y ↦ B y j k)) x (EuclideanSpace.single k 1) = _
  rw [fderiv_add (hA j k) (hB j k), FunLike.coe_add, Pi.add_apply]

/-- Overdamped Itô Langevin drift $-\widehat{\mathbf{N}}(\mathbf{X})\mathbf{L}\mathbf{X} +
k_B T (\partial_{\mathbf{X}} \cdot \widehat{\mathbf{N}})(\mathbf{X})$. -/
def langevinItoDrift {n : Type*} [Fintype n] [DecidableEq n] (kBT : ℝ)
    (Nhat : EuclideanSpace ℝ n → Matrix n n ℝ) (Lmat : Matrix n n ℝ)
    (x : EuclideanSpace ℝ n) : n → ℝ :=
  -(Nhat x *ᵥ (Lmat *ᵥ x.ofLp)) + kBT • matrixDivergence Nhat x
/-- Definitional unfolding of `langevinItoDrift`. -/
theorem langevinItoDrift_def {n : Type*} [Fintype n] [DecidableEq n] (kBT : ℝ)
    (Nhat : EuclideanSpace ℝ n → Matrix n n ℝ) (Lmat : Matrix n n ℝ)
    (x : EuclideanSpace ℝ n) :
    langevinItoDrift kBT Nhat Lmat x =
      -(Nhat x *ᵥ (Lmat *ᵥ x.ofLp)) + kBT • matrixDivergence Nhat x := by rfl
/-- Coordinate evaluation of `langevinItoDrift`. -/
@[simp, grind =] theorem langevinItoDrift_apply {n : Type*} [Fintype n] [DecidableEq n] (kBT : ℝ)
    (Nhat : EuclideanSpace ℝ n → Matrix n n ℝ) (Lmat : Matrix n n ℝ)
    (x : EuclideanSpace ℝ n) (j : n) :
    langevinItoDrift kBT Nhat Lmat x j =
      -(Nhat x *ᵥ (Lmat *ᵥ x.ofLp)) j + kBT * matrixDivergence Nhat x j := by rfl
/-- At zero thermal energy (`kBT = 0`), `langevinItoDrift` reduces to the deterministic constrained
bending velocity. -/
@[simp, grind =] theorem langevinItoDrift_zero_temp {n : Type*} [Fintype n] [DecidableEq n]
    (Nhat : EuclideanSpace ℝ n → Matrix n n ℝ) (Lmat : Matrix n n ℝ)
    (x : EuclideanSpace ℝ n) : langevinItoDrift 0 Nhat Lmat x = -(Nhat x *ᵥ (Lmat *ᵥ x.ofLp)) := by
  simp [langevinItoDrift_def]
/-- For a constant mobility `N₀`, the thermal divergence drift vanishes. -/
@[simp] theorem langevinItoDrift_const_mobility {n : Type*} [Fintype n] [DecidableEq n] (kBT : ℝ)
    (N₀ Lmat : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    langevinItoDrift kBT (fun _ ↦ N₀) Lmat x = -(N₀ *ᵥ (Lmat *ᵥ x.ofLp)) := by
  simp [langevinItoDrift_def]

/-- Unnormalized equilibrium Gibbs--Boltzmann weight
$\exp\bigl(-\mathcal{E}^{(\kappa)}(\boldsymbol{\mathcal{X}}(\boldsymbol{\tau},
\mathbf{X}_{\mathrm{MP}})) / (k_B T)\bigr)$ on constrained tangent configurations. -/
def gibbsBoltzmannFactor {N : ℕ} (kBT : ℝ)
    (Lmat : Matrix (Fin (N + 1) × Fin 3) (Fin (N + 1) × Fin 3) ℝ)
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (Xmp : Fin 3 → ℝ) (τ : Fin N → Fin 3 → ℝ) : ℝ :=
  Real.exp (-discreteBendingEnergy Lmat (𝒳 *ᵥ Sum.elim (fun p ↦ τ p.1 p.2) Xmp) / kBT)
/-- Definitional unfolding of `gibbsBoltzmannFactor`. -/
theorem gibbsBoltzmannFactor_def {N : ℕ} (kBT : ℝ)
    (Lmat : Matrix (Fin (N + 1) × Fin 3) (Fin (N + 1) × Fin 3) ℝ)
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (Xmp : Fin 3 → ℝ) (τ : Fin N → Fin 3 → ℝ) :
    gibbsBoltzmannFactor kBT Lmat 𝒳 Xmp τ =
      Real.exp (-discreteBendingEnergy Lmat (𝒳 *ᵥ Sum.elim (fun p ↦ τ p.1 p.2) Xmp) / kBT) := by rfl

/-- Strict positivity of `gibbsBoltzmannFactor`. -/
theorem gibbsBoltzmannFactor_pos {N : ℕ} (kBT : ℝ)
    (Lmat : Matrix (Fin (N + 1) × Fin 3) (Fin (N + 1) × Fin 3) ℝ)
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (Xmp : Fin 3 → ℝ) (τ : Fin N → Fin 3 → ℝ) :
    0 < gibbsBoltzmannFactor kBT Lmat 𝒳 Xmp τ := Real.exp_pos _

/-- Upper bound `gibbsBoltzmannFactor ≤ 1` when `0 < kBT` and `Lmat.PosSemidef`. -/
theorem gibbsBoltzmannFactor_le_one {N : ℕ} {kBT : ℝ} (hkBT : 0 < kBT)
    {Lmat : Matrix (Fin (N + 1) × Fin 3) (Fin (N + 1) × Fin 3) ℝ} (hL : Lmat.PosSemidef)
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (Xmp : Fin 3 → ℝ) (τ : Fin N → Fin 3 → ℝ) :
    gibbsBoltzmannFactor kBT Lmat 𝒳 Xmp τ ≤ 1 := by
  rw [gibbsBoltzmannFactor_def, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (discreteBendingEnergy_nonneg hL _)) hkBT.le

/-- Characterization `gibbsBoltzmannFactor = 1 ↔ Lmat *ᵥ X = 0` for `0 < kBT` and
`Lmat.PosSemidef`. -/
theorem gibbsBoltzmannFactor_eq_one_iff {N : ℕ} {kBT : ℝ} (hkBT : 0 < kBT)
    {Lmat : Matrix (Fin (N + 1) × Fin 3) (Fin (N + 1) × Fin 3) ℝ} (hL : Lmat.PosSemidef)
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (Xmp : Fin 3 → ℝ) (τ : Fin N → Fin 3 → ℝ) :
    gibbsBoltzmannFactor kBT Lmat 𝒳 Xmp τ = 1 ↔
      Lmat *ᵥ (𝒳 *ᵥ Sum.elim (fun p ↦ τ p.1 p.2) Xmp) = 0 := by
  rw [gibbsBoltzmannFactor_def, Real.exp_eq_one_iff, div_eq_zero_iff, or_iff_left hkBT.ne',
    neg_eq_zero, discreteBendingEnergy_def, mul_eq_zero, or_iff_right (by norm_num)]
  simpa only [star_trivial] using hL.dotProduct_mulVec_zero_iff

/-- Midpoint translation invariance of `gibbsBoltzmannFactor` whenever `(D ^ 2) *ᵥ (𝒳 *ᵥ (0 ⊕ᵥ c))
= 0`. -/
theorem gibbsBoltzmannFactor_midpoint_shift {N : ℕ} (kBT κ : ℝ)
    (D Wt : Matrix (Fin (N + 1) × Fin 3) (Fin (N + 1) × Fin 3) ℝ)
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (Xmp c : Fin 3 → ℝ) (τ : Fin N → Fin 3 → ℝ)
    (hshift : (D ^ 2) *ᵥ (𝒳 *ᵥ Sum.elim (0 : Fin N × Fin 3 → ℝ) c) = 0) :
    gibbsBoltzmannFactor kBT (bendingStiffnessMatrix κ D Wt) 𝒳 (Xmp + c) τ =
      gibbsBoltzmannFactor kBT (bendingStiffnessMatrix κ D Wt) 𝒳 Xmp τ := by
  have hsum : Sum.elim (fun p : Fin N × Fin 3 ↦ τ p.1 p.2) (Xmp + c) =
      Sum.elim (fun p : Fin N × Fin 3 ↦ τ p.1 p.2) Xmp +
        Sum.elim (0 : Fin N × Fin 3 → ℝ) c := by ext (p | i) <;> simp
  rw [gibbsBoltzmannFactor_def, gibbsBoltzmannFactor_def,
    discreteBendingEnergy_bendingStiffnessMatrix, discreteBendingEnergy_bendingStiffnessMatrix,
    hsum, mulVec_add, mulVec_add, hshift, add_zero]

section BrownianSaddlePoint

variable {m k q : Type*} [Fintype m] [Fintype k]

/-- **(a) Existence of the Brownian saddle-point solution.**
For positive-definite `Mfor`, any noise factor `S : Matrix m q ℝ`, and any `η : q → ℝ`, the
saddle-point system `IsSaddlePointSolution Mfor K (S *ᵥ η) Λ α` admits a solution `(Λ, α)`. -/
theorem exists_isSaddlePointSolution_brownian [Fintype q] {Mfor : Matrix m m ℝ} (hM : Mfor.PosDef)
    (K : Matrix m k ℝ) (S : Matrix m q ℝ) (η : q → ℝ) :
    ∃ Λ α, IsSaddlePointSolution Mfor K (S *ᵥ η) Λ α := by
  classical exact ⟨_, _, (exists_and_unique_isSaddlePointSolution_general hM K (S *ᵥ η)).1⟩

section DecidableBrownian

variable [DecidableEq m]

/-- Projected Brownian noise factor
$\widehat{\mathbf{N}}^{1/2} = \widehat{\mathbf{N}}\widetilde{\mathbf{M}}^{-1}\mathbf{S}$. -/
def brownianProjectedFactor (Mfor : Matrix m m ℝ) (K : Matrix m k ℝ) (S : Matrix m q ℝ) :
    Matrix m q ℝ := projectedMobility Mfor K * Mfor⁻¹ * S
/-- Definitional unfolding of `brownianProjectedFactor`. -/
theorem brownianProjectedFactor_def (Mfor : Matrix m m ℝ) (K : Matrix m k ℝ) (S : Matrix m q ℝ) :
    brownianProjectedFactor Mfor K S = projectedMobility Mfor K * Mfor⁻¹ * S := by rfl

/-- **(b) Single-resistance-solve Brownian velocity identity.**
Every solution `(Λ, α)` of `IsSaddlePointSolution Mfor K (S *ᵥ η) Λ α` satisfies
`K *ᵥ α = (projectedMobility Mfor K * Mfor⁻¹ * S) *ᵥ η`. -/
theorem IsSaddlePointSolution.velocity_eq_brownian [Fintype q] {Mfor : Matrix m m ℝ}
    (hM : Mfor.PosDef) {K : Matrix m k ℝ} {S : Matrix m q ℝ} {η : q → ℝ} {Λ : m → ℝ} {α : k → ℝ}
    (hsol : IsSaddlePointSolution Mfor K (S *ᵥ η) Λ α) :
    K *ᵥ α = (projectedMobility Mfor K * Mfor⁻¹ * S) *ᵥ η := by
  rw [(exists_and_unique_isSaddlePointSolution_general hM K (S *ᵥ η)).2.2 Λ α hsol |>.1,
    mulVec_mulVec, mulVec_mulVec]

/-- Uniqueness of the Brownian constraint force `Λ` in
`IsSaddlePointSolution Mfor K (S *ᵥ η) Λ α`. -/
theorem IsSaddlePointSolution.constraintForce_eq_brownian [Fintype q] {Mfor : Matrix m m ℝ}
    (hM : Mfor.PosDef) {K : Matrix m k ℝ} {S : Matrix m q ℝ} {η : q → ℝ} {Λ : m → ℝ} {α : k → ℝ}
    (hsol : IsSaddlePointSolution Mfor K (S *ᵥ η) Λ α) :
    Λ = Mfor⁻¹ *ᵥ ((projectedMobility Mfor K * Mfor⁻¹ * S) *ᵥ η - S *ᵥ η) := by
  rw [(exists_and_unique_isSaddlePointSolution_general hM K (S *ᵥ η)).2.2 Λ α hsol |>.2,
    mulVec_mulVec, mulVec_mulVec]

/-- **(c) Fluctuation--dissipation covariance identity for the single-solve Brownian factor.**
Whenever `Mfor` is positive definite and `S * Sᵀ = Mfor`, the factor
`Nhalf = projectedMobility Mfor K * Mfor⁻¹ * S` satisfies
`Nhalf * Nhalfᵀ = projectedMobility Mfor K` via `(A.pinv * A * A.pinv) = A.pinv` for
`A = Kᵀ * Mfor⁻¹ * K`. -/
theorem projectedMobility_mul_inv_mul_noise_transpose [Fintype q] {Mfor : Matrix m m ℝ}
    (hM : Mfor.PosDef) (K : Matrix m k ℝ) {S : Matrix m q ℝ} (hS : S * Sᵀ = Mfor) :
    let Nhalf := projectedMobility Mfor K * Mfor⁻¹ * S
    Nhalf * Nhalfᵀ = projectedMobility Mfor K := by
  intro Nhalf
  have hdet : IsUnit Mfor.det := (isUnit_iff_isUnit_det Mfor).mp hM.isUnit
  have hinv_symm : (Mfor⁻¹)ᵀ = Mfor⁻¹ := isSymm_inv_of_posDef hM
  have hN_symm : (projectedMobility Mfor K)ᵀ = projectedMobility Mfor K :=
    (isSymm_projectedMobility hM K).eq
  calc Nhalf * Nhalfᵀ
      = projectedMobility Mfor K * Mfor⁻¹ * (S * Sᵀ) * Mfor⁻¹ * projectedMobility Mfor K := by
          simp only [Nhalf, transpose_mul, hinv_symm, hN_symm, Matrix.mul_assoc]
    _ = projectedMobility Mfor K * (Mfor⁻¹ * Mfor) * Mfor⁻¹ * projectedMobility Mfor K := by
          rw [hS]; simp only [Matrix.mul_assoc]
    _ = projectedMobility Mfor K * Mfor⁻¹ * projectedMobility Mfor K := by
          rw [Mfor.nonsing_inv_mul hdet, mul_one]
    _ = projectedMobility Mfor K := projectedMobility_mul_inv_mul_self Mfor K

/-- Fluctuation--dissipation identity in terms of `brownianProjectedFactor`. -/
@[simp] theorem brownianProjectedFactor_mul_transpose [Fintype q] {Mfor : Matrix m m ℝ}
    (hM : Mfor.PosDef) (K : Matrix m k ℝ) {S : Matrix m q ℝ} (hS : S * Sᵀ = Mfor) :
    brownianProjectedFactor Mfor K S * (brownianProjectedFactor Mfor K S)ᵀ =
      projectedMobility Mfor K := projectedMobility_mul_inv_mul_noise_transpose hM K hS

/-- Symmetric square-root specialization (`S = CFC.sqrt Mfor`): `brownianProjectedFactor Mfor K
(CFC.sqrt Mfor)` simplifies to `projectedMobility Mfor K * hM.invSqrt`. -/
theorem brownianProjectedFactor_cfcSqrt_eq_mul_invSqrt {Mfor : Matrix m m ℝ} (hM : Mfor.PosDef)
    (K : Matrix m k ℝ) :
    brownianProjectedFactor Mfor K (CFC.sqrt Mfor) = projectedMobility Mfor K * hM.invSqrt := by
  rw [brownianProjectedFactor_def, ← hM.invSqrt_mul_invSqrt]
  calc projectedMobility Mfor K * (hM.invSqrt * hM.invSqrt) * CFC.sqrt Mfor
      = projectedMobility Mfor K * hM.invSqrt * (hM.invSqrt * CFC.sqrt Mfor) := by
          simp only [Matrix.mul_assoc]
    _ = projectedMobility Mfor K * hM.invSqrt := by rw [hM.invSqrt_mul_sqrt, mul_one]

/-- Symmetric square-root fluctuation--dissipation corollary: for `S = CFC.sqrt Mfor`,
`Nhalf = projectedMobility Mfor K * hM.invSqrt` satisfies
`Nhalf * Nhalfᵀ = projectedMobility Mfor K` and every saddle-point solution for
`CFC.sqrt Mfor *ᵥ η` satisfies `K *ᵥ α = Nhalf *ᵥ η`. -/
theorem projectedMobility_mul_invSqrt_mul_transpose {Mfor : Matrix m m ℝ} (hM : Mfor.PosDef)
    (K : Matrix m k ℝ) :
    (projectedMobility Mfor K * hM.invSqrt) * (projectedMobility Mfor K * hM.invSqrt)ᵀ =
      projectedMobility Mfor K ∧
      ∀ η : m → ℝ, (∃ Λ α, IsSaddlePointSolution Mfor K (CFC.sqrt Mfor *ᵥ η) Λ α) ∧
        ∀ Λ α, IsSaddlePointSolution Mfor K (CFC.sqrt Mfor *ᵥ η) Λ α →
          K *ᵥ α = (projectedMobility Mfor K * hM.invSqrt) *ᵥ η := by
  have hS : CFC.sqrt Mfor * (CFC.sqrt Mfor)ᵀ = Mfor := hM.posSemidef.sqrt_mul_transpose_sqrt
  have hNhalf : projectedMobility Mfor K * Mfor⁻¹ * CFC.sqrt Mfor =
      projectedMobility Mfor K * hM.invSqrt := by
    rw [← brownianProjectedFactor_def, brownianProjectedFactor_cfcSqrt_eq_mul_invSqrt hM K]
  refine ⟨hNhalf ▸ projectedMobility_mul_inv_mul_noise_transpose hM K hS,
    fun η ↦ ⟨exists_isSaddlePointSolution_brownian hM K (CFC.sqrt Mfor) η, fun Λ α hsol ↦ ?_⟩⟩
  rw [← hNhalf]; exact hsol.velocity_eq_brownian hM

end DecidableBrownian
end BrownianSaddlePoint
end Papers.arxiv_2408_15913
