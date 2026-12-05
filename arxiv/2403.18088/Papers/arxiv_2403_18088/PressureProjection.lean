module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syver Døving Agdestein, Benjamin Sanderse,
   "Discretize first, filter next: learning divergence-consistent closure models for large-eddy
   simulation", arXiv:2403.18088, https://arxiv.org/abs/2403.18088, DOI:
   https://doi.org/10.1016/j.jcp.2024.113577. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2403_18088.StaggeredGrid
public import Papers.arxiv_2403_18088.WrayRungeKutta

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Pressure Poisson Equation, Saddle-Point Solver, and Chorin Projection

This module formalizes the discrete pressure projection framework of Syver Døving Agdestein and
Benjamin Sanderse, *Discretize first, filter next: learning divergence-consistent closure models
for large-eddy simulation* (`arXiv:2403.18088v2`), covering the scaled discrete pressure Laplace
operator $L = \Omega_p D G$, the bordered zero-mean saddle-point pseudo-inverse $L^\dagger$, the
Chorin projection $P = I - G L^\dagger \Omega_p D$, the equivalence between the constrained
differential-algebraic semi-discrete Navier–Stokes system and the pressure-free ODE formulation
$\mathrm{d}u/\mathrm{d}t = P F(u)$, and the zero-splitting-error predictor–Poisson–corrector
explicit Runge–Kutta time integration.

## Main declarations

- **Discrete Laplace operator and matrix**:
  `StaggeredGrid.onesVec`, `StaggeredGrid.laplaceOp`, `StaggeredGrid.laplaceMatrix`,
  `StaggeredGrid.laplaceMatrix_mulVec`, `StaggeredGrid.pressureDot_laplaceOp_eq`,
  `StaggeredGrid.pressureDot_laplaceOp_symm`, `StaggeredGrid.laplaceMatrix_transpose`,
  `StaggeredGrid.pressureDot_laplaceOp_self`, `StaggeredGrid.pressureDot_laplaceOp_nonpos`,
  `StaggeredGrid.laplaceOp_eq_zero_iff_gradOp_eq_zero`, `StaggeredGrid.laplaceOp_eq_zero_iff`,
  `StaggeredGrid.laplaceOp_onesVec`, `StaggeredGrid.sum_laplaceOp`.
- **Bordered saddle-point solver `L^\dagger` and Fredholm alternative**:
  `StaggeredGrid.borderedLaplaceMatrix`, `StaggeredGrid.borderedLaplaceMatrix_transpose`,
  `StaggeredGrid.isUnit_borderedLaplaceMatrix`, `StaggeredGrid.isUnit_det_borderedLaplaceMatrix`,
  `StaggeredGrid.laplacePseudoInvMatrix`, `StaggeredGrid.laplacePseudoInv`,
  `StaggeredGrid.laplacePseudoInvMatrix_transpose`,
  `StaggeredGrid.pressureDot_onesVec_laplacePseudoInv`, `StaggeredGrid.sum_laplacePseudoInv`,
  `StaggeredGrid.laplacePseudoInv_onesVec`,
  `StaggeredGrid.laplaceMatrix_mul_laplacePseudoInvMatrix`,
  `StaggeredGrid.laplacePseudoInvMatrix_mul_laplaceMatrix`,
  `StaggeredGrid.laplaceOp_laplacePseudoInv`, `StaggeredGrid.laplacePseudoInv_laplaceOp`,
  `StaggeredGrid.exists_laplaceOp_eq_iff`,
  `StaggeredGrid.laplaceOp_eq_and_pressureDot_onesVec_eq_zero_iff`,
  `StaggeredGrid.laplaceOp_laplacePseudoInv_omegaP_divOp`.
- **Chorin projection and orthogonal Helmholtz–Hodge decomposition**:
  `StaggeredGrid.poissonPressure`, `StaggeredGrid.chorinProj`,
  `StaggeredGrid.laplaceOp_poissonPressure`, `StaggeredGrid.divOp_comp_chorinProj`,
  `StaggeredGrid.divOp_chorinProj`, `StaggeredGrid.chorinProj_comp_chorinProj`,
  `StaggeredGrid.chorinProj_chorinProj`, `StaggeredGrid.chorinProj_eq_self_iff`,
  `StaggeredGrid.chorinProj_comp_gradOp`, `StaggeredGrid.chorinProj_gradOp`,
  `StaggeredGrid.velInner_chorinProj_symm`, `StaggeredGrid.velInner_chorinProj_sub_eq_zero`,
  `StaggeredGrid.velOmegaNormSq_eq_chorinProj_add_sub`.
- **Constrained DAE vs. pressure-free DNS equivalence and Wray3 time stepping**:
  `StaggeredGrid.divOp_eq_of_hasDerivAt_chorinProj`,
  `StaggeredGrid.divOp_eq_zero_of_hasDerivAt_chorinProj`,
  `StaggeredGrid.divOp_ne_zero_of_hasDerivAt_chorinProj`,
  `StaggeredGrid.dae_of_hasDerivAt_chorinProj`,
  `StaggeredGrid.hasDerivAt_chorinProj_of_dae`,
  `StaggeredGrid.hasDerivAt_chorinProj_iff_exists_dae`,
  `StaggeredGrid.chorinProj_rkPredictorCorrectorStep_eq`,
  `StaggeredGrid.chorinProj_tentativeVelocity_corrector_eq`,
  `StaggeredGrid.divOp_explicitRollout_chorinProj_eq_zero`,
  `StaggeredGrid.wray3_momentumRhs_rkPredictorCorrectorStep_eq`,
  `StaggeredGrid.divOp_wray3_momentumRhs_explicitRollout_eq_zero`.
- **Counterexample for $L L^\dagger = I$**:
  `unitUniformGrid2D_laplaceMatrix_mul_pseudoInv_ne_one`,
  `unitUniformGrid2D_laplaceMatrix_mul_pseudoInv_mulVec_onesVec`,
  `unitUniformGrid2D_pseudoInv_mul_laplaceMatrix_ne_one`,
  `unitUniformGrid2D_pseudoInv_mul_laplaceMatrix_eq`.

## Source correspondence

- `main.tex` (`arXiv:2403.18088v2`):
  - Section 2.2 (`\label{eq:mass}`, `\label{eq:momentum}`):
    `StaggeredGrid.dae_of_hasDerivAt_chorinProj`, `StaggeredGrid.hasDerivAt_chorinProj_of_dae`,
    `StaggeredGrid.hasDerivAt_chorinProj_iff_exists_dae`.
  - Section 2.3 (`\label{eq:poisson}`, `L^\dagger`, `P`, `\label{eq:dns}`):
    `StaggeredGrid.laplaceOp`, `StaggeredGrid.laplaceMatrix`, `StaggeredGrid.borderedLaplaceMatrix`,
    `StaggeredGrid.laplacePseudoInvMatrix`, `StaggeredGrid.laplacePseudoInv`,
    `StaggeredGrid.poissonPressure`, `StaggeredGrid.chorinProj`,
    `StaggeredGrid.divOp_eq_zero_of_hasDerivAt_chorinProj`,
    `StaggeredGrid.divOp_ne_zero_of_hasDerivAt_chorinProj`.
  - Section 2.4 (`\label{sec:RK}`, `\label{eq:RKstep}`):
    `StaggeredGrid.chorinProj_rkPredictorCorrectorStep_eq`,
    `StaggeredGrid.chorinProj_tentativeVelocity_corrector_eq`,
    `StaggeredGrid.divOp_explicitRollout_chorinProj_eq_zero`,
    `StaggeredGrid.wray3_momentumRhs_rkPredictorCorrectorStep_eq`,
    `StaggeredGrid.divOp_wray3_momentumRhs_explicitRollout_eq_zero`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2403_18088
open scoped BigOperators Matrix

namespace StaggeredGrid

/-! ### Discrete Laplace Operator and Matrix -/

section DiscreteLaplace

variable {d : ℕ} (G : StaggeredGrid d)

/-- Constant all-ones pressure field $e = (1, \dots, 1)^\mathsf{T} \in \mathbb{R}^N$. -/
def onesVec : G.PressureField := fun _ ↦ 1

lemma onesVec_def : G.onesVec = fun _ ↦ 1 := rfl

@[simp, grind =]
lemma onesVec_apply (I : G.CellIdx) : G.onesVec I = 1 := rfl

/-- The all-ones pressure field $e$ is nonzero since `G.CellIdx` is nonempty. -/
theorem onesVec_ne_zero : G.onesVec ≠ 0 := by
  intro h
  have h0 : G.onesVec 0 = (0 : G.PressureField) 0 := congrFun h 0
  simp at h0

lemma pressureDot_onesVec_left (p : G.PressureField) :
    G.pressureDot G.onesVec p = ∑ I : G.CellIdx, p I := by
  simp only [G.pressureDot_def, onesVec_apply, one_mul]

lemma pressureDot_onesVec_right (p : G.PressureField) :
    G.pressureDot p G.onesVec = ∑ I : G.CellIdx, p I := by
  simp only [G.pressureDot_def, onesVec_apply, mul_one]

lemma pressureDot_onesVec_self : G.pressureDot G.onesVec G.onesVec = (G.totalCells : ℝ) := by
  rw [G.pressureDot_onesVec_left]
  simp only [onesVec_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← G.totalCells_def]

lemma totalCells_cast_ne_zero : (G.totalCells : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr G.totalCells_pos.ne'

private lemma pressureDot_add_right (p q r : G.PressureField) :
    G.pressureDot p (q + r) = G.pressureDot p q + G.pressureDot p r := by
  simp only [G.pressureDot_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma pressureDot_smul_right (p : G.PressureField) (c : ℝ) (q : G.PressureField) :
    G.pressureDot p (c • q) = c * G.pressureDot p q := by
  simp only [G.pressureDot_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma pressureDot_single_left (J : G.CellIdx) (q : G.PressureField) :
    G.pressureDot (Pi.single J (1 : ℝ)) q = q J := by
  simp only [G.pressureDot_def, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Scaled discrete pressure Laplace operator $L = \Omega_p D G : \mathbb{R}^N \to \mathbb{R}^N$
appearing in the discrete pressure Poisson equation $L p = \Omega_p D F(u)$. -/
def laplaceOp : G.PressureField →ₗ[ℝ] G.PressureField :=
  G.omegaP.comp (G.divOp.comp G.gradOp)

lemma laplaceOp_def : G.laplaceOp = G.omegaP.comp (G.divOp.comp G.gradOp) := rfl

@[simp, grind =]
lemma laplaceOp_apply (p : G.PressureField) (I : G.CellIdx) :
    G.laplaceOp p I = G.cellVol I * G.divOp (G.gradOp p) I := rfl

/-- Equivalent symmetric factorization $L = -\Omega_p D \Omega_u^{-1} D^\mathsf{T} \Omega_p$ of
the scaled discrete pressure Laplace operator. -/
theorem laplaceOp_eq_neg_omegaP_divOp_omegaUInv_divTranspose_omegaP :
    G.laplaceOp =
      -(G.omegaP.comp (G.divOp.comp (G.omegaUInv.comp (G.divTranspose.comp G.omegaP)))) := by
  apply LinearMap.ext
  intro p
  change G.omegaP (G.divOp (G.gradOp p)) =
    -G.omegaP (G.divOp (G.omegaUInv (G.divTranspose (G.omegaP p))))
  rw [G.gradOp_eq_neg_omegaUInv_divTranspose_omegaP]
  simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg]

/-- Matrix representation $L \in \mathbb{R}^{N \times N}$ of the scaled discrete Laplace operator
`G.laplaceOp` in the standard basis of cell-centered pressure fields. -/
def laplaceMatrix : Matrix G.CellIdx G.CellIdx ℝ :=
  Matrix.of fun I J ↦ G.laplaceOp (Pi.single J 1) I

lemma laplaceMatrix_def :
    G.laplaceMatrix = Matrix.of fun I J ↦ G.laplaceOp (Pi.single J 1) I := rfl

lemma laplaceMatrix_apply (I J : G.CellIdx) :
    G.laplaceMatrix I J = G.laplaceOp (Pi.single J 1) I := rfl

@[simp, grind =]
lemma laplaceMatrix_mulVec (p : G.PressureField) : G.laplaceMatrix *ᵥ p = G.laplaceOp p := by
  have hp : p = ∑ J : G.CellIdx, p J • Pi.single J (1 : ℝ) := by
    ext I
    simp [Finset.sum_apply, Pi.single_apply]
  ext I
  conv_rhs => rw [hp]
  rw [map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    laplaceMatrix_apply]
  exact Finset.sum_congr rfl fun J _ ↦ mul_comm _ _

lemma laplaceMatrix_mulVecLin : G.laplaceMatrix.mulVecLin = G.laplaceOp := by
  apply LinearMap.ext
  intro p
  rw [Matrix.mulVecLin_apply, G.laplaceMatrix_mulVec]

/-- Exact discrete Green's identity $\langle p, L q \rangle = -\langle G p, G q \rangle_\Omega$
for the scaled discrete Laplace operator `G.laplaceOp`. -/
theorem pressureDot_laplaceOp_eq (p q : G.PressureField) :
    G.pressureDot p (G.laplaceOp q) = -G.velInner (G.gradOp p) (G.gradOp q) := by
  change G.pressureDot p (G.omegaP (G.divOp (G.gradOp q))) = _
  rw [G.pressureDot_comm, ← G.pressureInner_eq_pressureDot_omegaP,
    ← neg_neg (G.pressureInner (G.divOp (G.gradOp q)) p),
    ← G.velInner_gradOp_eq_neg_pressureInner_divOp, G.velInner_comm]

/-- Symmetry of the scaled discrete Laplace operator `G.laplaceOp` with respect to the unweighted
Euclidean pressure dot product. -/
theorem pressureDot_laplaceOp_symm (p q : G.PressureField) :
    G.pressureDot p (G.laplaceOp q) = G.pressureDot (G.laplaceOp p) q := by
  rw [G.pressureDot_laplaceOp_eq, G.pressureDot_comm, G.pressureDot_laplaceOp_eq, G.velInner_comm]

/-- Symmetry of the discrete pressure Laplace matrix: $L^\mathsf{T} = L$. -/
theorem laplaceMatrix_transpose : G.laplaceMatrixᵀ = G.laplaceMatrix := by
  ext I J
  rw [Matrix.transpose_apply, G.laplaceMatrix_apply, G.laplaceMatrix_apply]
  have h := G.pressureDot_laplaceOp_symm (Pi.single I (1 : ℝ)) (Pi.single J (1 : ℝ))
  rw [G.pressureDot_single_left, G.pressureDot_comm, G.pressureDot_single_left] at h
  exact h.symm

/-- Quadratic form identity $\langle p, L p \rangle = -\langle G p, G p \rangle_\Omega$ for the
scaled discrete Laplace operator. -/
theorem pressureDot_laplaceOp_self (p : G.PressureField) :
    G.pressureDot p (G.laplaceOp p) = -G.velInner (G.gradOp p) (G.gradOp p) :=
  G.pressureDot_laplaceOp_eq p p

/-- Negative semi-definiteness of the scaled discrete Laplace operator:
$\langle p, L p \rangle \le 0$ for every pressure field $p$. -/
theorem pressureDot_laplaceOp_nonpos (p : G.PressureField) :
    G.pressureDot p (G.laplaceOp p) ≤ 0 := by
  rw [G.pressureDot_laplaceOp_self, ← G.velOmegaNormSq_def, neg_nonpos]
  exact G.velOmegaNormSq_nonneg _

/-- Kernel equivalence between the discrete Laplace operator `G.laplaceOp` and the discrete
gradient `G.gradOp`: $L p = 0 \iff G p = 0$. -/
theorem laplaceOp_eq_zero_iff_gradOp_eq_zero (p : G.PressureField) :
    G.laplaceOp p = 0 ↔ G.gradOp p = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hq := G.pressureDot_laplaceOp_self p
    rw [h, ← G.velOmegaNormSq_def] at hq
    have hz : G.pressureDot p 0 = 0 := by simp [G.pressureDot_def]
    rw [hz, eq_comm, neg_eq_zero, G.velOmegaNormSq_eq_zero_iff] at hq
    exact hq
  · change G.omegaP (G.divOp (G.gradOp p)) = 0
    rw [h, map_zero, map_zero]

/-- Rank-1 kernel characterization of `G.laplaceOp`: on a periodic staggered grid, $L p = 0$ if
and only if $p$ is a constant multiple of the all-ones vector $e$. -/
theorem laplaceOp_eq_zero_iff (p : G.PressureField) :
    G.laplaceOp p = 0 ↔ ∃ c : ℝ, p = c • G.onesVec := by
  rw [G.laplaceOp_eq_zero_iff_gradOp_eq_zero, G.gradOp_eq_zero_iff]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, by ext I; simp [hc]⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, by ext I; simp [hc]⟩

@[simp, grind =]
theorem laplaceOp_onesVec : G.laplaceOp G.onesVec = 0 :=
  (G.laplaceOp_eq_zero_iff G.onesVec).mpr ⟨1, (one_smul ℝ G.onesVec).symm⟩

lemma laplaceMatrix_mulVec_onesVec : G.laplaceMatrix *ᵥ G.onesVec = 0 := by
  rw [G.laplaceMatrix_mulVec, G.laplaceOp_onesVec]

/-- Total discrete Laplacian over all pressure cells vanishes identically:
$\sum_I (L p)_I = 0$. -/
theorem sum_laplaceOp (p : G.PressureField) : (∑ I : G.CellIdx, G.laplaceOp p I) = 0 := by
  change (∑ I : G.CellIdx, G.omegaP (G.divOp (G.gradOp p)) I) = 0
  exact G.sum_omegaP_divOp (G.gradOp p)

theorem pressureDot_onesVec_laplaceOp (p : G.PressureField) :
    G.pressureDot G.onesVec (G.laplaceOp p) = 0 := by
  rw [G.pressureDot_onesVec_left, G.sum_laplaceOp]

end DiscreteLaplace

/-! ### Bordered Zero-Mean Saddle-Point Solver `L^\dagger` -/

section BorderedSolver

variable {d : ℕ} (G : StaggeredGrid d)

private def onesCol : Matrix G.CellIdx Unit ℝ := Matrix.of fun _ _ ↦ 1

private def onesRow : Matrix Unit G.CellIdx ℝ := Matrix.of fun _ _ ↦ 1

private lemma onesCol_transpose : (G.onesCol)ᵀ = G.onesRow := by
  ext _ _; rfl

private lemma onesRow_transpose : (G.onesRow)ᵀ = G.onesCol := by
  ext _ _; rfl

private lemma onesCol_mul_onesRow :
    G.onesCol * G.onesRow = Matrix.of (fun _ _ : G.CellIdx ↦ (1 : ℝ)) := by
  ext I J
  simp [Matrix.mul_apply, onesCol, onesRow]

private lemma onesCol_mulVec (v : Unit → ℝ) :
    G.onesCol *ᵥ v = v () • G.onesVec := by
  ext I
  simp [Matrix.mulVec, dotProduct, onesCol]

private lemma onesRow_mulVec (x : G.PressureField) (u : Unit) :
    (G.onesRow *ᵥ x) u = G.pressureDot G.onesVec x := by
  simp [Matrix.mulVec, dotProduct, onesRow, G.pressureDot_onesVec_left]

/-- Symmetric $(N + 1) \times (N + 1)$ bordered saddle-point matrix
$\begin{pmatrix} L & e \\ e^\mathsf{T} & 0 \end{pmatrix}$ enforcing zero-mean pressure. -/
def borderedLaplaceMatrix : Matrix (G.CellIdx ⊕ Unit) (G.CellIdx ⊕ Unit) ℝ :=
  Matrix.fromBlocks G.laplaceMatrix (Matrix.of fun _ _ ↦ 1) (Matrix.of fun _ _ ↦ 1) 0

lemma borderedLaplaceMatrix_def :
    G.borderedLaplaceMatrix =
      Matrix.fromBlocks G.laplaceMatrix (Matrix.of fun _ _ ↦ 1) (Matrix.of fun _ _ ↦ 1) 0 := rfl

/-- The bordered saddle-point matrix is symmetric. -/
theorem borderedLaplaceMatrix_transpose :
    G.borderedLaplaceMatrixᵀ = G.borderedLaplaceMatrix := by
  rw [borderedLaplaceMatrix, Matrix.fromBlocks_transpose, G.laplaceMatrix_transpose,
    Matrix.transpose_zero]
  rfl

/-- Nullspace triviality of the bordered saddle-point matrix: if
$\begin{pmatrix} L & e \\ e^\mathsf{T} & 0 \end{pmatrix} z = 0$, then $z = 0$. -/
theorem borderedLaplaceMatrix_mulVec_eq_zero {z : G.CellIdx ⊕ Unit → ℝ}
    (hz : G.borderedLaplaceMatrix *ᵥ z = 0) : z = 0 := by
  change Matrix.fromBlocks G.laplaceMatrix G.onesCol G.onesRow 0 *ᵥ z = 0 at hz
  rw [Matrix.fromBlocks_mulVec] at hz
  have hx0 : G.laplaceOp (z ∘ Sum.inl) + (z (Sum.inr ())) • G.onesVec = 0 := by
    have h1 := congrArg (fun f ↦ f ∘ Sum.inl) hz
    change G.laplaceMatrix *ᵥ (z ∘ Sum.inl) + G.onesCol *ᵥ (z ∘ Sum.inr) = 0 at h1
    rwa [G.laplaceMatrix_mulVec, G.onesCol_mulVec] at h1
  have hsum : G.pressureDot G.onesVec (z ∘ Sum.inl) = 0 := by
    have h2 := congrFun hz (Sum.inr ())
    change (G.onesRow *ᵥ (z ∘ Sum.inl) + (0 : Matrix Unit Unit ℝ) *ᵥ (z ∘ Sum.inr)) () = 0 at h2
    simpa [G.onesRow_mulVec] using h2
  have hdot := congrArg (G.pressureDot G.onesVec) hx0
  rw [G.pressureDot_add_right, G.pressureDot_onesVec_laplaceOp, zero_add,
    G.pressureDot_smul_right, G.pressureDot_onesVec_self] at hdot
  have hz0 : G.pressureDot G.onesVec (0 : G.PressureField) = 0 := by
    simp [G.pressureDot_def]
  rw [hz0] at hdot
  have hc : z (Sum.inr ()) = 0 :=
    (mul_eq_zero.mp hdot).resolve_right G.totalCells_cast_ne_zero
  rw [hc, zero_smul, add_zero] at hx0
  obtain ⟨k, hk⟩ := (G.laplaceOp_eq_zero_iff _).mp hx0
  rw [hk, G.pressureDot_smul_right, G.pressureDot_onesVec_self] at hsum
  have hk0 : k = 0 := (mul_eq_zero.mp hsum).resolve_right G.totalCells_cast_ne_zero
  have hinl : z ∘ Sum.inl = 0 := by rw [hk, hk0, zero_smul]
  ext (I | ⟨⟩)
  · exact congrFun hinl I
  · exact hc

/-- Nonsingularity of the bordered saddle-point matrix `G.borderedLaplaceMatrix`. -/
theorem isUnit_borderedLaplaceMatrix : IsUnit G.borderedLaplaceMatrix := by
  rw [← Matrix.isUnit_toLin'_iff, Matrix.toLin'_apply', LinearMap.isUnit_iff_ker_eq_bot,
    Matrix.ker_mulVecLin_eq_bot_iff]
  exact fun _ hz ↦ G.borderedLaplaceMatrix_mulVec_eq_zero hz

/-- The determinant of the bordered saddle-point matrix `G.borderedLaplaceMatrix` is a unit
(in particular nonzero). -/
theorem isUnit_det_borderedLaplaceMatrix : IsUnit G.borderedLaplaceMatrix.det :=
  (Matrix.isUnit_iff_isUnit_det _).mp G.isUnit_borderedLaplaceMatrix

theorem det_borderedLaplaceMatrix_ne_zero : G.borderedLaplaceMatrix.det ≠ 0 :=
  G.isUnit_det_borderedLaplaceMatrix.ne_zero

theorem borderedLaplaceMatrix_mul_inv :
    G.borderedLaplaceMatrix * G.borderedLaplaceMatrix⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ G.isUnit_det_borderedLaplaceMatrix

theorem borderedLaplaceMatrix_inv_mul :
    G.borderedLaplaceMatrix⁻¹ * G.borderedLaplaceMatrix = 1 :=
  Matrix.nonsing_inv_mul _ G.isUnit_det_borderedLaplaceMatrix

/-- Zero-mean pressure-Poisson solver matrix
$L^\dagger = \begin{pmatrix} I & 0 \end{pmatrix}
\begin{pmatrix} L & e \\ e^\mathsf{T} & 0 \end{pmatrix}^{-1} \begin{pmatrix} I \\ 0 \end{pmatrix}$.
-/
def laplacePseudoInvMatrix : Matrix G.CellIdx G.CellIdx ℝ :=
  Matrix.fromCols (1 : Matrix G.CellIdx G.CellIdx ℝ) (0 : Matrix G.CellIdx Unit ℝ) *
    G.borderedLaplaceMatrix⁻¹ *
    (Matrix.fromCols (1 : Matrix G.CellIdx G.CellIdx ℝ) (0 : Matrix G.CellIdx Unit ℝ))ᵀ

lemma laplacePseudoInvMatrix_def :
    G.laplacePseudoInvMatrix =
      Matrix.fromCols (1 : Matrix G.CellIdx G.CellIdx ℝ) (0 : Matrix G.CellIdx Unit ℝ) *
        G.borderedLaplaceMatrix⁻¹ *
        (Matrix.fromCols (1 : Matrix G.CellIdx G.CellIdx ℝ) (0 : Matrix G.CellIdx Unit ℝ))ᵀ :=
  rfl

lemma laplacePseudoInvMatrix_eq_toBlocks₁₁ :
    G.laplacePseudoInvMatrix = G.borderedLaplaceMatrix⁻¹.toBlocks₁₁ := by
  let M := G.borderedLaplaceMatrix⁻¹
  rw [laplacePseudoInvMatrix, show G.borderedLaplaceMatrix⁻¹ = M from rfl]
  conv_lhs =>
    rw [← Matrix.fromBlocks_toBlocks M, Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
      Matrix.transpose_one, Matrix.transpose_zero, Matrix.fromCols_mul_fromRows]
  simp

/-- Symmetry of the zero-mean Poisson solver matrix: $(L^\dagger)^\mathsf{T} = L^\dagger$. -/
theorem laplacePseudoInvMatrix_transpose :
    G.laplacePseudoInvMatrixᵀ = G.laplacePseudoInvMatrix := by
  rw [G.laplacePseudoInvMatrix_eq_toBlocks₁₁]
  have hinvT : G.borderedLaplaceMatrix⁻¹ᵀ = G.borderedLaplaceMatrix⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, G.borderedLaplaceMatrix_transpose]
  ext I J
  change G.borderedLaplaceMatrix⁻¹ᵀ (Sum.inl I) (Sum.inl J) =
    G.borderedLaplaceMatrix⁻¹ (Sum.inl I) (Sum.inl J)
  rw [hinvT]

/-- Linear zero-mean pressure-Poisson solver $L^\dagger : \mathbb{R}^N \to \mathbb{R}^N$. -/
def laplacePseudoInv : G.PressureField →ₗ[ℝ] G.PressureField :=
  G.laplacePseudoInvMatrix.mulVecLin

lemma laplacePseudoInv_def :
    G.laplacePseudoInv = G.laplacePseudoInvMatrix.mulVecLin := rfl

lemma laplacePseudoInv_apply (rhs : G.PressureField) :
    G.laplacePseudoInv rhs = G.laplacePseudoInvMatrix *ᵥ rhs :=
  Matrix.mulVecLin_apply _ _

/-- Symmetry of `G.laplacePseudoInv` with respect to the unweighted Euclidean pressure dot
product. -/
theorem pressureDot_laplacePseudoInv_symm (p q : G.PressureField) :
    G.pressureDot p (G.laplacePseudoInv q) = G.pressureDot (G.laplacePseudoInv p) q := by
  rw [G.laplacePseudoInv_apply, G.laplacePseudoInv_apply, G.pressureDot_def, G.pressureDot_def]
  change p ⬝ᵥ (G.laplacePseudoInvMatrix *ᵥ q) = (G.laplacePseudoInvMatrix *ᵥ p) ⬝ᵥ q
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, G.laplacePseudoInvMatrix_transpose]

private lemma bordered_mul_inv_blocks :
    G.laplaceMatrix * G.borderedLaplaceMatrix⁻¹.toBlocks₁₁ +
        G.onesCol * G.borderedLaplaceMatrix⁻¹.toBlocks₂₁ = 1 ∧
      G.laplaceMatrix * G.borderedLaplaceMatrix⁻¹.toBlocks₁₂ +
        G.onesCol * G.borderedLaplaceMatrix⁻¹.toBlocks₂₂ = 0 ∧
      G.onesRow * G.borderedLaplaceMatrix⁻¹.toBlocks₁₁ = 0 ∧
      G.onesRow * G.borderedLaplaceMatrix⁻¹.toBlocks₁₂ = 1 := by
  have hmul := G.borderedLaplaceMatrix_mul_inv
  conv_lhs at hmul =>
    lhs
    rw [show G.borderedLaplaceMatrix =
        Matrix.fromBlocks G.laplaceMatrix G.onesCol G.onesRow 0 from rfl]
  conv_lhs at hmul =>
    rhs
    rw [← Matrix.fromBlocks_toBlocks G.borderedLaplaceMatrix⁻¹]
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj, Matrix.zero_mul,
    Matrix.zero_mul, add_zero, add_zero] at hmul
  exact hmul

private lemma inv_mul_bordered_block11 :
    G.borderedLaplaceMatrix⁻¹.toBlocks₁₁ * G.laplaceMatrix +
      G.borderedLaplaceMatrix⁻¹.toBlocks₁₂ * G.onesRow = 1 := by
  have hmul := G.borderedLaplaceMatrix_inv_mul
  conv_lhs at hmul =>
    lhs
    rw [← Matrix.fromBlocks_toBlocks G.borderedLaplaceMatrix⁻¹]
  conv_lhs at hmul =>
    rhs
    rw [show G.borderedLaplaceMatrix =
        Matrix.fromBlocks G.laplaceMatrix G.onesCol G.onesRow 0 from rfl]
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj] at hmul
  exact hmul.1

private lemma borderedInv_toBlocks₂₁_eq_zero_add :
    G.onesRow * G.laplacePseudoInvMatrix = 0 := by
  rw [G.laplacePseudoInvMatrix_eq_toBlocks₁₁]
  exact G.bordered_mul_inv_blocks.2.2.1

private lemma borderedInv_toBlocks₁₂_eq :
    G.borderedLaplaceMatrix⁻¹.toBlocks₁₂ = (G.totalCells : ℝ)⁻¹ • G.onesCol := by
  rcases G.bordered_mul_inv_blocks with ⟨_, h12, _, h22⟩
  let b : G.PressureField := G.borderedLaplaceMatrix⁻¹.toBlocks₁₂ *ᵥ fun _ : Unit ↦ 1
  let dVal : ℝ := (G.borderedLaplaceMatrix⁻¹.toBlocks₂₂ *ᵥ fun _ : Unit ↦ 1) ()
  have hb_at : ∀ I : G.CellIdx, b I = G.borderedLaplaceMatrix⁻¹.toBlocks₁₂ I () := fun I ↦ by
    simp [b, Matrix.mulVec, dotProduct]
  have hb_eq : G.laplaceOp b + dVal • G.onesVec = 0 := by
    have h12v := congrArg (fun X ↦ X *ᵥ (fun _ : Unit ↦ (1 : ℝ))) h12
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, G.laplaceMatrix_mulVec,
      G.onesCol_mulVec] at h12v
    simpa [b, dVal] using h12v
  have hdot := congrArg (G.pressureDot G.onesVec) hb_eq
  rw [G.pressureDot_add_right, G.pressureDot_onesVec_laplaceOp, zero_add,
    G.pressureDot_smul_right, G.pressureDot_onesVec_self] at hdot
  have hz0 : G.pressureDot G.onesVec (0 : G.PressureField) = 0 := by
    simp [G.pressureDot_def]
  rw [hz0] at hdot
  have hd0 : dVal = 0 := (mul_eq_zero.mp hdot).resolve_right G.totalCells_cast_ne_zero
  rw [hd0, zero_smul, add_zero] at hb_eq
  obtain ⟨k, hk⟩ := (G.laplaceOp_eq_zero_iff b).mp hb_eq
  have hsum_b : G.pressureDot G.onesVec b = 1 := by
    have h22v := congrFun (congrArg (fun X ↦ X *ᵥ (fun _ : Unit ↦ (1 : ℝ))) h22) ()
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at h22v
    simpa [b, G.onesRow_mulVec] using h22v
  rw [hk, G.pressureDot_smul_right, G.pressureDot_onesVec_self] at hsum_b
  have hk_eq : k = (G.totalCells : ℝ)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using hsum_b)
  ext I ⟨⟩
  have hbI := congrFun hk I
  rw [hb_at I] at hbI
  simpa [hk_eq, onesCol] using hbI

private lemma borderedInv_toBlocks₂₁_eq :
    G.borderedLaplaceMatrix⁻¹.toBlocks₂₁ = (G.totalCells : ℝ)⁻¹ • G.onesRow := by
  have hinvT : G.borderedLaplaceMatrix⁻¹ᵀ = G.borderedLaplaceMatrix⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, G.borderedLaplaceMatrix_transpose]
  have h12T : G.borderedLaplaceMatrix⁻¹.toBlocks₂₁ = (G.borderedLaplaceMatrix⁻¹.toBlocks₁₂)ᵀ := by
    ext ⟨⟩ I
    change G.borderedLaplaceMatrix⁻¹ (Sum.inr ()) (Sum.inl I) =
      G.borderedLaplaceMatrix⁻¹ᵀ (Sum.inr ()) (Sum.inl I)
    rw [hinvT]
  rw [h12T, G.borderedInv_toBlocks₁₂_eq, Matrix.transpose_smul, G.onesCol_transpose]

/-- Zero-mean property $e^\mathsf{T} L^\dagger = 0$ of the bordered saddle-point solver:
every pressure field returned by `G.laplacePseudoInv` has zero sum / zero dot product with $e$. -/
theorem pressureDot_onesVec_laplacePseudoInv (rhs : G.PressureField) :
    G.pressureDot G.onesVec (G.laplacePseudoInv rhs) = 0 := by
  rw [G.laplacePseudoInv_apply, ← G.onesRow_mulVec (G.laplacePseudoInvMatrix *ᵥ rhs) (),
    Matrix.mulVec_mulVec, G.borderedInv_toBlocks₂₁_eq_zero_add, Matrix.zero_mulVec, Pi.zero_apply]

/-- Zero-mean output of `G.laplacePseudoInv`: $\sum_I (L^\dagger \mathrm{rhs})_I = 0$. -/
theorem sum_laplacePseudoInv (rhs : G.PressureField) :
    (∑ I : G.CellIdx, G.laplacePseudoInv rhs I) = 0 := by
  rw [← G.pressureDot_onesVec_left, G.pressureDot_onesVec_laplacePseudoInv]

/-- The all-ones constant vector lies in the kernel of `G.laplacePseudoInv`: $L^\dagger e = 0$. -/
@[simp, grind =]
theorem laplacePseudoInv_onesVec : G.laplacePseudoInv G.onesVec = 0 := by
  ext I
  have h := G.pressureDot_laplacePseudoInv_symm (Pi.single I (1 : ℝ)) G.onesVec
  rw [G.pressureDot_single_left] at h
  rw [h, G.pressureDot_comm, G.pressureDot_onesVec_laplacePseudoInv, Pi.zero_apply]

/-- Sharp matrix composition identity correcting $L L^\dagger = I$:
$L L^\dagger = I - \frac{1}{N} e e^\mathsf{T}$. -/
theorem laplaceMatrix_mul_laplacePseudoInvMatrix :
    G.laplaceMatrix * G.laplacePseudoInvMatrix =
      1 - (G.totalCells : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ 1) := by
  have h11 := G.bordered_mul_inv_blocks.1
  rw [← G.laplacePseudoInvMatrix_eq_toBlocks₁₁, G.borderedInv_toBlocks₂₁_eq, Matrix.mul_smul,
    G.onesCol_mul_onesRow] at h11
  exact eq_sub_of_add_eq h11

/-- Commutativity of $L$ and $L^\dagger$:
$L^\dagger L = L L^\dagger = I - \frac{1}{N} e e^\mathsf{T}$. -/
theorem laplacePseudoInvMatrix_mul_laplaceMatrix :
    G.laplacePseudoInvMatrix * G.laplaceMatrix = G.laplaceMatrix * G.laplacePseudoInvMatrix := by
  have h11 := G.inv_mul_bordered_block11
  rw [← G.laplacePseudoInvMatrix_eq_toBlocks₁₁, G.borderedInv_toBlocks₁₂_eq, Matrix.smul_mul,
    G.onesCol_mul_onesRow] at h11
  rw [eq_sub_of_add_eq h11, G.laplaceMatrix_mul_laplacePseudoInvMatrix]

private lemma smul_onesMatrix_mulVec (p : G.PressureField) :
    ((G.totalCells : ℝ)⁻¹ • Matrix.of (fun _ _ : G.CellIdx ↦ (1 : ℝ))) *ᵥ p =
      (G.pressureDot G.onesVec p / (G.totalCells : ℝ)) • G.onesVec := by
  rw [Matrix.smul_mulVec]
  ext I
  simp only [Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one, Matrix.mulVec, dotProduct,
    Matrix.of_apply, one_mul, G.pressureDot_onesVec_left]
  ring

/-- Sharp operator composition identity for `G.laplacePseudoInv`:
$L (L^\dagger \mathrm{rhs}) = \mathrm{rhs} - \frac{e^\mathsf{T} \mathrm{rhs}}{N} e$. -/
theorem laplaceOp_laplacePseudoInv (rhs : G.PressureField) :
    G.laplaceOp (G.laplacePseudoInv rhs) =
      rhs - (G.pressureDot G.onesVec rhs / (G.totalCells : ℝ)) • G.onesVec := by
  rw [← G.laplaceMatrix_mulVec, G.laplacePseudoInv_apply, Matrix.mulVec_mulVec,
    G.laplaceMatrix_mul_laplacePseudoInvMatrix, Matrix.sub_mulVec, Matrix.one_mulVec,
    G.smul_onesMatrix_mulVec]

/-- Left-inverse projection identity:
$L^\dagger (L p) = p - \frac{e^\mathsf{T} p}{N} e$. -/
theorem laplacePseudoInv_laplaceOp (p : G.PressureField) :
    G.laplacePseudoInv (G.laplaceOp p) =
      p - (G.pressureDot G.onesVec p / (G.totalCells : ℝ)) • G.onesVec := by
  rw [G.laplacePseudoInv_apply, ← G.laplaceMatrix_mulVec, Matrix.mulVec_mulVec,
    G.laplacePseudoInvMatrix_mul_laplaceMatrix, G.laplaceMatrix_mul_laplacePseudoInvMatrix,
    Matrix.sub_mulVec, Matrix.one_mulVec, G.smul_onesMatrix_mulVec]

/-- `G.laplacePseudoInv rhs` solves $L p = \mathrm{rhs}$ if and only if $\mathrm{rhs}$ has zero
mean ($\langle e, \mathrm{rhs} \rangle = 0$). -/
theorem laplaceOp_laplacePseudoInv_eq_iff (rhs : G.PressureField) :
    G.laplaceOp (G.laplacePseudoInv rhs) = rhs ↔ G.pressureDot G.onesVec rhs = 0 := by
  rw [G.laplaceOp_laplacePseudoInv]
  constructor
  · intro h
    have hsub : (G.pressureDot G.onesVec rhs / (G.totalCells : ℝ)) • G.onesVec = 0 :=
      sub_eq_self.mp h
    have h0 := congrFun hsub 0
    simp only [Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one, Pi.zero_apply,
      div_eq_zero_iff] at h0
    exact h0.resolve_right G.totalCells_cast_ne_zero
  · intro h
    rw [h, zero_div, zero_smul, sub_zero]

/-- Fredholm alternative (range characterization) for `G.laplaceOp`: a pressure field solving
$L p = \mathrm{rhs}$ exists if and only if $\langle e, \mathrm{rhs} \rangle = 0$. -/
theorem exists_laplaceOp_eq_iff (rhs : G.PressureField) :
    (∃ p : G.PressureField, G.laplaceOp p = rhs) ↔ G.pressureDot G.onesVec rhs = 0 := by
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun h ↦ ⟨G.laplacePseudoInv rhs, ?_⟩⟩
  · rw [← hp, G.pressureDot_onesVec_laplaceOp]
  · exact (G.laplaceOp_laplacePseudoInv_eq_iff rhs).mpr h

/-- Sum-form Fredholm alternative for `G.laplaceOp`:
$(\exists p,\, L p = \mathrm{rhs}) \iff \sum_I \mathrm{rhs}_I = 0$. -/
theorem exists_laplaceOp_eq_iff_sum (rhs : G.PressureField) :
    (∃ p : G.PressureField, G.laplaceOp p = rhs) ↔ (∑ I : G.CellIdx, rhs I) = 0 := by
  rw [G.exists_laplaceOp_eq_iff, G.pressureDot_onesVec_left]

/-- Unique zero-mean solution characterization for the discrete pressure Poisson equation:
when $\langle e, \mathrm{rhs} \rangle = 0$, $p = L^\dagger \mathrm{rhs}$ is the unique solution of
$L p = \mathrm{rhs}$ with $\langle e, p \rangle = 0$. -/
theorem laplaceOp_eq_and_pressureDot_onesVec_eq_zero_iff {p rhs : G.PressureField}
    (hrhs : G.pressureDot G.onesVec rhs = 0) :
    (G.laplaceOp p = rhs ∧ G.pressureDot G.onesVec p = 0) ↔ p = G.laplacePseudoInv rhs := by
  refine ⟨fun ⟨hp, hmean⟩ ↦ ?_, fun hp ↦ ?_⟩
  · have h := G.laplacePseudoInv_laplaceOp p
    rw [hp, hmean, zero_div, zero_smul, sub_zero] at h
    exact h.symm
  · subst hp
    exact ⟨(G.laplaceOp_laplacePseudoInv_eq_iff rhs).mpr hrhs,
      G.pressureDot_onesVec_laplacePseudoInv rhs⟩

/-- Exact Poisson inversion on compatible right-hand sides $\Omega_p D v$:
$L (L^\dagger \Omega_p D v) = \Omega_p D v$ for every velocity field $v$. -/
theorem laplaceOp_laplacePseudoInv_omegaP_divOp (v : G.VelocityField) :
    G.laplaceOp (G.laplacePseudoInv (G.omegaP (G.divOp v))) = G.omegaP (G.divOp v) :=
  (G.laplaceOp_laplacePseudoInv_eq_iff _).mpr
    (by rw [G.pressureDot_onesVec_left, G.sum_omegaP_divOp])

/-- $(L L^\dagger) e = 0$ on every periodic staggered grid. -/
theorem laplaceMatrix_mul_laplacePseudoInvMatrix_mulVec_onesVec :
    (G.laplaceMatrix * G.laplacePseudoInvMatrix) *ᵥ G.onesVec = 0 := by
  rw [← Matrix.mulVec_mulVec, ← G.laplacePseudoInv_apply, G.laplacePseudoInv_onesVec,
    Matrix.mulVec_zero]

/-- On every periodic staggered grid, $L L^\dagger \neq I$. -/
theorem laplaceMatrix_mul_laplacePseudoInvMatrix_ne_one :
    G.laplaceMatrix * G.laplacePseudoInvMatrix ≠ 1 := by
  intro h
  have hmul : (G.laplaceMatrix * G.laplacePseudoInvMatrix) *ᵥ G.onesVec = 1 *ᵥ G.onesVec :=
    congrArg (· *ᵥ G.onesVec) h
  rw [G.laplaceMatrix_mul_laplacePseudoInvMatrix_mulVec_onesVec, Matrix.one_mulVec] at hmul
  exact G.onesVec_ne_zero hmul.symm

/-- On every periodic staggered grid, $L^\dagger L \neq I$. -/
theorem laplacePseudoInvMatrix_mul_laplaceMatrix_ne_one :
    G.laplacePseudoInvMatrix * G.laplaceMatrix ≠ 1 := by
  rw [G.laplacePseudoInvMatrix_mul_laplaceMatrix]
  exact G.laplaceMatrix_mul_laplacePseudoInvMatrix_ne_one

end BorderedSolver

/-! ### Chorin Projection Operator `P` and Orthogonal Decomposition -/

section ChorinProjection

variable {d : ℕ} (G : StaggeredGrid d)

/-- Pressure-Poisson linear solver map $v \mapsto L^\dagger \Omega_p D v$ computing the zero-mean
pressure associated with velocity field $v$. -/
def poissonPressure : G.VelocityField →ₗ[ℝ] G.PressureField :=
  G.laplacePseudoInv.comp (G.omegaP.comp G.divOp)

lemma poissonPressure_def :
    G.poissonPressure = G.laplacePseudoInv.comp (G.omegaP.comp G.divOp) := rfl

lemma poissonPressure_apply (v : G.VelocityField) :
    G.poissonPressure v = G.laplacePseudoInv (G.omegaP (G.divOp v)) := rfl

/-- `G.poissonPressure v` solves the discrete pressure Poisson equation
$L p = \Omega_p D v$. -/
theorem laplaceOp_poissonPressure (v : G.VelocityField) :
    G.laplaceOp (G.poissonPressure v) = G.omegaP (G.divOp v) :=
  G.laplaceOp_laplacePseudoInv_omegaP_divOp v

/-- `G.poissonPressure v` has zero Euclidean dot product with $e$. -/
theorem pressureDot_onesVec_poissonPressure (v : G.VelocityField) :
    G.pressureDot G.onesVec (G.poissonPressure v) = 0 :=
  G.pressureDot_onesVec_laplacePseudoInv _

/-- `G.poissonPressure v` has zero mean: $\sum_I (L^\dagger \Omega_p D v)_I = 0$. -/
theorem sum_poissonPressure (v : G.VelocityField) :
    (∑ I : G.CellIdx, G.poissonPressure v I) = 0 :=
  G.sum_laplacePseudoInv _

/-- If $D v = 0$, the associated Poisson pressure vanishes identically. -/
theorem poissonPressure_eq_zero_of_divOp_eq_zero {v : G.VelocityField} (hv : G.divOp v = 0) :
    G.poissonPressure v = 0 := by
  rw [G.poissonPressure_apply, hv, map_zero, map_zero]

/-- Applying `G.poissonPressure` to a discrete pressure gradient $G q$ yields the zero-mean
projection of $q$. -/
theorem poissonPressure_gradOp (q : G.PressureField) :
    G.poissonPressure (G.gradOp q) =
      q - (G.pressureDot G.onesVec q / (G.totalCells : ℝ)) • G.onesVec := by
  change G.laplacePseudoInv (G.laplaceOp q) = _
  exact G.laplacePseudoInv_laplaceOp q

/-- Chorin discrete pressure projection operator
$P = I - G L^\dagger \Omega_p D : \mathbb{R}^{d N} \to \mathbb{R}^{d N}$. -/
def chorinProj : G.VelocityField →ₗ[ℝ] G.VelocityField :=
  LinearMap.id - G.gradOp.comp G.poissonPressure

lemma chorinProj_def : G.chorinProj = LinearMap.id - G.gradOp.comp G.poissonPressure := rfl

lemma chorinProj_apply (v : G.VelocityField) :
    G.chorinProj v = v - G.gradOp (G.poissonPressure v) := rfl

/-- Divergence annihilation ($D P = 0$): the Chorin projection maps every velocity field into the
kernel of `G.divOp`. -/
@[simp, grind =]
theorem divOp_chorinProj (v : G.VelocityField) : G.divOp (G.chorinProj v) = 0 := by
  have homega : G.omegaP (G.divOp (G.chorinProj v)) = 0 := by
    rw [G.chorinProj_apply, map_sub, map_sub]
    change G.omegaP (G.divOp v) - G.laplaceOp (G.poissonPressure v) = 0
    rw [G.laplaceOp_poissonPressure, sub_self]
  have hinv := congrArg G.omegaPInv homega
  rwa [G.omegaPInv_omegaP, map_zero] at hinv

/-- Linear-map divergence annihilation: $D \circ P = 0$. -/
@[simp]
theorem divOp_comp_chorinProj : G.divOp.comp G.chorinProj = 0 := by
  apply LinearMap.ext
  intro v
  exact G.divOp_chorinProj v

lemma poissonPressure_chorinProj (v : G.VelocityField) :
    G.poissonPressure (G.chorinProj v) = 0 :=
  G.poissonPressure_eq_zero_of_divOp_eq_zero (G.divOp_chorinProj v)

/-- Idempotence of the Chorin projection ($P^2 v = P v$). -/
@[simp, grind =]
theorem chorinProj_chorinProj (v : G.VelocityField) :
    G.chorinProj (G.chorinProj v) = G.chorinProj v := by
  rw [G.chorinProj_apply (G.chorinProj v), G.poissonPressure_chorinProj, map_zero, sub_zero]

/-- Linear-map idempotence of the Chorin projection: $P \circ P = P$. -/
@[simp]
theorem chorinProj_comp_chorinProj : G.chorinProj.comp G.chorinProj = G.chorinProj := by
  apply LinearMap.ext
  intro v
  exact G.chorinProj_chorinProj v

/-- Fixed-point characterization of `G.chorinProj`: $P v = v \iff D v = 0$. -/
theorem chorinProj_eq_self_iff (v : G.VelocityField) :
    G.chorinProj v = v ↔ G.divOp v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, G.divOp_chorinProj]
  · rw [G.chorinProj_apply, G.poissonPressure_eq_zero_of_divOp_eq_zero h, map_zero, sub_zero]

/-- Gradient annihilation ($P G q = 0$): every discrete pressure gradient lies in $\ker(P)$. -/
@[simp, grind =]
theorem chorinProj_gradOp (q : G.PressureField) : G.chorinProj (G.gradOp q) = 0 := by
  rw [G.chorinProj_apply, G.poissonPressure_gradOp, map_sub, map_smul]
  have hg1 : G.gradOp G.onesVec = 0 := G.gradOp_const 1
  rw [hg1, smul_zero, sub_zero, sub_self]

/-- Linear-map gradient annihilation: $P \circ G = 0$. -/
@[simp]
theorem chorinProj_comp_gradOp : G.chorinProj.comp G.gradOp = 0 := by
  apply LinearMap.ext
  intro q
  exact G.chorinProj_gradOp q

/-- Orthogonality of $\mathrm{range}(P)$ and $\mathrm{range}(I - P)$ in the volume-weighted inner
product $\langle \cdot, \cdot \rangle_\Omega$. -/
theorem velInner_chorinProj_sub_eq_zero (u v : G.VelocityField) :
    G.velInner (G.chorinProj u) (v - G.chorinProj v) = 0 := by
  have hsub : v - G.chorinProj v = G.gradOp (G.poissonPressure v) := by
    rw [G.chorinProj_apply, sub_sub_cancel]
  rw [hsub, G.velInner_gradOp_eq_neg_pressureInner_divOp, G.divOp_chorinProj,
    G.pressureInner_zero_left, neg_zero]

theorem velInner_sub_chorinProj_eq_zero (u v : G.VelocityField) :
    G.velInner (u - G.chorinProj u) (G.chorinProj v) = 0 := by
  rw [G.velInner_comm, G.velInner_chorinProj_sub_eq_zero]

/-- Self-adjointness of `G.chorinProj` with respect to the volume-weighted velocity inner product
$\langle \cdot, \cdot \rangle_\Omega$: $\langle P u, v \rangle_\Omega = \langle u, P v
\rangle_\Omega$. -/
theorem velInner_chorinProj_symm (u v : G.VelocityField) :
    G.velInner (G.chorinProj u) v = G.velInner u (G.chorinProj v) := by
  have hv : v = G.chorinProj v + (v - G.chorinProj v) := (add_sub_cancel _ _).symm
  have hu : u = G.chorinProj u + (u - G.chorinProj u) := (add_sub_cancel _ _).symm
  calc
    G.velInner (G.chorinProj u) v
      = G.velInner (G.chorinProj u) (G.chorinProj v + (v - G.chorinProj v)) := by
          conv_lhs => rw [hv]
    _ = G.velInner (G.chorinProj u) (G.chorinProj v) +
          G.velInner (G.chorinProj u) (v - G.chorinProj v) := G.velInner_add_right _ _ _
    _ = G.velInner (G.chorinProj u) (G.chorinProj v) := by
          rw [G.velInner_chorinProj_sub_eq_zero, add_zero]
    _ = G.velInner (G.chorinProj u) (G.chorinProj v) +
          G.velInner (u - G.chorinProj u) (G.chorinProj v) := by
          rw [G.velInner_sub_chorinProj_eq_zero, add_zero]
    _ = G.velInner (G.chorinProj u + (u - G.chorinProj u)) (G.chorinProj v) :=
          (G.velInner_add_left _ _ _).symm
    _ = G.velInner u (G.chorinProj v) := by rw [← hu]

/-- Discrete Helmholtz–Hodge Pythagorean identity in the volume-weighted velocity norm:
$\|v\|_\Omega^2 = \|P v\|_\Omega^2 + \|v - P v\|_\Omega^2$. -/
theorem velOmegaNormSq_eq_chorinProj_add_sub (v : G.VelocityField) :
    G.velOmegaNormSq v =
      G.velOmegaNormSq (G.chorinProj v) + G.velOmegaNormSq (v - G.chorinProj v) := by
  have hv : v = G.chorinProj v + (v - G.chorinProj v) := (add_sub_cancel _ _).symm
  rw [G.velOmegaNormSq_def, G.velOmegaNormSq_def, G.velOmegaNormSq_def]
  conv_lhs => rw [hv]
  rw [G.velInner_add_left, G.velInner_add_right, G.velInner_add_right,
    G.velInner_chorinProj_sub_eq_zero, G.velInner_sub_chorinProj_eq_zero, add_zero, zero_add]

/-- The Chorin projection is non-expansive in the volume-weighted velocity norm:
$\|P v\|_\Omega^2 \le \|v\|_\Omega^2$. -/
theorem velOmegaNormSq_chorinProj_le (v : G.VelocityField) :
    G.velOmegaNormSq (G.chorinProj v) ≤ G.velOmegaNormSq v := by
  rw [G.velOmegaNormSq_eq_chorinProj_add_sub v]
  linarith [G.velOmegaNormSq_nonneg (v - G.chorinProj v)]

end ChorinProjection

/-! ### Constrained DAE vs. Pressure-Free DNS Equivalence -/

section PressureFreeDNS

variable {d : ℕ} (G : StaggeredGrid d)

/-- Componentwise time derivative of the discrete divergence along a differentiable velocity
trajectory: if $\mathrm{d} u / \mathrm{d} t = w$ at time $t$, then
$\mathrm{d}(D u) / \mathrm{d} t = D w$ at $t$. -/
theorem hasDerivAt_divOp_of_hasDerivAt_vel
    {u : ℝ → G.VelocityField} {w : G.VelocityField} {t : ℝ}
    (hderiv : ∀ (α : Fin d) (I : G.CellIdx), HasDerivAt (fun s ↦ u s α I) (w α I) t)
    (J : G.CellIdx) :
    HasDerivAt (fun s ↦ G.divOp (u s) J) (G.divOp w J) t := by
  simp only [G.divOp_apply]
  refine HasDerivAt.fun_sum fun α _ ↦ ?_
  exact ((hderiv α J).sub (hderiv α (G.shiftNeg α J))).div_const (G.cellWidth α (J α))

/-- Along any solution of the pressure-free DNS equation $\mathrm{d}u/\mathrm{d}t = P F(u)$,
the discrete divergence $D u(t)$ is an exact invariant of motion: $D u(t) = D u(0)$ for all $t$. -/
theorem divOp_eq_of_hasDerivAt_chorinProj
    {u : ℝ → G.VelocityField} {F : G.VelocityField → G.VelocityField}
    (hderiv : ∀ (t : ℝ) (α : Fin d) (I : G.CellIdx),
      HasDerivAt (fun s ↦ u s α I) (G.chorinProj (F (u t)) α I) t) (t : ℝ) :
    G.divOp (u t) = G.divOp (u 0) := by
  ext J
  have hd : ∀ s : ℝ, HasDerivAt (fun r ↦ G.divOp (u r) J) 0 s := fun s ↦ by
    have hs := G.hasDerivAt_divOp_of_hasDerivAt_vel (hderiv s) J
    rwa [G.divOp_chorinProj, Pi.zero_apply] at hs
  have hdiff : Differentiable ℝ (fun r ↦ G.divOp (u r) J) := fun s ↦ (hd s).differentiableAt
  have hdz : ∀ s : ℝ, deriv (fun r ↦ G.divOp (u r) J) s = 0 := fun s ↦ (hd s).deriv
  exact is_const_of_deriv_eq_zero hdiff hdz t 0

/-- An initially divergence-free trajectory solving $\mathrm{d}u/\mathrm{d}t = P F(u)$ remains
discretely divergence-free ($D u(t) = 0$) for all time, regardless of the forcing $F$. -/
theorem divOp_eq_zero_of_hasDerivAt_chorinProj
    {u : ℝ → G.VelocityField} {F : G.VelocityField → G.VelocityField}
    (h0 : G.divOp (u 0) = 0)
    (hderiv : ∀ (t : ℝ) (α : Fin d) (I : G.CellIdx),
      HasDerivAt (fun s ↦ u s α I) (G.chorinProj (F (u t)) α I) t) (t : ℝ) :
    G.divOp (u t) = 0 := by
  rw [G.divOp_eq_of_hasDerivAt_chorinProj hderiv t, h0]

/-- Necessity of a divergence-free initial condition: if $D u(0) \neq 0$, then a solution of
$\mathrm{d}u/\mathrm{d}t = P F(u)$ preserves the nonzero initial divergence defect
$D u(t) = D u(0) \neq 0$ for all $t$. -/
theorem divOp_ne_zero_of_hasDerivAt_chorinProj
    {u : ℝ → G.VelocityField} {F : G.VelocityField → G.VelocityField}
    (h0 : G.divOp (u 0) ≠ 0)
    (hderiv : ∀ (t : ℝ) (α : Fin d) (I : G.CellIdx),
      HasDerivAt (fun s ↦ u s α I) (G.chorinProj (F (u t)) α I) t) (t : ℝ) :
    G.divOp (u t) = G.divOp (u 0) ∧ G.divOp (u t) ≠ 0 := by
  have heq := G.divOp_eq_of_hasDerivAt_chorinProj hderiv t
  exact ⟨heq, heq ▸ h0⟩

/-- Forward equivalence (pressure-free ODE to constrained DAE): if $D u(0) = 0$ and
$\mathrm{d}u/\mathrm{d}t = P F(u)$, then $D u(t) = 0$ everywhere and $p(t) := L^\dagger \Omega_p
D F(u(t))$ satisfies $L p(t) = \Omega_p D F(u(t))$, zero mean $\sum_I p(t)_I = 0$, and the
momentum equation $\mathrm{d}u/\mathrm{d}t = F(u(t)) - G p(t)$. -/
theorem dae_of_hasDerivAt_chorinProj
    {u : ℝ → G.VelocityField} {F : G.VelocityField → G.VelocityField}
    (h0 : G.divOp (u 0) = 0)
    (hderiv : ∀ (t : ℝ) (α : Fin d) (I : G.CellIdx),
      HasDerivAt (fun s ↦ u s α I) (G.chorinProj (F (u t)) α I) t) :
    let p : ℝ → G.PressureField := fun t ↦ G.poissonPressure (F (u t))
    (∀ t, G.divOp (u t) = 0) ∧
      (∀ t, G.laplaceOp (p t) = G.omegaP (G.divOp (F (u t)))) ∧
      (∀ t, (∑ I : G.CellIdx, p t I) = 0) ∧
      (∀ (t : ℝ) (α : Fin d) (I : G.CellIdx),
        HasDerivAt (fun s ↦ u s α I) ((F (u t) - G.gradOp (p t)) α I) t) := by
  refine ⟨G.divOp_eq_zero_of_hasDerivAt_chorinProj h0 hderiv, ?_, ?_, ?_⟩
  · intro t; exact G.laplaceOp_poissonPressure (F (u t))
  · intro t; exact G.sum_poissonPressure (F (u t))
  · intro t α I
    change HasDerivAt (fun s ↦ u s α I) (G.chorinProj (F (u t)) α I) t
    exact hderiv t α I

/-- Converse equivalence (constrained DAE to pressure-free ODE): if $(u, p)$ solves the
constrained DAE system $D u(t) = 0$ and $\mathrm{d}u/\mathrm{d}t = F(u(t)) - G p(t)$, then
$D u(0) = 0$, $u$ solves $\mathrm{d}u/\mathrm{d}t = P F(u(t))$, $p(t)$ solves the discrete
pressure Poisson equation $L p(t) = \Omega_p D F(u(t))$, and if $p(t)$ has zero mean then
$p(t) = L^\dagger \Omega_p D F(u(t))$. -/
theorem hasDerivAt_chorinProj_of_dae
    {u : ℝ → G.VelocityField} {p : ℝ → G.PressureField} {F : G.VelocityField → G.VelocityField}
    (hdiv : ∀ t, G.divOp (u t) = 0)
    (hderiv : ∀ (t : ℝ) (α : Fin d) (I : G.CellIdx),
      HasDerivAt (fun s ↦ u s α I) ((F (u t) - G.gradOp (p t)) α I) t) :
    G.divOp (u 0) = 0 ∧
      (∀ (t : ℝ) (α : Fin d) (I : G.CellIdx),
        HasDerivAt (fun s ↦ u s α I) (G.chorinProj (F (u t)) α I) t) ∧
      (∀ t, G.laplaceOp (p t) = G.omegaP (G.divOp (F (u t)))) ∧
      (∀ t, (∑ I : G.CellIdx, p t I) = 0 → p t = G.poissonPressure (F (u t))) := by
  have hdiv_rhs : ∀ t, G.divOp (F (u t) - G.gradOp (p t)) = 0 := fun t ↦ by
    ext J
    have hd1 := G.hasDerivAt_divOp_of_hasDerivAt_vel (hderiv t) J
    have hzero : (fun s ↦ G.divOp (u s) J) = fun _ ↦ 0 := by ext s; rw [hdiv s]; rfl
    have hd0 : HasDerivAt (fun s ↦ G.divOp (u s) J) 0 t := hzero ▸ hasDerivAt_const t (0 : ℝ)
    exact hd1.unique hd0
  have hrhs_eq : ∀ t, F (u t) - G.gradOp (p t) = G.chorinProj (F (u t)) := fun t ↦ by
    have hproj : G.chorinProj (F (u t) - G.gradOp (p t)) = F (u t) - G.gradOp (p t) :=
      (G.chorinProj_eq_self_iff _).mpr (hdiv_rhs t)
    rw [map_sub, G.chorinProj_gradOp, sub_zero] at hproj
    exact hproj.symm
  have hpoiss : ∀ t, G.laplaceOp (p t) = G.omegaP (G.divOp (F (u t))) := fun t ↦ by
    have hd := congrArg G.omegaP (hdiv_rhs t)
    rw [map_sub, map_sub, map_zero, sub_eq_zero] at hd
    change G.omegaP (G.divOp (F (u t))) = G.laplaceOp (p t) at hd
    exact hd.symm
  refine ⟨hdiv 0, fun t α I ↦ ?_, hpoiss, fun t hmean ↦ ?_⟩
  · rw [← hrhs_eq t]
    exact hderiv t α I
  · have hsum_rhs : G.pressureDot G.onesVec (G.omegaP (G.divOp (F (u t)))) = 0 := by
      rw [G.pressureDot_onesVec_left, G.sum_omegaP_divOp]
    have hp_mean : G.pressureDot G.onesVec (p t) = 0 := by
      rwa [G.pressureDot_onesVec_left]
    exact (G.laplaceOp_eq_and_pressureDot_onesVec_eq_zero_iff hsum_rhs).mp
      ⟨hpoiss t, hp_mean⟩

/-- Exact equivalence between the pressure-free ODE with divergence-free initial condition and
existence of a pressure trajectory solving the constrained semi-discrete Navier–Stokes DAE. -/
theorem hasDerivAt_chorinProj_iff_exists_dae
    (u : ℝ → G.VelocityField) (F : G.VelocityField → G.VelocityField) :
    (G.divOp (u 0) = 0 ∧ ∀ (t : ℝ) (α : Fin d) (I : G.CellIdx),
        HasDerivAt (fun s ↦ u s α I) (G.chorinProj (F (u t)) α I) t) ↔
      ∃ p : ℝ → G.PressureField, (∀ t, G.divOp (u t) = 0) ∧
        ∀ (t : ℝ) (α : Fin d) (I : G.CellIdx),
          HasDerivAt (fun s ↦ u s α I) ((F (u t) - G.gradOp (p t)) α I) t := by
  refine ⟨fun ⟨h0, hderiv⟩ ↦ ?_, fun ⟨p, hdiv, hderiv⟩ ↦ ?_⟩
  · refine ⟨fun t ↦ G.poissonPressure (F (u t)), ?_⟩
    have h := G.dae_of_hasDerivAt_chorinProj h0 hderiv
    exact ⟨h.1, h.2.2.2⟩
  · have h := G.hasDerivAt_chorinProj_of_dae hdiv hderiv
    exact ⟨h.1, h.2.1⟩

end PressureFreeDNS

/-! ### Predictor–Poisson–Corrector Runge–Kutta and Wray3 Time Stepping -/

section TimeIntegration

variable {d s : ℕ} (G : StaggeredGrid d)

/-- Stagewise zero-splitting-error equivalence: the predictor–Poisson–corrector Runge–Kutta stage
slopes on `(G.gradOp, G.poissonPressure)` coincide identically with `rkStageSlopes` for the
pressure-projected forcing `fun w ↦ G.chorinProj (F w)`. -/
theorem chorinProj_rkPredictorCorrectorSlopes_eq
    (T : ButcherTableau s) (F : G.VelocityField → G.VelocityField) (Δt : ℝ)
    (u : G.VelocityField) :
    rkPredictorCorrectorSlopes T F G.gradOp G.poissonPressure Δt u =
      rkStageSlopes T (fun w ↦ G.chorinProj (F w)) Δt u :=
  rkPredictorCorrectorSlopes_eq_rkStageSlopes T F G.gradOp G.poissonPressure
    (fun v ↦ G.chorinProj_apply v) Δt u

/-- One-step zero-splitting-error equivalence for explicit Runge–Kutta time integration of the
incompressible semi-discrete system: evaluating tentative forcing, solving the pressure Poisson
map `G.poissonPressure`, and subtracting `G.gradOp` at each stage equals `T.explicitStep` applied
to `fun w ↦ G.chorinProj (F w)`. -/
theorem chorinProj_rkPredictorCorrectorStep_eq
    (T : ButcherTableau s) (F : G.VelocityField → G.VelocityField) (Δt : ℝ)
    (u : G.VelocityField) :
    rkPredictorCorrectorStep T F G.gradOp G.poissonPressure Δt u =
      T.explicitStep (fun w ↦ G.chorinProj (F w)) Δt u :=
  rkPredictorCorrectorStep_eq_explicitStep T F G.gradOp G.poissonPressure
    (fun v ↦ G.chorinProj_apply v) Δt u

/-- Multi-step constant-step equivalence for predictor–Poisson–corrector Runge–Kutta rollouts. -/
theorem chorinProj_iterate_rkPredictorCorrectorStep_eq
    (T : ButcherTableau s) (F : G.VelocityField → G.VelocityField) (Δt : ℝ)
    (u₀ : G.VelocityField) (n : ℕ) :
    (rkPredictorCorrectorStep T F G.gradOp G.poissonPressure Δt)^[n] u₀ =
      (T.explicitStep (fun w ↦ G.chorinProj (F w)) Δt)^[n] u₀ :=
  iterate_rkPredictorCorrectorStep_eq T F G.gradOp G.poissonPressure
    (fun v ↦ G.chorinProj_apply v) Δt u₀ n

/-- Tentative-velocity pressure-correction equivalence: from a divergence-free state
`G.divOp u = 0`, forming the unprojected tentative step `ũ = u + Δt • ∑_i b_i • F (Y_i)` and
projecting once with `G.poissonPressure` recovers `T.explicitStep (fun w ↦ G.chorinProj (F w))`
with zero splitting error. -/
theorem chorinProj_tentativeVelocity_corrector_eq
    (T : ButcherTableau s) (F : G.VelocityField → G.VelocityField) (Δt : ℝ)
    {u : G.VelocityField} (hu : G.divOp u = 0) :
    let Y := T.explicitStages (fun w ↦ G.chorinProj (F w)) Δt u
    let uTilde := u + Δt • ∑ i : Fin s, T.weights i • F (Y i)
    uTilde - G.gradOp (G.poissonPressure uTilde) =
      T.explicitStep (fun w ↦ G.chorinProj (F w)) Δt u :=
  tentativeVelocity_corrector_eq_explicitStep T F G.gradOp G.poissonPressure
    (fun v ↦ G.chorinProj_apply v) Δt (G.poissonPressure_eq_zero_of_divOp_eq_zero hu)

/-- Exact stagewise discrete divergence invariance for projected explicit Runge–Kutta stages. -/
theorem divOp_explicitStages_chorinProj_eq
    (T : ButcherTableau s) (F : G.VelocityField → G.VelocityField) (Δt : ℝ)
    (u : G.VelocityField) (i : Fin s) :
    G.divOp (T.explicitStages (fun w ↦ G.chorinProj (F w)) Δt u i) = G.divOp u :=
  map_explicitStages_comp_eq T G.divOp_chorinProj F Δt u i

/-- Exact one-step discrete divergence invariance for projected explicit Runge–Kutta steps. -/
theorem divOp_explicitStep_chorinProj_eq
    (T : ButcherTableau s) (F : G.VelocityField → G.VelocityField) (Δt : ℝ)
    (u : G.VelocityField) :
    G.divOp (T.explicitStep (fun w ↦ G.chorinProj (F w)) Δt u) = G.divOp u :=
  map_explicitStep_comp_eq T G.divOp_chorinProj F Δt u

/-- Exact one-step discrete divergence preservation from `G.divOp u = 0`. -/
theorem divOp_explicitStep_chorinProj_eq_zero
    (T : ButcherTableau s) (F : G.VelocityField → G.VelocityField) (Δt : ℝ)
    {u : G.VelocityField} (hu : G.divOp u = 0) :
    G.divOp (T.explicitStep (fun w ↦ G.chorinProj (F w)) Δt u) = 0 :=
  map_explicitStep_comp_eq_zero T G.divOp_chorinProj F Δt hu

/-- Variable-step rollout discrete divergence invariance for projected explicit Runge–Kutta
integration. -/
theorem divOp_explicitRollout_chorinProj_eq
    (T : ButcherTableau s) (F : G.VelocityField → G.VelocityField) (Δts : ℕ → ℝ)
    (u₀ : G.VelocityField) (n : ℕ) :
    G.divOp (T.explicitRollout (fun w ↦ G.chorinProj (F w)) Δts u₀ n) = G.divOp u₀ :=
  map_explicitRollout_comp_eq T G.divOp_chorinProj F Δts u₀ n

/-- Variable-step rollout discrete divergence preservation: if `G.divOp u₀ = 0`, every state
along `T.explicitRollout (fun w ↦ G.chorinProj (F w)) Δts u₀ n` is discretely divergence-free. -/
theorem divOp_explicitRollout_chorinProj_eq_zero
    (T : ButcherTableau s) (F : G.VelocityField → G.VelocityField) (Δts : ℕ → ℝ)
    {u₀ : G.VelocityField} (hu₀ : G.divOp u₀ = 0) (n : ℕ) :
    G.divOp (T.explicitRollout (fun w ↦ G.chorinProj (F w)) Δts u₀ n) = 0 :=
  map_explicitRollout_comp_eq_zero T G.divOp_chorinProj F Δts hu₀ n

/-- Zero-splitting-error equivalence for Wray's three-stage third-order scheme (`wray3Tableau`)
applied to the full staggered-grid momentum right-hand side `G.momentumRhs ν f`. -/
theorem wray3_momentumRhs_rkPredictorCorrectorStep_eq
    (ν : ℝ) (f : G.VelocityField) (Δt : ℝ) (u : G.VelocityField) :
    rkPredictorCorrectorStep wray3Tableau (G.momentumRhs ν f) G.gradOp G.poissonPressure Δt u =
      wray3Tableau.explicitStep (fun w ↦ G.chorinProj (G.momentumRhs ν f w)) Δt u :=
  G.chorinProj_rkPredictorCorrectorStep_eq wray3Tableau (G.momentumRhs ν f) Δt u

/-- Tentative-velocity pressure-correction equivalence for Wray3 on `G.momentumRhs ν f`. -/
theorem wray3_momentumRhs_tentativeVelocity_corrector_eq
    (ν : ℝ) (f : G.VelocityField) (Δt : ℝ) {u : G.VelocityField} (hu : G.divOp u = 0) :
    let Y := wray3Tableau.explicitStages (fun w ↦ G.chorinProj (G.momentumRhs ν f w)) Δt u
    let uTilde := u + Δt • ∑ i : Fin 3, wray3Tableau.weights i • G.momentumRhs ν f (Y i)
    uTilde - G.gradOp (G.poissonPressure uTilde) =
      wray3Tableau.explicitStep (fun w ↦ G.chorinProj (G.momentumRhs ν f w)) Δt u :=
  G.chorinProj_tentativeVelocity_corrector_eq wray3Tableau (G.momentumRhs ν f) Δt hu

/-- Exact discrete divergence invariance along arbitrary variable-step Wray3 DNS rollouts. -/
theorem divOp_wray3_momentumRhs_explicitRollout_eq
    (ν : ℝ) (f : G.VelocityField) (Δts : ℕ → ℝ) (u₀ : G.VelocityField) (n : ℕ) :
    G.divOp (wray3Tableau.explicitRollout
      (fun w ↦ G.chorinProj (G.momentumRhs ν f w)) Δts u₀ n) = G.divOp u₀ :=
  G.divOp_explicitRollout_chorinProj_eq wray3Tableau (G.momentumRhs ν f) Δts u₀ n

/-- Exact discrete divergence preservation along arbitrary variable-step Wray3 DNS rollouts
starting from a divergence-free initial condition `G.divOp u₀ = 0`. -/
theorem divOp_wray3_momentumRhs_explicitRollout_eq_zero
    (ν : ℝ) (f : G.VelocityField) (Δts : ℕ → ℝ) {u₀ : G.VelocityField} (hu₀ : G.divOp u₀ = 0)
    (n : ℕ) :
    G.divOp (wray3Tableau.explicitRollout
      (fun w ↦ G.chorinProj (G.momentumRhs ν f w)) Δts u₀ n) = 0 :=
  G.divOp_explicitRollout_chorinProj_eq_zero wray3Tableau (G.momentumRhs ν f) Δts hu₀ n

end TimeIntegration

end StaggeredGrid

/-! ### Explicit 2D Counterexample for `L L^\dagger = I` -/

section SourceErrataCounterexample

/-- Explicit counterexample on the $2 \times 2$ uniform 2D periodic staggered grid on $[0, 1]^2$:
$(L L^\dagger) e = 0$ while $e \neq 0$. -/
theorem unitUniformGrid2D_laplaceMatrix_mul_pseudoInv_mulVec_onesVec :
    let G := unitUniformGrid2D 2 Nat.zero_lt_two
    (G.laplaceMatrix * G.laplacePseudoInvMatrix) *ᵥ G.onesVec = 0 ∧ G.onesVec ≠ 0 :=
  ⟨(unitUniformGrid2D 2 Nat.zero_lt_two).laplaceMatrix_mul_laplacePseudoInvMatrix_mulVec_onesVec,
    (unitUniformGrid2D 2 Nat.zero_lt_two).onesVec_ne_zero⟩

/-- Explicit counterexample on the $2 \times 2$ uniform 2D periodic staggered grid on $[0, 1]^2$:
$L L^\dagger \neq I$. -/
theorem unitUniformGrid2D_laplaceMatrix_mul_pseudoInv_ne_one :
    let G := unitUniformGrid2D 2 Nat.zero_lt_two
    G.laplaceMatrix * G.laplacePseudoInvMatrix ≠ 1 :=
  (unitUniformGrid2D 2 Nat.zero_lt_two).laplaceMatrix_mul_laplacePseudoInvMatrix_ne_one

/-- Explicit counterexample on the $2 \times 2$ uniform 2D periodic staggered grid on $[0, 1]^2$:
$L^\dagger L \neq I$. -/
theorem unitUniformGrid2D_pseudoInv_mul_laplaceMatrix_ne_one :
    let G := unitUniformGrid2D 2 Nat.zero_lt_two
    G.laplacePseudoInvMatrix * G.laplaceMatrix ≠ 1 :=
  (unitUniformGrid2D 2 Nat.zero_lt_two).laplacePseudoInvMatrix_mul_laplaceMatrix_ne_one

/-- Commutativity of $L$ and $L^\dagger$ on the $2 \times 2$ uniform 2D periodic staggered grid on
$[0, 1]^2$: $L^\dagger L = L L^\dagger$. -/
theorem unitUniformGrid2D_pseudoInv_mul_laplaceMatrix_eq :
    let G := unitUniformGrid2D 2 Nat.zero_lt_two
    G.laplacePseudoInvMatrix * G.laplaceMatrix = G.laplaceMatrix * G.laplacePseudoInvMatrix :=
  (unitUniformGrid2D 2 Nat.zero_lt_two).laplacePseudoInvMatrix_mul_laplaceMatrix

end SourceErrataCounterexample

end Papers.arxiv_2403_18088
