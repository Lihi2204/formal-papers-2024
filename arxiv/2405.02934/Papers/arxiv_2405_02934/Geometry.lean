module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukuan Hu, Junlei Yin, Xingyu Gao, Xin Liu,
   Haifeng Song, "Projected gradient descent algorithm for $\textit{ab initio}$ crystal
   structure relaxation under a fixed unit cell volume", arXiv:2405.02934 (v1),
   https://arxiv.org/abs/2405.02934v1, DOI: https://doi.org/10.1103/PhysRevB.109.224108. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import PaperLib.Analysis.Matrix.OperatorNormFrobenius
public import PaperLib.Analysis.Matrix.SpectralStepsize
public import PaperLib.Analysis.Real.CardanoCubic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.MetricSpace.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Geometry of Fixed-Volume Crystal Lattice Relaxation

Reciprocal lattice geometry, determinant-constrained feasible sets, deviatoric stress,
tangent-space projection of lattice forces, multiplicative updates, signed cube-root volume
scaling, and $3 \times 3$ determinant perturbation estimates for fixed-volume crystal structure
relaxation.

## Main declarations

* `reciprocalLattice`, `feasibleLatticeSet`, `feasibleConfigSet`, `sublevelFeasibleSet`:
  reciprocal lattice matrix $B = A^{-\top}$, constant-volume feasible sets, and energy-sublevel
  feasible sets, with closedness (`isClosed_feasibleLatticeSet`, `isClosed_feasibleConfigSet`,
  `isClosed_sublevelFeasibleSet`), inverse identities (`mul_reciprocalLattice_transpose`,
  `reciprocalLattice_transpose_mul`), and Frobenius norm bounds (`norm_adjugate_fin_three_le`,
  `norm_inv_le`, `norm_reciprocalLattice_le`).
* `deviatoric_eq_zero_iff`, `latticeForceFromStress`: scalar-multiple characterization of
  vanishing deviatoric stress `Elasticity.deviatoric σ = 0` and the virial stress-force relation
  `latticeForceFromStress`.
* `tangentSpace`, `projectLatticeForce`: tangent space $\mathcal{T}(A)$ of the constant-volume
  manifold and orthogonal Frobenius projection $\tilde{F}_{\mathrm{latt}}$, with tangent-space
  membership (`projectLatticeForce_mem_tangentSpace`), inner-product identity
  (`inner_projectLatticeForce_self`), non-expansiveness (`norm_projectLatticeForce_le`), best
  approximation (`projectLatticeForce_eq_bestApprox`), and equilibrium equivalence
  (`projectLatticeForce_eq_zero_iff_deviatoric_eq_zero`).
* `transformedLatticeDir`: transformed direction $\tilde{D}_{\mathrm{latt}} = B^\top \tilde{F}$,
  trace-zero property (`trace_transformedLatticeDir_eq_zero`), and multiplicative factorization
  (`add_smul_projectLatticeForce_eq`).
* `scaleLattice`, `det_scaleLattice`, `det_one_add_mem_Icc_of_opNorm_le_half`,
  `abs_det_one_add_sub_one_le_of_trace_zero`, `abs_signedCbrt_sub_le`, `norm_scaleLattice_sub_le`:
  volume-restoring cubic scaling via `Real.signedCbrt` and perturbation bounds for $3 \times 3$
  determinant updates.

## Source correspondence

Corresponds to `PANBB_maintext_v1.tex` (`arXiv:2405.02934v1`):
* Section I, Eq. (1): `latticeForceFromStress`.
* Section II.A, Eqs. (2)–(3): `tangentSpace`, `projectLatticeForce`,
  `projectLatticeForce_mem_tangentSpace`, `inner_projectLatticeForce_self`,
  `norm_projectLatticeForce_le`, `projectLatticeForce_eq_bestApprox`.
* Section II.B, Eq. (6) and equilibrium condition: `deviatoric_eq_zero_iff`,
  `projectLatticeForce_eq_zero_iff_deviatoric_eq_zero`, `scaleLattice`, `det_scaleLattice`.
* Appendix A, Eqs. (A1)–(A3), Lemma 1, and Step 2 of Lemma 2 (determinant range, cube-root, and
  quadratic scaling bounds): `reciprocalLattice`, `feasibleLatticeSet`, `feasibleConfigSet`,
  `sublevelFeasibleSet`, `norm_reciprocalLattice_le`, `transformedLatticeDir`,
  `trace_transformedLatticeDir_eq_zero`, `add_smul_projectLatticeForce_eq`,
  `det_one_add_mem_Icc_of_opNorm_le_half`, `abs_det_one_add_sub_one_le_of_trace_zero`,
  `abs_signedCbrt_sub_le`, `norm_scaleLattice_sub_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_02934

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

private lemma frobenius_real_inner_smul_right {m n : Type*} [Fintype m] [Fintype n]
    (r : ℝ) (A B : Matrix m n ℝ) : ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm]

private lemma frobenius_real_inner_smul_left {m n : Type*} [Fintype m] [Fintype n]
    (r : ℝ) (A B : Matrix m n ℝ) : ⟪r • A, B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [Matrix.frobenius_inner_smul_left, conj_trivial]

/-! ### 1. Reciprocal Lattice, Feasible Sets, and Sublevel Sets -/

section ReciprocalAndFeasible

/-- Reciprocal lattice matrix $B = (A^{-1})^\top$ of a $3 \times 3$ real lattice matrix $A$. -/
def reciprocalLattice (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ := (A⁻¹)ᵀ

/-- Definitional equation for `reciprocalLattice`. -/
theorem reciprocalLattice_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    reciprocalLattice A = (A⁻¹)ᵀ := rfl

@[simp, grind =]
theorem reciprocalLattice_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    reciprocalLattice A i j = A⁻¹ j i := rfl

@[simp]
theorem transpose_reciprocalLattice (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (reciprocalLattice A)ᵀ = A⁻¹ := rfl

/-- Right-inverse identity $A B^\top = I$ for a nonsingular lattice matrix $A$. -/
theorem mul_reciprocalLattice_transpose {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0) :
    A * (reciprocalLattice A)ᵀ = 1 := by
  rw [transpose_reciprocalLattice]; exact Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA)

/-- Left-inverse identity $B^\top A = I$ for a nonsingular lattice matrix $A$. -/
theorem reciprocalLattice_transpose_mul {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0) :
    (reciprocalLattice A)ᵀ * A = 1 := by
  rw [transpose_reciprocalLattice]; exact Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)

/-- Right-transpose inverse identity $B A^\top = I$ for a nonsingular lattice matrix $A$. -/
theorem reciprocalLattice_mul_transpose {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0) :
    reciprocalLattice A * Aᵀ = 1 := by
  rw [reciprocalLattice_def, ← Matrix.transpose_mul,
    Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA), Matrix.transpose_one]

/-- The reciprocal lattice matrix of a nonsingular lattice matrix is nonzero. -/
theorem reciprocalLattice_ne_zero {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0) :
    reciprocalLattice A ≠ 0 := by
  intro h0; have h1 := reciprocalLattice_transpose_mul hA
  rw [h0, Matrix.transpose_zero, Matrix.zero_mul] at h1; exact zero_ne_one h1

private lemma frobenius_norm_sq_real_eq_sum {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ‖M‖ ^ 2 = ∑ i, ∑ j, M i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma frobenius_norm_transpose_real {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_real_eq_sum, frobenius_norm_sq_real_eq_sum, Finset.sum_comm]; rfl

/-- Frobenius norm bound `‖A.adjugate‖ ≤ ‖A‖ ^ 2` for any $3 \times 3$ real matrix $A$. -/
theorem norm_adjugate_fin_three_le (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖A.adjugate‖ ≤ ‖A‖ ^ 2 := by
  refine (sq_le_sq₀ (norm_nonneg _) (sq_nonneg _)).mp ?_
  set r0 := A 0 0 ^ 2 + A 0 1 ^ 2 + A 0 2 ^ 2
  set r1 := A 1 0 ^ 2 + A 1 1 ^ 2 + A 1 2 ^ 2
  set r2 := A 2 0 ^ 2 + A 2 1 ^ 2 + A 2 2 ^ 2
  have hAsum : ‖A‖ ^ 2 = r0 + r1 + r2 := by
    rw [frobenius_norm_sq_real_eq_sum]; simp only [Fin.sum_univ_three, r0, r1, r2, add_assoc]
  have hadj : ‖A.adjugate‖ ^ 2 =
      ((A 1 1 * A 2 2 - A 1 2 * A 2 1) ^ 2 + (-(A 0 1 * A 2 2) + A 0 2 * A 2 1) ^ 2 +
        (A 0 1 * A 1 2 - A 0 2 * A 1 1) ^ 2) +
      ((-(A 1 0 * A 2 2) + A 1 2 * A 2 0) ^ 2 + (A 0 0 * A 2 2 - A 0 2 * A 2 0) ^ 2 +
        (-(A 0 0 * A 1 2) + A 0 2 * A 1 0) ^ 2) +
      ((A 1 0 * A 2 1 - A 1 1 * A 2 0) ^ 2 + (-(A 0 0 * A 2 1) + A 0 1 * A 2 0) ^ 2 +
        (A 0 0 * A 1 1 - A 0 1 * A 1 0) ^ 2) := by
    rw [frobenius_norm_sq_real_eq_sum]; simp only [Fin.sum_univ_three]
    rw [Matrix.adjugate_fin_three]; rfl
  have hlag : (‖A‖ ^ 2) ^ 2 - ‖A.adjugate‖ ^ 2 =
      r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r0 * r1 + r0 * r2 + r1 * r2 +
      (A 0 0 * A 1 0 + A 0 1 * A 1 1 + A 0 2 * A 1 2) ^ 2 +
      (A 0 0 * A 2 0 + A 0 1 * A 2 1 + A 0 2 * A 2 2) ^ 2 +
      (A 1 0 * A 2 0 + A 1 1 * A 2 1 + A 1 2 * A 2 2) ^ 2 := by
    rw [hAsum, hadj]; dsimp [r0, r1, r2]; ring
  have hnonneg : 0 ≤ (‖A‖ ^ 2) ^ 2 - ‖A.adjugate‖ ^ 2 := by rw [hlag]; positivity
  linarith

/-- Frobenius norm bound `‖A⁻¹‖ ≤ (1 / |A.det|) * ‖A‖ ^ 2` for any $3 \times 3$ real matrix `A`
(using the totalized inverse `0⁻¹ = 0` when `A.det = 0`). -/
theorem norm_inv_le (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖A⁻¹‖ ≤ (1 / |A.det|) * ‖A‖ ^ 2 := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, norm_smul, Real.norm_eq_abs, abs_inv, one_div]
  exact mul_le_mul_of_nonneg_left (norm_adjugate_fin_three_le A) (inv_nonneg.mpr (abs_nonneg _))

/-- Frobenius norm bound `‖reciprocalLattice A‖ ≤ (1 / |V|) * ‖A‖ ^ 2` when `A.det = V`. -/
theorem norm_reciprocalLattice_le {A : Matrix (Fin 3) (Fin 3) ℝ} {V : ℝ}
    (hdet : A.det = V) : ‖reciprocalLattice A‖ ≤ (1 / |V|) * ‖A‖ ^ 2 := by
  rw [reciprocalLattice_def, frobenius_norm_transpose_real, ← hdet]
  exact norm_inv_le A

/-- Set of $3 \times 3$ real lattice matrices with fixed determinant $V$. -/
def feasibleLatticeSet (V : ℝ) : Set (Matrix (Fin 3) (Fin 3) ℝ) := {A | A.det = V}

/-- Definitional equation for `feasibleLatticeSet`. -/
theorem feasibleLatticeSet_def (V : ℝ) : feasibleLatticeSet V = {A | A.det = V} := rfl

@[simp, grind =]
theorem mem_feasibleLatticeSet_iff (V : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A ∈ feasibleLatticeSet V ↔ A.det = V := Iff.rfl

/-- The constant-determinant lattice set `{A | A.det = V}` is closed. -/
theorem isClosed_feasibleLatticeSet (V : ℝ) : IsClosed (feasibleLatticeSet V) :=
  isClosed_eq continuous_id.matrix_det continuous_const

/-- Set of $N$-atom configurations `(R, A)` whose unit cell lattice matrix has determinant $V$. -/
def feasibleConfigSet (N : ℕ) (V : ℝ) :
    Set (Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ) := {p | p.2.det = V}

/-- Definitional equation for `feasibleConfigSet`. -/
theorem feasibleConfigSet_def (N : ℕ) (V : ℝ) : feasibleConfigSet N V = {p | p.2.det = V} := rfl

@[simp, grind =]
theorem mem_feasibleConfigSet_iff (N : ℕ) (V : ℝ)
    (p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ) :
    p ∈ feasibleConfigSet N V ↔ p.2.det = V := Iff.rfl

/-- The feasible configuration set `{p | p.2.det = V}` is closed. -/
theorem isClosed_feasibleConfigSet (N : ℕ) (V : ℝ) : IsClosed (feasibleConfigSet N V) :=
  isClosed_eq continuous_snd.matrix_det continuous_const

/-- Sublevel set `{p | E p.1 p.2 ≤ E₀ ∧ p.2.det = V}` of configurations with energy $\le E_0$ and
unit cell volume $V$. -/
def sublevelFeasibleSet {N : ℕ}
    (E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ) (V E₀ : ℝ) :
    Set (Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ) :=
  {p | E p.1 p.2 ≤ E₀ ∧ p.2.det = V}

/-- Definitional equation for `sublevelFeasibleSet`. -/
theorem sublevelFeasibleSet_def {N : ℕ}
    (E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ) (V E₀ : ℝ) :
    sublevelFeasibleSet E V E₀ = {p | E p.1 p.2 ≤ E₀ ∧ p.2.det = V} := rfl

@[simp, grind =]
theorem mem_sublevelFeasibleSet_iff {N : ℕ}
    (E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ) (V E₀ : ℝ)
    (p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ) :
    p ∈ sublevelFeasibleSet E V E₀ ↔ E p.1 p.2 ≤ E₀ ∧ p.2.det = V := Iff.rfl

/-- When $E$ is continuous on the product space, `sublevelFeasibleSet E V E₀` is closed. -/
theorem isClosed_sublevelFeasibleSet {N : ℕ}
    {E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    (hE : Continuous (fun p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦ E p.1 p.2))
    (V E₀ : ℝ) : IsClosed (sublevelFeasibleSet E V E₀) :=
  (isClosed_le hE continuous_const).inter (isClosed_feasibleConfigSet N V)

end ReciprocalAndFeasible

/-! ### 2. Stress Tensor, Deviatoric Stress, and Lattice Force -/

section StressAndForce

/-- `Elasticity.deviatoric σ = 0` iff $\sigma$ is a scalar multiple of the identity matrix. -/
theorem deviatoric_eq_zero_iff (σ : Matrix (Fin 3) (Fin 3) ℝ) :
    Elasticity.deviatoric σ = 0 ↔ ∃ c : ℝ, σ = c • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  refine ⟨fun h ↦ ⟨(3 : ℝ)⁻¹ * σ.trace, sub_eq_zero.mp ?_⟩, ?_⟩
  · simpa only [Elasticity.deviatoric_def, Fintype.card_fin, Nat.cast_ofNat, smul_smul] using h
  · rintro ⟨c, rfl⟩
    rw [Elasticity.deviatoric_def, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_ofNat, smul_eq_mul, smul_smul, show (3 : ℝ)⁻¹ * (c * 3) = c by ring, sub_self]

/-- Lattice force $F_{\mathrm{latt}} = V \sigma B - F_{\mathrm{atom}} R^\top B$, where
$B = A^{-\top}$. -/
def latticeForceFromStress (V : ℝ) (σ : Matrix (Fin 3) (Fin 3) ℝ) {N : ℕ}
    (Fatom R : Matrix (Fin 3) (Fin N) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  V • (σ * reciprocalLattice A) - Fatom * Rᵀ * reciprocalLattice A

/-- Definitional equation for `latticeForceFromStress`. -/
theorem latticeForceFromStress_def (V : ℝ) (σ : Matrix (Fin 3) (Fin 3) ℝ) {N : ℕ}
    (Fatom R : Matrix (Fin 3) (Fin N) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    latticeForceFromStress V σ Fatom R A =
      V • (σ * reciprocalLattice A) - Fatom * Rᵀ * reciprocalLattice A := rfl

@[simp, grind =]
theorem latticeForceFromStress_apply (V : ℝ) (σ : Matrix (Fin 3) (Fin 3) ℝ) {N : ℕ}
    (Fatom R : Matrix (Fin 3) (Fin N) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    latticeForceFromStress V σ Fatom R A i j =
      V * (σ * reciprocalLattice A) i j - (Fatom * Rᵀ * reciprocalLattice A) i j := rfl

@[simp]
theorem latticeForceFromStress_zero_atom (V : ℝ) (σ : Matrix (Fin 3) (Fin 3) ℝ) {N : ℕ}
    (R : Matrix (Fin 3) (Fin N) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    latticeForceFromStress V σ (0 : Matrix (Fin 3) (Fin N) ℝ) R A =
      V • (σ * reciprocalLattice A) := by
  simp [latticeForceFromStress_def]

end StressAndForce

/-! ### 3. Tangent Space and Projected Lattice Force -/

section TangentAndProjection

/-- Tangent space $\mathcal{T}(A) = \{D \in \mathbb{R}^{3 \times 3} : \langle B, D \rangle = 0\}$
at lattice matrix $A$, where $B = A^{-\top}$. -/
def tangentSpace (A : Matrix (Fin 3) (Fin 3) ℝ) : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ) where
  carrier := {D : Matrix (Fin 3) (Fin 3) ℝ | ⟪reciprocalLattice A, D⟫_ℝ = 0}
  zero_mem' := inner_zero_right (reciprocalLattice A)
  add_mem' ha hb := by rw [Set.mem_ofPred_eq, inner_add_right, ha, hb, add_zero]
  smul_mem' c _ hx := by rw [Set.mem_ofPred_eq, frobenius_real_inner_smul_right, hx, mul_zero]

/-- Definitional equation for `tangentSpace`. -/
theorem tangentSpace_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (tangentSpace A : Set (Matrix (Fin 3) (Fin 3) ℝ)) =
      {D : Matrix (Fin 3) (Fin 3) ℝ | ⟪reciprocalLattice A, D⟫_ℝ = 0} := rfl

@[simp, grind =]
theorem mem_tangentSpace_iff (A D : Matrix (Fin 3) (Fin 3) ℝ) :
    D ∈ tangentSpace A ↔ ⟪reciprocalLattice A, D⟫_ℝ = 0 := Iff.rfl

/-- Orthogonal Frobenius projection
$\tilde{F}_{\mathrm{latt}} = F_{\mathrm{latt}} - \frac{\langle B, F_{\mathrm{latt}} \rangle}
{\|B\|_F^2} B$ onto `tangentSpace A`. -/
def projectLatticeForce (A Flatt : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let B := reciprocalLattice A
  Flatt - (⟪B, Flatt⟫_ℝ / ‖B‖ ^ 2) • B

/-- Definitional equation for `projectLatticeForce`. -/
theorem projectLatticeForce_def (A Flatt : Matrix (Fin 3) (Fin 3) ℝ) :
    projectLatticeForce A Flatt =
      Flatt -
        (⟪reciprocalLattice A, Flatt⟫_ℝ / ‖reciprocalLattice A‖ ^ 2) • reciprocalLattice A := rfl

@[simp, grind =]
theorem projectLatticeForce_apply (A Flatt : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    projectLatticeForce A Flatt i j =
      Flatt i j -
        (⟪reciprocalLattice A, Flatt⟫_ℝ / ‖reciprocalLattice A‖ ^ 2) *
          reciprocalLattice A i j := rfl

private lemma inner_reciprocalLattice_projectLatticeForce (A Flatt : Matrix (Fin 3) (Fin 3) ℝ) :
    ⟪reciprocalLattice A, projectLatticeForce A Flatt⟫_ℝ = 0 := by
  set B := reciprocalLattice A
  rw [projectLatticeForce_def, inner_sub_right, frobenius_real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  by_cases hB : B = 0
  · simp [hB]
  · rw [div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hB)), sub_self]

/-- For any lattice matrix `A`, `projectLatticeForce A Flatt ∈ tangentSpace A`. -/
theorem projectLatticeForce_mem_tangentSpace (A Flatt : Matrix (Fin 3) (Fin 3) ℝ) :
    projectLatticeForce A Flatt ∈ tangentSpace A :=
  (mem_tangentSpace_iff A _).mpr (inner_reciprocalLattice_projectLatticeForce A Flatt)

/-- `⟪projectLatticeForce A Flatt, Flatt⟫_ℝ = ‖projectLatticeForce A Flatt‖ ^ 2`. -/
theorem inner_projectLatticeForce_self (A Flatt : Matrix (Fin 3) (Fin 3) ℝ) :
    ⟪projectLatticeForce A Flatt, Flatt⟫_ℝ = ‖projectLatticeForce A Flatt‖ ^ 2 := by
  have hperp : ⟪projectLatticeForce A Flatt, reciprocalLattice A⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact inner_reciprocalLattice_projectLatticeForce A Flatt
  have hsub : Flatt = projectLatticeForce A Flatt +
      (⟪reciprocalLattice A, Flatt⟫_ℝ / ‖reciprocalLattice A‖ ^ 2) • reciprocalLattice A :=
    (sub_add_cancel _ _).symm
  conv_lhs => rhs; rw [hsub]
  rw [inner_add_right, frobenius_real_inner_smul_right, hperp, mul_zero, add_zero,
    real_inner_self_eq_norm_sq]

/-- `⟪Flatt, projectLatticeForce A Flatt⟫_ℝ = ‖projectLatticeForce A Flatt‖ ^ 2`. -/
theorem inner_self_projectLatticeForce (A Flatt : Matrix (Fin 3) (Fin 3) ℝ) :
    ⟪Flatt, projectLatticeForce A Flatt⟫_ℝ = ‖projectLatticeForce A Flatt‖ ^ 2 := by
  rw [real_inner_comm, inner_projectLatticeForce_self]

/-- Non-expansiveness: `‖projectLatticeForce A Flatt‖ ≤ ‖Flatt‖`. -/
theorem norm_projectLatticeForce_le (A Flatt : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖projectLatticeForce A Flatt‖ ≤ ‖Flatt‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  set B := reciprocalLattice A; set P := projectLatticeForce A Flatt
  set R := (⟪B, Flatt⟫_ℝ / ‖B‖ ^ 2) • B
  have hFlatt : Flatt = P + R := (sub_add_cancel _ _).symm
  have hcomm : ⟪projectLatticeForce A Flatt, reciprocalLattice A⟫_ℝ =
      ⟪reciprocalLattice A, projectLatticeForce A Flatt⟫_ℝ := real_inner_comm _ _
  have hPR : ⟪P, R⟫_ℝ = 0 := by
    dsimp [P, R, B]
    rw [frobenius_real_inner_smul_right, hcomm, inner_reciprocalLattice_projectLatticeForce,
      mul_zero]
  rw [hFlatt, norm_add_sq_real, hPR, mul_zero, add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Best approximation on `tangentSpace A`: for `D ∈ tangentSpace A`,
`‖Flatt - projectLatticeForce A Flatt‖ ≤ ‖Flatt - D‖`. -/
theorem projectLatticeForce_eq_bestApprox (A Flatt : Matrix (Fin 3) (Fin 3) ℝ)
    {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D ∈ tangentSpace A) :
    ‖Flatt - projectLatticeForce A Flatt‖ ≤ ‖Flatt - D‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  set P := projectLatticeForce A Flatt
  have hsplit : Flatt - D = (Flatt - P) + (P - D) := by abel
  have hperp : ⟪Flatt - P, P - D⟫_ℝ = 0 := by
    have hFP : Flatt - P =
        (⟪reciprocalLattice A, Flatt⟫_ℝ / ‖reciprocalLattice A‖ ^ 2) • reciprocalLattice A := by
      simp only [P, projectLatticeForce_def, sub_sub_cancel]
    rw [hFP, frobenius_real_inner_smul_left, inner_sub_right,
      inner_reciprocalLattice_projectLatticeForce, (mem_tangentSpace_iff A D).mp hD, sub_zero,
      mul_zero]
  rw [hsplit, norm_add_sq_real, hperp, mul_zero, add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- When atomic forces vanish and $V = \det(A) \neq 0$, `projectLatticeForce A Flatt = 0` iff
`Elasticity.deviatoric σ = 0`. -/
theorem projectLatticeForce_eq_zero_iff_deviatoric_eq_zero {N : ℕ}
    {A σ Flatt : Matrix (Fin 3) (Fin 3) ℝ} {Fatom R : Matrix (Fin 3) (Fin N) ℝ} {V : ℝ}
    (hdet : A.det = V) (hV : V ≠ 0) (hFatom : Fatom = 0)
    (hFlatt : Flatt = latticeForceFromStress V σ Fatom R A) :
    projectLatticeForce A Flatt = 0 ↔ Elasticity.deviatoric σ = 0 := by
  subst hFlatt; rw [hFatom, latticeForceFromStress_zero_atom]
  set B := reciprocalLattice A
  have hAdet : A.det ≠ 0 := hdet.symm ▸ hV
  have hBnorm : ‖B‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (reciprocalLattice_ne_zero hAdet))
  have hBA : B * Aᵀ = 1 := reciprocalLattice_mul_transpose hAdet
  rw [deviatoric_eq_zero_iff]; constructor
  · intro hproj; rw [projectLatticeForce_def, sub_eq_zero] at hproj
    set k := ⟪B, V • (σ * B)⟫_ℝ / ‖B‖ ^ 2; refine ⟨k / V, ?_⟩
    have hVmul : V • (σ * B - (k / V) • B) = 0 := by
      rw [smul_sub, smul_smul, mul_div_cancel₀ _ hV, hproj, sub_self]
    have hsub : σ * B - (k / V) • B = 0 := (smul_eq_zero.mp hVmul).resolve_left hV
    have hfac : (σ - (k / V) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * B = 0 := by
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hsub]
    have hmulA := congrArg (· * Aᵀ) hfac
    rw [Matrix.zero_mul, Matrix.mul_assoc, hBA, Matrix.mul_one] at hmulA; exact sub_eq_zero.mp hmulA
  · rintro ⟨c, rfl⟩
    rw [projectLatticeForce_def, Matrix.smul_mul, Matrix.one_mul, smul_smul]
    change (V * c) • B - (⟪B, (V * c) • B⟫_ℝ / ‖B‖ ^ 2) • B = 0
    rw [frobenius_real_inner_smul_right, real_inner_self_eq_norm_sq,
      mul_div_cancel_right₀ (V * c) hBnorm, sub_self]

end TangentAndProjection

/-! ### 4. Transformed Lattice Direction and Multiplicative Factorization -/

section TransformedDirection

/-- Transformed lattice search direction
$\tilde{D}_{\mathrm{latt}} = B^\top \tilde{F}_{\mathrm{latt}}$ ($B = A^{-\top}$). -/
def transformedLatticeDir (A Flatt : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (reciprocalLattice A)ᵀ * projectLatticeForce A Flatt

/-- Definitional equation for `transformedLatticeDir`. -/
theorem transformedLatticeDir_def (A Flatt : Matrix (Fin 3) (Fin 3) ℝ) :
    transformedLatticeDir A Flatt = (reciprocalLattice A)ᵀ * projectLatticeForce A Flatt := rfl

@[simp, grind =]
theorem transformedLatticeDir_apply (A Flatt : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    transformedLatticeDir A Flatt i j =
      ((reciprocalLattice A)ᵀ * projectLatticeForce A Flatt) i j := rfl

/-- For any $3 \times 3$ matrix `A`, `(transformedLatticeDir A Flatt).trace = 0`. -/
theorem trace_transformedLatticeDir_eq_zero (A Flatt : Matrix (Fin 3) (Fin 3) ℝ) :
    (transformedLatticeDir A Flatt).trace = 0 := by
  rw [transformedLatticeDir_def]
  change ((reciprocalLattice A)ᴴ * projectLatticeForce A Flatt).trace = 0
  rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  exact (mem_tangentSpace_iff A _).mp (projectLatticeForce_mem_tangentSpace A Flatt)

/-- Multiplicative factorization
$A + \alpha \tilde{F}_{\mathrm{latt}} = A (I + \alpha \tilde{D}_{\mathrm{latt}})$. -/
theorem add_smul_projectLatticeForce_eq {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0)
    (α : ℝ) (Flatt : Matrix (Fin 3) (Fin 3) ℝ) :
    A + α • projectLatticeForce A Flatt = A * (1 + α • transformedLatticeDir A Flatt) := by
  rw [transformedLatticeDir_def, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
    ← Matrix.mul_assoc, mul_reciprocalLattice_transpose hA, Matrix.one_mul]

/-- Difference identity
$\alpha \tilde{D}_{\mathrm{latt}} = B^\top ((A + \alpha \tilde{F}_{\mathrm{latt}}) - A)$. -/
theorem smul_transformedLatticeDir_eq_transpose_mul_sub (A Flatt : Matrix (Fin 3) (Fin 3) ℝ)
    (α : ℝ) : α • transformedLatticeDir A Flatt =
      (reciprocalLattice A)ᵀ * ((A + α • projectLatticeForce A Flatt) - A) := by
  rw [add_sub_cancel_left, transformedLatticeDir_def, Matrix.mul_smul]

end TransformedDirection

/-! ### 5. Signed Cube Root, Volume-Restoring Scaling, and Determinant Bounds -/

section ScalingAndDeterminantBounds

/-- Volume-restoring cubic scaling
`scaleLattice V Ainter = Real.signedCbrt (V / Ainter.det) • Ainter`. -/
def scaleLattice (V : ℝ) (Ainter : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Real.signedCbrt (V / Ainter.det) • Ainter

/-- Definitional equation for `scaleLattice`. -/
theorem scaleLattice_def (V : ℝ) (Ainter : Matrix (Fin 3) (Fin 3) ℝ) :
    scaleLattice V Ainter = Real.signedCbrt (V / Ainter.det) • Ainter := rfl

@[simp, grind =]
theorem scaleLattice_apply (V : ℝ) (Ainter : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    scaleLattice V Ainter i j = Real.signedCbrt (V / Ainter.det) * Ainter i j := rfl

/-- Volume preservation: whenever `Ainter.det ≠ 0`, `(scaleLattice V Ainter).det = V`. -/
theorem det_scaleLattice (V : ℝ) {Ainter : Matrix (Fin 3) (Fin 3) ℝ} (hdet : Ainter.det ≠ 0) :
    (scaleLattice V Ainter).det = V := by
  rw [scaleLattice_def, Matrix.det_smul, Fintype.card_fin, Real.signedCbrt_pow_three,
    div_mul_cancel₀ V hdet]

private lemma euclidean_complex_norm_sq (y : EuclideanSpace ℂ (Fin 3)) :
    ‖y‖ ^ 2 =
      ‖(WithLp.toLp 2 (fun i ↦ (y i).re) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 +
      ‖(WithLp.toLp 2 (fun i ↦ (y i).im) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]

private lemma opNorm_map_ofReal_le (M : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖(M.map (algebraMap ℝ ℂ)).toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖M.toEuclideanLin.toContinuousLinearMap‖ := by
  set c := ‖M.toEuclideanLin.toContinuousLinearMap‖
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  set xRe : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun j ↦ (x j).re)
  set xIm : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun j ↦ (x j).im)
  have hre : WithLp.toLp 2 (fun i ↦ ((M.map (algebraMap ℝ ℂ)).toEuclideanLin x i).re) =
      M.toEuclideanLin xRe := by
    ext i; simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, xRe]
  have him : WithLp.toLp 2 (fun i ↦ ((M.map (algebraMap ℝ ℂ)).toEuclideanLin x i).im) =
      M.toEuclideanLin xIm := by
    ext i; simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, xIm]
  have h1 : ‖M.toEuclideanLin xRe‖ ^ 2 ≤ c ^ 2 * ‖xRe‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _)
      (M.toEuclideanLin.toContinuousLinearMap.le_opNorm xRe) 2
  have h2 : ‖M.toEuclideanLin xIm‖ ^ 2 ≤ c ^ 2 * ‖xIm‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _)
      (M.toEuclideanLin.toContinuousLinearMap.le_opNorm xIm) 2
  change ‖(M.map (algebraMap ℝ ℂ)).toEuclideanLin x‖ ^ 2 ≤ (c * ‖x‖) ^ 2
  rw [euclidean_complex_norm_sq ((M.map (algebraMap ℝ ℂ)).toEuclideanLin x), hre, him, mul_pow,
    euclidean_complex_norm_sq x]
  linarith

private lemma norm_root_charpoly_le (M : Matrix (Fin 3) (Fin 3) ℝ) {μ : ℂ}
    (hμ : μ ∈ (M.map (algebraMap ℝ ℂ)).charpoly.roots) :
    ‖μ‖ ≤ ‖M.toEuclideanLin.toContinuousLinearMap‖ := by
  set N := M.map (algebraMap ℝ ℂ)
  have hdet : (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - N).det = 0 := by
    have hev := (Polynomial.isRoot_of_mem_roots hμ).eq_zero; rw [Matrix.eval_charpoly] at hev
    have hsc : (Matrix.scalar (Fin 3)) μ = μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
      ext i j; simp [Matrix.scalar, Matrix.diagonal_apply, Matrix.one_apply]
    rwa [hsc] at hev
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let w : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 v
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr (fun hw ↦ hv0 (congrArg WithLp.ofLp hw))
  have hNw : N.toEuclideanLin w = μ • w := by
    apply WithLp.ofLp_injective 2
    have hsub : (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ v - N *ᵥ v = 0 := by
      simpa only [Matrix.sub_mulVec] using hv
    have hmul : N *ᵥ v = μ • v := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec] at hsub; exact (sub_eq_zero.mp hsub).symm
    simpa [Matrix.toEuclideanLin, w] using hmul
  have hle : ‖μ‖ * ‖w‖ ≤ ‖N.toEuclideanLin.toContinuousLinearMap‖ * ‖w‖ :=
    (by calc ‖μ‖ * ‖w‖ = ‖μ • w‖ := (norm_smul μ w).symm
      _ = ‖N.toEuclideanLin.toContinuousLinearMap w‖ := by
        change ‖μ • w‖ = ‖N.toEuclideanLin w‖; rw [hNw]
      _ ≤ ‖N.toEuclideanLin.toContinuousLinearMap‖ * ‖w‖ :=
        N.toEuclideanLin.toContinuousLinearMap.le_opNorm w)
  exact (le_of_mul_le_mul_right hle hwpos).trans (opNorm_map_ofReal_le M)

private lemma exists_roots_charpoly_fin_three (M : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ l1 l2 l3 : ℂ, (M.trace : ℂ) = l1 + l2 + l3 ∧
      ((1 + M).det : ℂ) = (1 + l1) * (1 + l2) * (1 + l3) ∧
      ‖l1‖ ≤ ‖M.toEuclideanLin.toContinuousLinearMap‖ ∧
      ‖l2‖ ≤ ‖M.toEuclideanLin.toContinuousLinearMap‖ ∧
      ‖l3‖ ≤ ‖M.toEuclideanLin.toContinuousLinearMap‖ := by
  set N := M.map (algebraMap ℝ ℂ)
  have hsplits : N.charpoly.Splits := IsAlgClosed.splits N.charpoly
  have hcard : N.charpoly.roots.card = 3 := by
    rw [Polynomial.splits_iff_card_roots.mp hsplits, N.charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨l1, l2, l3, hroots⟩ := Multiset.card_eq_three.mp hcard
  refine ⟨l1, l2, l3, ?_, ?_, ?_, ?_, ?_⟩
  · have htr : N.trace = (M.trace : ℂ) := by simp [N, Matrix.trace]
    rw [← htr, Matrix.trace_eq_sum_roots_charpoly N, hroots]; simp [add_assoc]
  · have heval := hsplits.eval_eq_prod_roots_of_monic N.charpoly_monic (-1 : ℂ)
    rw [Matrix.eval_charpoly] at heval
    have hmat : (Matrix.scalar (Fin 3)) (-1 : ℂ) - N = -((1 + M).map (algebraMap ℝ ℂ)) := by
      ext i j; simp only [N, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
        Matrix.neg_apply, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply]
      split_ifs <;> simp; ring
    have hdetL : ((Matrix.scalar (Fin 3)) (-1 : ℂ) - N).det = -((1 + M).det : ℂ) := by
      rw [hmat, Matrix.det_neg, Fintype.card_fin, ← RingHom.mapMatrix_apply,
        ← RingHom.map_det (algebraMap ℝ ℂ) (1 + M)]; norm_num
    have hdetR : (N.charpoly.roots.map fun a : ℂ ↦ -1 - a).prod =
        -((1 + l1) * (1 + l2) * (1 + l3)) := by
      rw [hroots]; simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.prod_cons, Multiset.prod_singleton]; ring
    rw [hdetL, hdetR] at heval; exact neg_inj.mp heval
  · exact norm_root_charpoly_le M (hroots ▸ Multiset.mem_cons_self l1 _)
  · exact norm_root_charpoly_le M (hroots ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self l2 _))
  · exact norm_root_charpoly_le M (hroots ▸ Multiset.mem_cons_of_mem
      (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self l3)))

private lemma norm_one_add_bounds {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (hr : r ≤ 1 / 2) :
    1 / 2 ≤ ‖1 + z‖ ∧ ‖1 + z‖ ≤ 3 / 2 := by
  have htri1 : ‖(1 : ℂ)‖ ≤ ‖1 + z‖ + ‖z‖ := by simpa using norm_sub_le (1 + z) z
  have htri2 := norm_add_le (1 : ℂ) z
  rw [norm_one] at htri1 htri2; exact ⟨by linarith, by linarith⟩

private lemma abs_det_one_add_mem_Icc_of_opNorm_le_half (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : ‖M.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 / 2) :
    |(1 + M).det| ∈ Set.Icc (1 / 8 : ℝ) (27 / 8) := by
  obtain ⟨l1, l2, l3, _, hdet, hl1, hl2, hl3⟩ := exists_roots_charpoly_fin_three M
  obtain ⟨h1_lo, h1_hi⟩ := norm_one_add_bounds hl1 hM
  obtain ⟨h2_lo, h2_hi⟩ := norm_one_add_bounds hl2 hM
  obtain ⟨h3_lo, h3_hi⟩ := norm_one_add_bounds hl3 hM
  have habs : |(1 + M).det| = ‖1 + l1‖ * ‖1 + l2‖ * ‖1 + l3‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hdet, norm_mul, norm_mul]
  rw [Set.mem_Icc, habs]
  have h12_lo : (1 / 4 : ℝ) ≤ ‖1 + l1‖ * ‖1 + l2‖ :=
    (mul_le_mul h1_lo h2_lo (by norm_num) (by positivity)).trans_eq' (by norm_num)
  have h12_hi : ‖1 + l1‖ * ‖1 + l2‖ ≤ 9 / 4 :=
    (mul_le_mul h1_hi h2_hi (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  exact ⟨(mul_le_mul h12_lo h3_lo (by norm_num) (by positivity)).trans_eq' (by norm_num),
    (mul_le_mul h12_hi h3_hi (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)⟩

private lemma toEuclideanLin_smul (t : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (t • M).toEuclideanLin.toContinuousLinearMap = t • M.toEuclideanLin.toContinuousLinearMap := by
  ext x i; simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

private lemma det_one_add_pos_of_opNorm_le_half (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : ‖M.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 / 2) : 0 < (1 + M).det := by
  have hne : (1 + M).det ≠ 0 := fun h0 ↦ by
    have hmem := (abs_det_one_add_mem_Icc_of_opNorm_le_half M hM).1
    rw [h0, abs_zero] at hmem; linarith
  by_contra! hle
  have hlt : (1 + M).det < 0 := lt_of_le_of_ne hle hne
  let g : ℝ → ℝ := fun t ↦ (1 + t • M).det
  have hgcont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    ((continuous_const.add (continuous_id.smul continuous_const)).matrix_det).continuousOn
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' zero_le_one hgcont
    (show (0 : ℝ) ∈ Set.Icc (g 1) (g 0) from ⟨by simpa [g] using hlt.le, by simp [g]⟩)
  have htM : ‖(t • M).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 / 2 := by
    rw [toEuclideanLin_smul, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_mul ht.2 hM (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have habs := (abs_det_one_add_mem_Icc_of_opNorm_le_half (t • M) htM).1
  change 1 / 8 ≤ |g t| at habs; rw [hgt, abs_zero] at habs; linarith

/-- Determinant range bound for a $3 \times 3$ perturbation of identity with operator norm at most
$1/2$: `(1 + M).det ∈ Set.Icc (1 / 8 : ℝ) (27 / 8)`. -/
theorem det_one_add_mem_Icc_of_opNorm_le_half {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : ‖M.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 / 2) :
    (1 + M).det ∈ Set.Icc (1 / 8 : ℝ) (27 / 8) :=
  abs_of_pos (det_one_add_pos_of_opNorm_le_half M hM) ▸
    abs_det_one_add_mem_Icc_of_opNorm_le_half M hM

/-- Quadratic determinant perturbation bound for a traceless $3 \times 3$ matrix $M$ with
operator norm at most $1/2$:
`|(1 + M).det - 1| ≤ 4 * ‖M.toEuclideanLin.toContinuousLinearMap‖ ^ 2`. -/
theorem abs_det_one_add_sub_one_le_of_trace_zero {M : Matrix (Fin 3) (Fin 3) ℝ} (htr : M.trace = 0)
    (hM : ‖M.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 / 2) :
    |(1 + M).det - 1| ≤ 4 * ‖M.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
  obtain ⟨l1, l2, l3, hsum, hdet, hl1, hl2, hl3⟩ := exists_roots_charpoly_fin_three M
  have hsum0 : l1 + l2 + l3 = 0 := by rw [← hsum, htr, Complex.ofReal_zero]
  have hpoly : ((1 + M).det : ℂ) - 1 = l1 * l2 + l1 * l3 + l2 * l3 + l1 * l2 * l3 := by
    rw [hdet]; linear_combination hsum0
  set r := ‖M.toEuclideanLin.toContinuousLinearMap‖; have hr0 : 0 ≤ r := norm_nonneg _
  have hr3 : r ^ 3 ≤ r ^ 2 := by
    rw [show r ^ 3 = r * r ^ 2 by ring]
    exact (mul_le_mul_of_nonneg_right (hM.trans (by norm_num)) (sq_nonneg r)).trans_eq (one_mul _)
  have htri : ‖l1 * l2 + l1 * l3 + l2 * l3 + l1 * l2 * l3‖ ≤
      ‖l1‖ * ‖l2‖ + ‖l1‖ * ‖l3‖ + ‖l2‖ * ‖l3‖ + ‖l1‖ * ‖l2‖ * ‖l3‖ := by
    have h1 := norm_add_le (l1 * l2 + l1 * l3 + l2 * l3) (l1 * l2 * l3)
    have h2 := norm_add_le (l1 * l2 + l1 * l3) (l2 * l3)
    have h3 := norm_add_le (l1 * l2) (l1 * l3); simp only [norm_mul] at h1 h2 h3; linarith
  have h12 : ‖l1‖ * ‖l2‖ ≤ r * r := mul_le_mul hl1 hl2 (norm_nonneg _) hr0
  have h13 : ‖l1‖ * ‖l3‖ ≤ r * r := mul_le_mul hl1 hl3 (norm_nonneg _) hr0
  have h23 : ‖l2‖ * ‖l3‖ ≤ r * r := mul_le_mul hl2 hl3 (norm_nonneg _) hr0
  have h123 : ‖l1‖ * ‖l2‖ * ‖l3‖ ≤ r * r * r :=
    mul_le_mul h12 hl3 (norm_nonneg _) (mul_nonneg hr0 hr0)
  have habs : |(1 + M).det - 1| = ‖((1 + M).det : ℂ) - 1‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]; simp
  rw [habs, hpoly]; linarith

/-- Lipschitz-type cube-root perturbation bound on `Set.Icc ((1 / 8 : ℝ) * V) ((27 / 8 : ℝ) * V)`:
for `0 < V`,
`|Real.signedCbrt d - Real.signedCbrt V| ≤ (4 / (7 * V ^ (2 / 3 : ℝ))) * |d - V|`. -/
theorem abs_signedCbrt_sub_le {V d : ℝ} (hV : 0 < V)
    (hd : d ∈ Set.Icc ((1 / 8 : ℝ) * V) ((27 / 8 : ℝ) * V)) :
    |Real.signedCbrt d - Real.signedCbrt V| ≤ (4 / (7 * V ^ (2 / 3 : ℝ))) * |d - V| := by
  set x := Real.signedCbrt d; set y := Real.signedCbrt V
  have hdpos : 0 < d := lt_of_lt_of_le (by positivity) hd.1
  have hxpos : 0 < x := Real.signedCbrt_pos_iff.mpr hdpos
  have hypos : 0 < y := Real.signedCbrt_pos_iff.mpr hV
  have hy_half : (1 / 2 : ℝ) * y ≤ x := by
    by_contra! hlt
    have hpow : x ^ 3 < ((1 / 2 : ℝ) * y) ^ 3 := (Odd.strictMono_pow (by decide : Odd 3)) hlt
    rw [Real.signedCbrt_pow_three] at hpow
    have hy3 : y ^ 3 = V := Real.signedCbrt_pow_three V; linarith [hd.1]
  have hy2 : y ^ 2 = V ^ (2 / 3 : ℝ) := by
    dsimp [y]
    rw [Real.signedCbrt_of_nonneg hV.le, ← Real.rpow_natCast, ← Real.rpow_mul hV.le]; norm_num
  have hx2 : (1 / 4 : ℝ) * y ^ 2 ≤ x ^ 2 :=
    (pow_le_pow_left₀ (by positivity) hy_half 2).trans_eq' (by ring)
  have hxy : (1 / 2 : ℝ) * y ^ 2 ≤ x * y :=
    (mul_le_mul_of_nonneg_right hy_half hypos.le).trans_eq' (by ring)
  have hdenom_ge : (7 / 4 : ℝ) * V ^ (2 / 3 : ℝ) ≤ x ^ 2 + x * y + y ^ 2 := by rw [← hy2]; linarith
  have hdenom_pos : 0 < x ^ 2 + x * y + y ^ 2 := by positivity
  have habs_diff : |d - V| = |x - y| * (x ^ 2 + x * y + y ^ 2) := by
    have hdiff : d - V = (x - y) * (x ^ 2 + x * y + y ^ 2) := by
      have hx3 : x ^ 3 = d := Real.signedCbrt_pow_three d
      have hy3 : y ^ 3 = V := Real.signedCbrt_pow_three V
      linear_combination -hx3 + hy3
    rw [hdiff, abs_mul, abs_of_pos hdenom_pos]
  calc |x - y| = |d - V| / (x ^ 2 + x * y + y ^ 2) := (eq_div_iff hdenom_pos.ne').mpr habs_diff.symm
    _ ≤ |d - V| / ((7 / 4 : ℝ) * V ^ (2 / 3 : ℝ)) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hdenom_ge
    _ = (4 / (7 * V ^ (2 / 3 : ℝ))) * |d - V| := by ring

private lemma opNorm_toEuclideanLin_le_frobenius {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) : ‖M.toEuclideanLin.toContinuousLinearMap‖ ≤ ‖M‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  change ‖M.toEuclideanLin x‖ ^ 2 ≤ (‖M‖ * ‖x‖) ^ 2
  rw [mul_pow, frobenius_norm_sq_real_eq_sum, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ by
    simpa [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) (fun j ↦ x j)

private lemma frobenius_norm_mul_le {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, frobenius_norm_sq_real_eq_sum, frobenius_norm_sq_real_eq_sum,
    frobenius_norm_sq_real_eq_sum, show (∑ i : n, ∑ j : p, B i j ^ 2) =
      ∑ k : p, ∑ j : n, B j k ^ 2 from Finset.sum_comm]
  calc ∑ i : m, ∑ k : p, (A * B) i k ^ 2
      ≤ ∑ i : m, ∑ k : p, (∑ j : n, A i j ^ 2) * (∑ j : n, B j k ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ by
          simpa [Matrix.mul_apply] using
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ B j k)
    _ = (∑ i : m, ∑ j : n, A i j ^ 2) * (∑ k : p, ∑ j : n, B j k ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- Step 2 determinant-range and Frobenius-norm perturbation bounds for volume-restoring scaling:
if `0 < V`, `A.det = V`, `‖A‖ ≤ M`, `‖reciprocalLattice A‖ ≤ M`, `0 ≤ α`, and
`α * ‖(transformedLatticeDir A Flatt).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 / 2`, then for
`Ainter = A + α • projectLatticeForce A Flatt`:
1. `Ainter.det ∈ Set.Icc ((1 / 8 : ℝ) * V) ((27 / 8 : ℝ) * V)`,
2. `‖scaleLattice V Ainter‖ ≤ 3 * M`, and
3. `‖scaleLattice V Ainter - Ainter‖ ≤ (48 / 7) * M ^ 3 * ‖Ainter - A‖ ^ 2`. -/
theorem norm_scaleLattice_sub_le {A Flatt : Matrix (Fin 3) (Fin 3) ℝ} {V M α : ℝ}
    (hV : 0 < V) (hdet : A.det = V) (hA : ‖A‖ ≤ M) (hB : ‖reciprocalLattice A‖ ≤ M)
    (hα : 0 ≤ α)
    (hstep : α * ‖(transformedLatticeDir A Flatt).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 / 2) :
    let Ainter := A + α • projectLatticeForce A Flatt
    Ainter.det ∈ Set.Icc ((1 / 8 : ℝ) * V) ((27 / 8 : ℝ) * V) ∧
      ‖scaleLattice V Ainter‖ ≤ 3 * M ∧
      ‖scaleLattice V Ainter - Ainter‖ ≤ (48 / 7) * M ^ 3 * ‖Ainter - A‖ ^ 2 := by
  intro Ainter
  have hAdet : A.det ≠ 0 := hdet.symm ▸ hV.ne'
  set N := α • transformedLatticeDir A Flatt
  have hAinter_eq : Ainter = A * (1 + N) := add_smul_projectLatticeForce_eq hAdet α Flatt
  have hN_tr : N.trace = 0 := by
    rw [Matrix.trace_smul, trace_transformedLatticeDir_eq_zero A Flatt, smul_zero]
  have hN_op : ‖N.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 / 2 := by
    rw [toEuclideanLin_smul, norm_smul, Real.norm_of_nonneg hα]; exact hstep
  have hdet_1N := det_one_add_mem_Icc_of_opNorm_le_half hN_op
  have hAinter_det : Ainter.det = V * (1 + N).det := by rw [hAinter_eq, Matrix.det_mul, hdet]
  have hdet_mem : Ainter.det ∈ Set.Icc ((1 / 8 : ℝ) * V) ((27 / 8 : ℝ) * V) := by
    rw [Set.mem_Icc, hAinter_det]
    exact ⟨(mul_le_mul_of_nonneg_left hdet_1N.1 hV.le).trans_eq' (mul_comm _ _),
      (mul_le_mul_of_nonneg_left hdet_1N.2 hV.le).trans_eq (mul_comm _ _)⟩
  have hM0 : 0 ≤ M := (norm_nonneg A).trans hA
  have hAinter_norm : ‖Ainter‖ ≤ (3 / 2 : ℝ) * M := by
    rw [hAinter_eq]
    have h1N_op : ‖(1 + N).toEuclideanLin.toContinuousLinearMap‖ ≤ 3 / 2 := by
      have hlin : (1 + N).toEuclideanLin.toContinuousLinearMap =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) +
            N.toEuclideanLin.toContinuousLinearMap := by
        ext x i; simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
      rw [hlin]
      exact (norm_add_le _ _).trans
        (by linarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3))])
    exact (Matrix.frobenius_norm_mul_le_mul_opNorm A (1 + N)).trans
      (mul_le_mul h1N_op hA (norm_nonneg A) (by norm_num))
  have hAinter_det_pos : 0 < Ainter.det := lt_of_lt_of_le (by positivity) hdet_mem.1
  have hcbrt_det_pos : 0 < Real.signedCbrt Ainter.det :=
    Real.signedCbrt_pos_iff.mpr hAinter_det_pos
  have hcbrt_lo : (1 / 2 : ℝ) * Real.signedCbrt V ≤ Real.signedCbrt Ainter.det := by
    by_contra! hlt
    have hpow := (Odd.strictMono_pow (by decide : Odd 3)) hlt
    dsimp only at hpow
    rw [Real.signedCbrt_pow_three] at hpow
    linarith [hdet_mem.1, Real.signedCbrt_pow_three V]
  have hscale_norm : ‖scaleLattice V Ainter‖ ≤ 3 * M := by
    have hratio_le : Real.signedCbrt (V / Ainter.det) ≤ 2 := by
      rw [Real.signedCbrt_div, div_le_iff₀ hcbrt_det_pos]; linarith
    rw [scaleLattice_def, norm_smul,
      Real.norm_of_nonneg (Real.signedCbrt_nonneg_iff.mpr (div_pos hV hAinter_det_pos).le)]
    exact (mul_le_mul hratio_le hAinter_norm (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have hdet_diff : |Ainter.det - V| ≤ 4 * V * M ^ 2 * ‖Ainter - A‖ ^ 2 := by
    have hN_frob : ‖N‖ ≤ M * ‖Ainter - A‖ := by
      dsimp [N]; rw [smul_transformedLatticeDir_eq_transpose_mul_sub A Flatt α]
      exact (frobenius_norm_mul_le _ _).trans
        (by rw [frobenius_norm_transpose_real]; exact mul_le_mul_of_nonneg_right hB (norm_nonneg _))
    have hN_sq : ‖N.toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤ M ^ 2 * ‖Ainter - A‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _)
        ((opNorm_toEuclideanLin_le_frobenius N).trans hN_frob) 2).trans_eq (mul_pow _ _ _)
    have h1N_diff := abs_det_one_add_sub_one_le_of_trace_zero hN_tr hN_op
    rw [hAinter_det, show V * (1 + N).det - V = V * ((1 + N).det - 1) by ring,
      abs_mul, abs_of_pos hV]
    nlinarith [hV.le]
  have hcbrt_diff : |Real.signedCbrt Ainter.det - Real.signedCbrt V| ≤
      (4 / (7 * V ^ (2 / 3 : ℝ))) * (4 * V * M ^ 2 * ‖Ainter - A‖ ^ 2) :=
    (abs_signedCbrt_sub_le hV hdet_mem).trans (mul_le_mul_of_nonneg_left hdet_diff (by positivity))
  have hAinter_div : ‖Ainter‖ / Real.signedCbrt Ainter.det ≤ 3 * M / Real.signedCbrt V :=
    (div_le_div₀ (by positivity) hAinter_norm
      (mul_pos (by norm_num) (Real.signedCbrt_pos_iff.mpr hV)) hcbrt_lo).trans_eq (by ring)
  have hnorm_sub : ‖scaleLattice V Ainter - Ainter‖ =
      |Real.signedCbrt Ainter.det - Real.signedCbrt V| *
        (‖Ainter‖ / Real.signedCbrt Ainter.det) := by
    rw [scaleLattice_def, Real.signedCbrt_div,
      show (Real.signedCbrt V / Real.signedCbrt Ainter.det) • Ainter - Ainter =
          ((Real.signedCbrt V - Real.signedCbrt Ainter.det) /
            Real.signedCbrt Ainter.det) • Ainter by
        ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        field_simp [hcbrt_det_pos.ne'],
      norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hcbrt_det_pos, abs_sub_comm]; ring
  refine ⟨hdet_mem, hscale_norm, ?_⟩
  rw [hnorm_sub]
  calc |Real.signedCbrt Ainter.det - Real.signedCbrt V| * (‖Ainter‖ / Real.signedCbrt Ainter.det)
      ≤ ((4 / (7 * V ^ (2 / 3 : ℝ))) * (4 * V * M ^ 2 * ‖Ainter - A‖ ^ 2)) *
          (3 * M / Real.signedCbrt V) :=
        mul_le_mul hcbrt_diff hAinter_div (by positivity) (by positivity)
    _ = (48 / 7) * (V / (V ^ (2 / 3 : ℝ) * Real.signedCbrt V)) * M ^ 3 * ‖Ainter - A‖ ^ 2 := by
        ring
    _ = (48 / 7) * M ^ 3 * ‖Ainter - A‖ ^ 2 := by
        rw [show V ^ (2 / 3 : ℝ) * Real.signedCbrt V = V by
          rw [Real.signedCbrt_of_nonneg hV.le, ← Real.rpow_add hV]; norm_num,
          div_self hV.ne', mul_one]

end ScalingAndDeterminantBounds

end Papers.arxiv_2405_02934
