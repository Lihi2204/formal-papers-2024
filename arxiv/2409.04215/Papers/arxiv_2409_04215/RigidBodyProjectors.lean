module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Broms, Alex H. Barnett, Anna-Karin
   Tornberg, "A Method of Fundamental Solutions for Large-Scale 3D Elastance and Mobility
   Problems", arXiv:2409.04215, https://arxiv.org/abs/2409.04215. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2409_04215.RigidBodyKinematics

/-!
# Rigid-Body Mobility Projectors, Minimum-Norm Completions, and Rotation Equivariance

This module formalizes, under standard Lean axioms, the single-body and multi-body rank-$6$
mobility projectors, minimum-norm force-torque completion vectors, rectangular rigid-body coupling
matrices, $\mathrm{SO}(3)$ transformation laws for congruent rotated particles, and explicit
three-dimensional proxy configurations for the Method of Fundamental Solutions (MFS) Stokes
mobility formulation of Broms, Barnett, and Tornberg (`arXiv:2409.04215`).

Building on the stacked multi-body block algebra, skew-symmetric cross-product operator, rigid-body
kinematics matrices `rigidBodyMatrix` and `multiRigidBodyMatrix`, and non-collinearity Gram theory
(`AreNonCollinear`, `rigidGram`) from `Papers.arxiv_2409_04215.RigidBodyKinematics`, this file
develops:

1. **Single-body and multi-body rank-$6$ mobility projectors**:
   For $N$ proxy source points $Y$ and reference center $c$, `mobilityProj Y c` represents
   $L^{(k)} = K_N^{(k)} ({K_N^{(k)}}^T K_N^{(k)})^{-1} {K_N^{(k)}}^T$, with multi-body
   block-diagonal counterpart `multiMobilityProj Y c`. Under `AreNonCollinear Y`, both
   `mobilityProj Y c` and its complement `1 - mobilityProj Y c` are symmetric, idempotent, and
   positive semidefinite, `mobilityProj Y c` has trace $6$ while `1 - mobilityProj Y c` has trace
   $3N - 6$, and `1 - mobilityProj Y c` projects proxy strength vectors onto the subspace of
   force-free and torque-free distributions $\ker({K_N^{(k)}}^T)$.
2. **Minimum-norm force-torque completion vectors**:
   `mobilityCompletion0 Y c F` (and `multiMobilityCompletion0 Y c F`) constructs
   $\lambda_0^{(k)} = K_N^{(k)} ({K_N^{(k)}}^T K_N^{(k)})^{-1} F^{(k)}$, proves that recompleted
   strength vectors $(I - L^{(k)})\lambda^{(k)} + \lambda_0^{(k)}$ impart exact net force and
   torque $F^{(k)}$, and establishes the orthogonal Euclidean Pythagorean decomposition proving
   that $\lambda_0^{(k)}$ is the unique minimum-Euclidean-norm vector satisfying
   ${K_N^{(k)}}^T \mu = F^{(k)}$.
3. **Rectangular rigid-body mobility coupling matrices**:
   `mobilityRect X Y c` (and `multiMobilityRect X Y c`) represents
   $L_r^{(k)} = K_M^{(k)} {K_N^{(k)}}^T \in \mathbb{R}^{3M \times 3N}$, which maps proxy strength
   vectors to collocation rigid-body velocities under the velocity closure ansatz
   $U^{(k)} = -{K_N^{(k)}}^T \lambda^{(k)}$ while annihilating $(I - L^{(k)})$ on the right.
4. **Block-diagonal rotation matrices, $\mathrm{SO}(3)$ transformation laws, and orientation
   separation**:
   `blockRotMatrix` and `rigidRotMatrix` lift $R \in \mathrm{SO}(3)$ to $O(3m)$ and $O(6)$,
   yielding the exact transformation identities for `rigidBodyMatrix`, `rigidGram`, `mobilityProj`,
   `mobilityCompletion0`, and `mobilityRect` across congruent rotated and translated particles,
   together with an explicit unit-ball non-collinear counterexample to the literal untransposed
   rotation formula and an explicit separation `mobilityProj (demoProxyXY r) 0 ≠
   mobilityProj (demoProxyXZ r c) c` between distinct particle orientations.

## Main declarations

* `Papers.arxiv_2409_04215.mobilityProj`, `Papers.arxiv_2409_04215.multiMobilityProj`,
  `Papers.arxiv_2409_04215.posSemidef_mobilityProj`,
  `Papers.arxiv_2409_04215.one_sub_mobilityProj_mulVec_eq_self_iff`,
  `Papers.arxiv_2409_04215.trace_mobilityProj`,
  `Papers.arxiv_2409_04215.trace_one_sub_mobilityProj`:
  single- and multi-body rank-$6$ mobility projectors and force-torque kernel characterizations.
* `Papers.arxiv_2409_04215.mobilityCompletion0`,
  `Papers.arxiv_2409_04215.multiMobilityCompletion0`,
  `Papers.arxiv_2409_04215.transpose_rigidBodyMatrix_mulVec_recompleted`,
  `Papers.arxiv_2409_04215.norm_sq_eq_mobilityCompletion0_add_sub`,
  `Papers.arxiv_2409_04215.norm_sq_mobilityCompletion0_le`,
  `Papers.arxiv_2409_04215.norm_eq_mobilityCompletion0_iff`:
  minimum-norm force-torque completion vectors and Euclidean optimality/uniqueness theorems.
* `Papers.arxiv_2409_04215.mobilityRect`, `Papers.arxiv_2409_04215.multiMobilityRect`,
  `Papers.arxiv_2409_04215.mobilityRect_mul_one_sub_mobilityProj`,
  `Papers.arxiv_2409_04215.mobilityRect_mul_mobilityProj`:
  rectangular rigid-body coupling matrices $L_r^{(k)}$ and projector absorption/annihilation laws.
* `Papers.arxiv_2409_04215.blockRotMatrix`, `Papers.arxiv_2409_04215.rigidRotMatrix`,
  `Papers.arxiv_2409_04215.rigidBodyMatrix_rotated`,
  `Papers.arxiv_2409_04215.rigidGram_rotated`,
  `Papers.arxiv_2409_04215.mobilityProj_rotated`,
  `Papers.arxiv_2409_04215.mobilityCompletion0_rotated`,
  `Papers.arxiv_2409_04215.mobilityRect_rotated`:
  proper-rotation transformation laws for congruent particles.
* `Papers.arxiv_2409_04215.rotX90`, `Papers.arxiv_2409_04215.demoProxyXY`,
  `Papers.arxiv_2409_04215.demoProxyXZ`,
  `Papers.arxiv_2409_04215.not_literal_rigidBodyMatrix_rot`,
  `Papers.arxiv_2409_04215.demoQuadVec`,
  `Papers.arxiv_2409_04215.mobilityProj_demoProxyXY_ne_demoProxyXZ`:
  explicit non-collinear proxy configurations inside open balls of radius $1$, counterexample to
  the literal untransposed rotation formula, and multi-orientation projector separation.

## Source correspondence

* Section 2.3, Remark 4, eq. (32) (`\label{congruent}`, `mfs_mobility.tex`, lines
  797–807): `blockRotMatrix`, `rigidRotMatrix`, `rigidBodyMatrix_rotated`, `rigidGram_rotated`,
  `mobilityProj_rotated`, `mobilityCompletion0_rotated`, `mobilityRect_rotated`,
  `not_literal_rigidBodyMatrix_rot`.
* Section 3.2, eq. (42) (`mfs_mobility.tex`, lines 989–1001): `mobilityProj`, `multiMobilityProj`,
  `posSemidef_mobilityProj`, `mobilityProj_mul_self`, `one_sub_mobilityProj_mul_self`,
  `transpose_rigidBodyMatrix_mulVec_one_sub_mobilityProj`, `trace_mobilityProj`,
  `trace_one_sub_mobilityProj`.
* Section 3.2, eqs. (43)–(46) (`mfs_mobility.tex`, lines 1002–1042): `mobilityCompletion0`,
  `multiMobilityCompletion0`, `transpose_rigidBodyMatrix_mulVec_mobilityCompletion0`,
  `transpose_rigidBodyMatrix_mulVec_recompleted`, `norm_sq_eq_mobilityCompletion0_add_sub`,
  `norm_sq_mobilityCompletion0_le`, `norm_eq_mobilityCompletion0_iff`.
* Section 3.2, eqs. (48)–(49) (`mfs_mobility.tex`, lines 1043–1062): `mobilityRect`,
  `multiMobilityRect`, `neg_mobilityRect_mulVec`, `mobilityRect_mul_one_sub_mobilityProj`,
  `mobilityRect_mul_mobilityProj`, `mobilityProj_demoProxyXY_ne_demoProxyXZ`.

## Formalization Notes

* In `arXiv:2409.04215` (`mfs_mobility.tex`, Section 2.3, Remark 4, lines 801–803, eq. (32)),
  the stacked rotation formulas swap the subscripts $M$ and $N$ on the block
  rotation matrices ($\boldsymbol{\mathcal{R}}_N^{(k)}$ vs. $\boldsymbol{\mathcal{R}}_M^{(k)}$),
  write $R_N^{(k)} K_M^{(0)} R_2^{(k)}$ on the $3M \times 6$ collocation matrix where the left
  factor must have dimension $3M \times 3M$, and omit the transpose on the right $6 \times 6$
  block-diagonal rotation factor $R_2^{(k)}$. Because each node row's translational block is
  $I_3 = R^{(k)} I_3 {R^{(k)}}^T$ and its rotational block satisfies
  $(R^{(k)} d)_\times = R^{(k)} (d)_\times {R^{(k)}}^T$ for $R^{(k)} \in \mathrm{SO}(3)$, the
  exact identities are $K_N^{(k)} = \boldsymbol{\mathcal{R}}_N^{(k)} K_N^{(0)}
  {\boldsymbol{\mathcal{R}}_2^{(k)}}^T$ and $K_M^{(k)} = \boldsymbol{\mathcal{R}}_M^{(k)} K_M^{(0)}
  {\boldsymbol{\mathcal{R}}_2^{(k)}}^T$ (`rigidBodyMatrix_rotated`), whereas right multiplication
  by $\boldsymbol{\mathcal{R}}_2^{(k)}$ without transpose produces $(R^{(k)})^2$ in the
  translational blocks (`not_literal_rigidBodyMatrix_rot`). Under rotation, the single-body
  projector transforms by $L^{(k)} = \boldsymbol{\mathcal{R}}_N^{(k)} L^{(0)}
  {\boldsymbol{\mathcal{R}}_N^{(k)}}^T$ (`mobilityProj_rotated`) and depends nontrivially on
  particle orientation (`mobilityProj_demoProxyXY_ne_demoProxyXZ`).
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2409_04215

/-! ### Single-body and multi-body rank-6 mobility projectors -/

/-- The `3N × 3N` single-body mobility projector `L = K_N (K_Nᵀ K_N)⁻¹ K_Nᵀ` onto the rigid-body
motion subspace on proxy source points `Y` with reference center `c`. -/
def mobilityProj {N : ℕ} (Y : Fin N → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ :=
  rigidBodyMatrix Y c * (rigidGram Y c)⁻¹ * (rigidBodyMatrix Y c)ᵀ

/-- Unfolding equation for `mobilityProj`. -/
theorem mobilityProj_def {N : ℕ} (Y : Fin N → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) :
    mobilityProj Y c =
      rigidBodyMatrix Y c * (rigidGram Y c)⁻¹ * (rigidBodyMatrix Y c)ᵀ := rfl

/-- `mobilityProj Y c` is unconditionally symmetric. -/
@[simp]
theorem transpose_mobilityProj {N : ℕ} (Y : Fin N → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) :
    (mobilityProj Y c)ᵀ = mobilityProj Y c := by
  rw [mobilityProj_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, transpose_rigidGram, Matrix.mul_assoc]

/-- The complementary mobility projector `1 - mobilityProj Y c` is unconditionally symmetric. -/
theorem transpose_one_sub_mobilityProj {N : ℕ} (Y : Fin N → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) :
    (1 - mobilityProj Y c)ᵀ = 1 - mobilityProj Y c := by
  rw [Matrix.transpose_sub, Matrix.transpose_one, transpose_mobilityProj]

/-- Simultaneous translation of proxy nodes `Y` and center `c` leaves `mobilityProj` invariant. -/
theorem mobilityProj_translate {N : ℕ} (Y : Fin N → EuclideanSpace ℝ (Fin 3))
    (c t : EuclideanSpace ℝ (Fin 3)) :
    mobilityProj (fun j ↦ t + Y j) (t + c) = mobilityProj Y c := by
  simp [mobilityProj, rigidBodyMatrix_translate, rigidGram_translate]

/-- Under `AreNonCollinear Y`, `mobilityProj Y c` acts as the identity on the columns of
`rigidBodyMatrix Y c`. -/
theorem mobilityProj_mul_rigidBodyMatrix {N : ℕ} {Y : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hY : AreNonCollinear Y) (c : EuclideanSpace ℝ (Fin 3)) :
    mobilityProj Y c * rigidBodyMatrix Y c = rigidBodyMatrix Y c := by
  rw [mobilityProj_def, Matrix.mul_assoc, ← rigidGram_def, Matrix.mul_assoc,
    inv_mul_rigidGram hY c, Matrix.mul_one]

/-- Under `AreNonCollinear Y`, `(rigidBodyMatrix Y c)ᵀ` absorbs `mobilityProj Y c` on the right. -/
theorem transpose_rigidBodyMatrix_mul_mobilityProj {N : ℕ} {Y : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hY : AreNonCollinear Y) (c : EuclideanSpace ℝ (Fin 3)) :
    (rigidBodyMatrix Y c)ᵀ * mobilityProj Y c = (rigidBodyMatrix Y c)ᵀ := by
  rw [mobilityProj_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← rigidGram_def,
    rigidGram_mul_inv hY c, Matrix.one_mul]

/-- Under `AreNonCollinear Y`, `mobilityProj Y c` is idempotent. -/
theorem mobilityProj_mul_self {N : ℕ} {Y : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hY : AreNonCollinear Y) (c : EuclideanSpace ℝ (Fin 3)) :
    mobilityProj Y c * mobilityProj Y c = mobilityProj Y c := by
  calc
    mobilityProj Y c * mobilityProj Y c
        = (mobilityProj Y c * rigidBodyMatrix Y c) * (rigidGram Y c)⁻¹ *
            (rigidBodyMatrix Y c)ᵀ := by
          simp only [mobilityProj_def, Matrix.mul_assoc]
    _ = mobilityProj Y c := by
          rw [mobilityProj_mul_rigidBodyMatrix hY c, mobilityProj_def]

/-- Under `AreNonCollinear Y`, `mobilityProj Y c` is positive semidefinite. -/
theorem posSemidef_mobilityProj {N : ℕ} {Y : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hY : AreNonCollinear Y) (c : EuclideanSpace ℝ (Fin 3)) :
    (mobilityProj Y c).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, transpose_mobilityProj,
    mobilityProj_mul_self hY c] using Matrix.posSemidef_conjTranspose_mul_self (mobilityProj Y c)

/-- Under `AreNonCollinear Y`, the complementary projector `1 - mobilityProj Y c` is idempotent. -/
theorem one_sub_mobilityProj_mul_self {N : ℕ} {Y : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hY : AreNonCollinear Y) (c : EuclideanSpace ℝ (Fin 3)) :
    (1 - mobilityProj Y c) * (1 - mobilityProj Y c) = 1 - mobilityProj Y c := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    mobilityProj_mul_self hY c, sub_self, sub_zero]

/-- Under `AreNonCollinear Y`, the complementary projector `1 - mobilityProj Y c` is positive
semidefinite. -/
theorem posSemidef_one_sub_mobilityProj {N : ℕ} {Y : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hY : AreNonCollinear Y) (c : EuclideanSpace ℝ (Fin 3)) :
    (1 - mobilityProj Y c).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (1 - mobilityProj Y c)
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, transpose_one_sub_mobilityProj,
    one_sub_mobilityProj_mul_self hY c] at h

/-- Under `AreNonCollinear Y`, `mobilityProj Y c` annihilates `1 - mobilityProj Y c` on the
right. -/
theorem mobilityProj_mul_one_sub_mobilityProj {N : ℕ} {Y : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hY : AreNonCollinear Y) (c : EuclideanSpace ℝ (Fin 3)) :
    mobilityProj Y c * (1 - mobilityProj Y c) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, mobilityProj_mul_self hY c, sub_self]

/-- Under `AreNonCollinear Y`, `1 - mobilityProj Y c` annihilates `mobilityProj Y c` on the
right. -/
theorem one_sub_mobilityProj_mul_mobilityProj {N : ℕ} {Y : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hY : AreNonCollinear Y) (c : EuclideanSpace ℝ (Fin 3)) :
    (1 - mobilityProj Y c) * mobilityProj Y c = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, mobilityProj_mul_self hY c, sub_self]

/-- Under `AreNonCollinear Y`, `(rigidBodyMatrix Y c)ᵀ` annihilates `1 - mobilityProj Y c` on the
right, so projected proxy vectors generate zero net force and torque. -/
theorem transpose_rigidBodyMatrix_mul_one_sub_mobilityProj {N : ℕ}
    {Y : Fin N → EuclideanSpace ℝ (Fin 3)} (hY : AreNonCollinear Y)
    (c : EuclideanSpace ℝ (Fin 3)) :
    (rigidBodyMatrix Y c)ᵀ * (1 - mobilityProj Y c) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, transpose_rigidBodyMatrix_mul_mobilityProj hY c, sub_self]

/-- Under `AreNonCollinear Y`, `1 - mobilityProj Y c` annihilates `rigidBodyMatrix Y c` on the
right. -/
theorem one_sub_mobilityProj_mul_rigidBodyMatrix {N : ℕ}
    {Y : Fin N → EuclideanSpace ℝ (Fin 3)} (hY : AreNonCollinear Y)
    (c : EuclideanSpace ℝ (Fin 3)) :
    (1 - mobilityProj Y c) * rigidBodyMatrix Y c = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, mobilityProj_mul_rigidBodyMatrix hY c, sub_self]

/-- Under `AreNonCollinear Y`, `(1 - mobilityProj Y c) *ᵥ lam` imparts zero net force and zero net
torque. -/
theorem transpose_rigidBodyMatrix_mulVec_one_sub_mobilityProj {N : ℕ}
    {Y : Fin N → EuclideanSpace ℝ (Fin 3)} (hY : AreNonCollinear Y)
    (c : EuclideanSpace ℝ (Fin 3)) (lam : Fin N × Fin 3 → ℝ) :
    (rigidBodyMatrix Y c)ᵀ *ᵥ ((1 - mobilityProj Y c) *ᵥ lam) = 0 := by
  rw [Matrix.mulVec_mulVec, transpose_rigidBodyMatrix_mul_one_sub_mobilityProj hY c,
    Matrix.zero_mulVec]

/-- Under `AreNonCollinear Y`, a proxy strength vector `μ` is fixed by `1 - mobilityProj Y c` if
and only if `μ` generates zero net force and zero net torque (`(rigidBodyMatrix Y c)ᵀ *ᵥ μ = 0`). -/
theorem one_sub_mobilityProj_mulVec_eq_self_iff {N : ℕ}
    {Y : Fin N → EuclideanSpace ℝ (Fin 3)} (hY : AreNonCollinear Y)
    (c : EuclideanSpace ℝ (Fin 3)) (μ : Fin N × Fin 3 → ℝ) :
    (1 - mobilityProj Y c) *ᵥ μ = μ ↔ (rigidBodyMatrix Y c)ᵀ *ᵥ μ = 0 := by
  constructor
  · intro h
    rw [← h]
    exact transpose_rigidBodyMatrix_mulVec_one_sub_mobilityProj hY c μ
  · intro hK
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, mobilityProj_def, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hK, Matrix.mulVec_zero,
      Matrix.mulVec_zero, sub_zero]

/-- Under `AreNonCollinear Y`, `mobilityProj Y c` annihilates `μ` if and only if
`(rigidBodyMatrix Y c)ᵀ *ᵥ μ = 0`. -/
theorem mobilityProj_mulVec_eq_zero_iff {N : ℕ}
    {Y : Fin N → EuclideanSpace ℝ (Fin 3)} (hY : AreNonCollinear Y)
    (c : EuclideanSpace ℝ (Fin 3)) (μ : Fin N × Fin 3 → ℝ) :
    mobilityProj Y c *ᵥ μ = 0 ↔ (rigidBodyMatrix Y c)ᵀ *ᵥ μ = 0 := by
  constructor
  · intro h
    have hK := congr_arg ((rigidBodyMatrix Y c)ᵀ *ᵥ ·) h
    rwa [Matrix.mulVec_mulVec, transpose_rigidBodyMatrix_mul_mobilityProj hY c,
      Matrix.mulVec_zero] at hK
  · intro hK
    rw [mobilityProj_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hK,
      Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- Under `AreNonCollinear Y`, `mobilityProj Y c` has trace `6` (and hence rank `6`). -/
theorem trace_mobilityProj {N : ℕ} {Y : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hY : AreNonCollinear Y) (c : EuclideanSpace ℝ (Fin 3)) :
    (mobilityProj Y c).trace = 6 := by
  rw [mobilityProj_def, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← rigidGram_def,
    rigidGram_mul_inv hY c, Matrix.trace_one]
  norm_num

/-- Under `AreNonCollinear Y`, the complementary projector `1 - mobilityProj Y c` has trace
`3 * (N : ℝ) - 6`. -/
theorem trace_one_sub_mobilityProj {N : ℕ} {Y : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hY : AreNonCollinear Y) (c : EuclideanSpace ℝ (Fin 3)) :
    (1 - mobilityProj Y c).trace = 3 * (N : ℝ) - 6 := by
  rw [Matrix.trace_sub, Matrix.trace_one, trace_mobilityProj hY c]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Multi-body block-diagonal mobility projector `L ∈ ℝ^{3NP × 3NP}` placing `mobilityProj (Y k)
(c k)` on each diagonal block `k : Fin P`. -/
def multiMobilityProj {P N : ℕ} (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 3))
    (c : Fin P → EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin P × (Fin N × Fin 3)) (Fin P × (Fin N × Fin 3)) ℝ :=
  blockDiagMatrix fun k ↦ mobilityProj (Y k) (c k)

/-- Unfolding equation for `multiMobilityProj`. -/
theorem multiMobilityProj_def {P N : ℕ} (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 3))
    (c : Fin P → EuclideanSpace ℝ (Fin 3)) :
    multiMobilityProj Y c = blockDiagMatrix fun k ↦ mobilityProj (Y k) (c k) := rfl

/-- Entrywise characterization of `multiMobilityProj Y c`. -/
@[simp, grind =]
theorem multiMobilityProj_apply {P N : ℕ} (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 3))
    (c : Fin P → EuclideanSpace ℝ (Fin 3))
    (k k' : Fin P) (row col : Fin N × Fin 3) :
    multiMobilityProj Y c (k, row) (k', col) =
      if k = k' then mobilityProj (Y k) (c k) row col else 0 := rfl

/-- The `k`-th body slice of `multiMobilityProj Y c *ᵥ lam` applies `mobilityProj (Y k) (c k)` to
`blockSlice lam k`. -/
@[simp]
theorem blockSlice_multiMobilityProj_mulVec {P N : ℕ}
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 3))
    (c : Fin P → EuclideanSpace ℝ (Fin 3))
    (lam : Fin P × (Fin N × Fin 3) → ℝ) (k : Fin P) :
    blockSlice (multiMobilityProj Y c *ᵥ lam) k =
      mobilityProj (Y k) (c k) *ᵥ blockSlice lam k :=
  blockSlice_blockDiagMatrix_mulVec (fun k ↦ mobilityProj (Y k) (c k)) lam k

/-- Expresses the complementary multi-body projector `1 - multiMobilityProj Y c` as the
block-diagonal matrix of per-body complements `1 - mobilityProj (Y k) (c k)`. -/
theorem one_sub_multiMobilityProj_eq_blockDiagMatrix {P N : ℕ}
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 3))
    (c : Fin P → EuclideanSpace ℝ (Fin 3)) :
    1 - multiMobilityProj Y c = blockDiagMatrix fun k ↦ 1 - mobilityProj (Y k) (c k) := by
  rw [multiMobilityProj_def, blockDiagMatrix_sub, blockDiagMatrix_one]

/-- The `k`-th body slice of `(1 - multiMobilityProj Y c) *ᵥ lam` applies
`1 - mobilityProj (Y k) (c k)` to `blockSlice lam k`. -/
@[simp]
theorem blockSlice_one_sub_multiMobilityProj_mulVec {P N : ℕ}
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 3))
    (c : Fin P → EuclideanSpace ℝ (Fin 3))
    (lam : Fin P × (Fin N × Fin 3) → ℝ) (k : Fin P) :
    blockSlice ((1 - multiMobilityProj Y c) *ᵥ lam) k =
      (1 - mobilityProj (Y k) (c k)) *ᵥ blockSlice lam k := by
  rw [one_sub_multiMobilityProj_eq_blockDiagMatrix, blockSlice_blockDiagMatrix_mulVec]

/-- Independent per-body translations `t k` leave `multiMobilityProj` unchanged. -/
theorem multiMobilityProj_translate {P N : ℕ}
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 3))
    (c t : Fin P → EuclideanSpace ℝ (Fin 3)) :
    multiMobilityProj (fun k j ↦ t k + Y k j) (fun k ↦ t k + c k) = multiMobilityProj Y c := by
  simp [multiMobilityProj, mobilityProj_translate]

/-- `multiMobilityProj Y c` is symmetric. -/
@[simp]
theorem transpose_multiMobilityProj {P N : ℕ}
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 3))
    (c : Fin P → EuclideanSpace ℝ (Fin 3)) :
    (multiMobilityProj Y c)ᵀ = multiMobilityProj Y c := by
  simp [multiMobilityProj_def]

/-- The complementary multi-body projector `1 - multiMobilityProj Y c` is symmetric. -/
theorem transpose_one_sub_multiMobilityProj {P N : ℕ}
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 3))
    (c : Fin P → EuclideanSpace ℝ (Fin 3)) :
    (1 - multiMobilityProj Y c)ᵀ = 1 - multiMobilityProj Y c := by
  rw [Matrix.transpose_sub, Matrix.transpose_one, transpose_multiMobilityProj]

/-- When every body's proxy configuration `Y k` is non-collinear, `multiMobilityProj Y c` is
idempotent. -/
theorem multiMobilityProj_mul_self {P N : ℕ}
    {Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 3)}
    (hY : ∀ k : Fin P, AreNonCollinear (Y k))
    (c : Fin P → EuclideanSpace ℝ (Fin 3)) :
    multiMobilityProj Y c * multiMobilityProj Y c = multiMobilityProj Y c := by
  rw [multiMobilityProj_def, blockDiagMatrix_mul]
  exact congr_arg blockDiagMatrix (funext fun k ↦ mobilityProj_mul_self (hY k) (c k))

/-- When every body's proxy configuration `Y k` is non-collinear, the complementary multi-body
projector `1 - multiMobilityProj Y c` is idempotent. -/
theorem one_sub_multiMobilityProj_mul_self {P N : ℕ}
    {Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 3)}
    (hY : ∀ k : Fin P, AreNonCollinear (Y k))
    (c : Fin P → EuclideanSpace ℝ (Fin 3)) :
    (1 - multiMobilityProj Y c) * (1 - multiMobilityProj Y c) = 1 - multiMobilityProj Y c := by
  rw [one_sub_multiMobilityProj_eq_blockDiagMatrix, blockDiagMatrix_mul]
  exact congr_arg blockDiagMatrix (funext fun k ↦ one_sub_mobilityProj_mul_self (hY k) (c k))

/-- When every body's proxy configuration `Y k` is non-collinear, `(multiRigidBodyMatrix Y c)ᵀ`
annihilates `1 - multiMobilityProj Y c` on the right. -/
theorem transpose_multiRigidBodyMatrix_mul_one_sub_multiMobilityProj {P N : ℕ}
    {Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 3)}
    (hY : ∀ k : Fin P, AreNonCollinear (Y k))
    (c : Fin P → EuclideanSpace ℝ (Fin 3)) :
    (multiRigidBodyMatrix Y c)ᵀ * (1 - multiMobilityProj Y c) = 0 := by
  rw [transpose_multiRigidBodyMatrix, one_sub_multiMobilityProj_eq_blockDiagMatrix,
    blockDiagMatrix_mul]
  convert blockDiagMatrix_zero with k
  exact transpose_rigidBodyMatrix_mul_one_sub_mobilityProj (hY k) (c k)

/-- When every body's proxy configuration `Y k` is non-collinear, applying
`1 - multiMobilityProj Y c` removes net force and torque from every body. -/
theorem transpose_multiRigidBodyMatrix_mulVec_one_sub_multiMobilityProj {P N : ℕ}
    {Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 3)}
    (hY : ∀ k : Fin P, AreNonCollinear (Y k))
    (c : Fin P → EuclideanSpace ℝ (Fin 3))
    (lam : Fin P × (Fin N × Fin 3) → ℝ) :
    (multiRigidBodyMatrix Y c)ᵀ *ᵥ ((1 - multiMobilityProj Y c) *ᵥ lam) = 0 := by
  rw [Matrix.mulVec_mulVec, transpose_multiRigidBodyMatrix_mul_one_sub_multiMobilityProj hY c,
    Matrix.zero_mulVec]

/-! ### Minimum-norm force-torque completion vectors -/

/-- The single-body proxy completion vector `λ_0 = K_N ((K_Nᵀ K_N)⁻¹ F)` imparting prescribed net
force-torque 6-vector `F` on proxy points `Y` with reference center `c`. -/
def mobilityCompletion0 {N : ℕ} (Y : Fin N → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) (F : Fin 3 ⊕ Fin 3 → ℝ) : Fin N × Fin 3 → ℝ :=
  rigidBodyMatrix Y c *ᵥ ((rigidGram Y c)⁻¹ *ᵥ F)

/-- Unfolding equation for `mobilityCompletion0`. -/
theorem mobilityCompletion0_def {N : ℕ} (Y : Fin N → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) (F : Fin 3 ⊕ Fin 3 → ℝ) :
    mobilityCompletion0 Y c F = rigidBodyMatrix Y c *ᵥ ((rigidGram Y c)⁻¹ *ᵥ F) := rfl

/-- Simultaneous translation of `Y` and `c` leaves `mobilityCompletion0` invariant. -/
theorem mobilityCompletion0_translate {N : ℕ} (Y : Fin N → EuclideanSpace ℝ (Fin 3))
    (c t : EuclideanSpace ℝ (Fin 3)) (F : Fin 3 ⊕ Fin 3 → ℝ) :
    mobilityCompletion0 (fun j ↦ t + Y j) (t + c) F = mobilityCompletion0 Y c F := by
  simp [mobilityCompletion0, rigidBodyMatrix_translate, rigidGram_translate]

/-- `mobilityCompletion0 Y c` maps zero force-torque data to the zero proxy strength vector. -/
@[simp]
theorem mobilityCompletion0_zero {N : ℕ} (Y : Fin N → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) :
    mobilityCompletion0 Y c 0 = 0 := by
  simp [mobilityCompletion0]

/-- `mobilityCompletion0 Y c` is additive in the force-torque 6-vector `F`. -/
theorem mobilityCompletion0_add {N : ℕ} (Y : Fin N → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) (F₁ F₂ : Fin 3 ⊕ Fin 3 → ℝ) :
    mobilityCompletion0 Y c (F₁ + F₂) =
      mobilityCompletion0 Y c F₁ + mobilityCompletion0 Y c F₂ := by
  simp [mobilityCompletion0, Matrix.mulVec_add]

/-- `mobilityCompletion0 Y c` commutes with subtraction in `F`. -/
theorem mobilityCompletion0_sub {N : ℕ} (Y : Fin N → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) (F₁ F₂ : Fin 3 ⊕ Fin 3 → ℝ) :
    mobilityCompletion0 Y c (F₁ - F₂) =
      mobilityCompletion0 Y c F₁ - mobilityCompletion0 Y c F₂ := by
  simp [mobilityCompletion0, Matrix.mulVec_sub]

/-- `mobilityCompletion0 Y c` commutes with negation in `F`. -/
theorem mobilityCompletion0_neg {N : ℕ} (Y : Fin N → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) (F : Fin 3 ⊕ Fin 3 → ℝ) :
    mobilityCompletion0 Y c (-F) = -mobilityCompletion0 Y c F := by
  simp [mobilityCompletion0, Matrix.mulVec_neg]

/-- `mobilityCompletion0 Y c` commutes with real scalar multiplication in `F`. -/
theorem mobilityCompletion0_smul {N : ℕ} (Y : Fin N → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) (a : ℝ) (F : Fin 3 ⊕ Fin 3 → ℝ) :
    mobilityCompletion0 Y c (a • F) = a • mobilityCompletion0 Y c F := by
  simp [mobilityCompletion0, Matrix.mulVec_smul]

/-- Applying `mobilityProj Y c` to `μ` evaluates `mobilityCompletion0 Y c` on the extracted net
force-torque vector `(rigidBodyMatrix Y c)ᵀ *ᵥ μ`. -/
theorem mobilityProj_mulVec_eq_mobilityCompletion0 {N : ℕ}
    (Y : Fin N → EuclideanSpace ℝ (Fin 3)) (c : EuclideanSpace ℝ (Fin 3))
    (μ : Fin N × Fin 3 → ℝ) :
    mobilityProj Y c *ᵥ μ = mobilityCompletion0 Y c ((rigidBodyMatrix Y c)ᵀ *ᵥ μ) := by
  simp only [mobilityProj_def, mobilityCompletion0_def, Matrix.mul_assoc, Matrix.mulVec_mulVec]

/-- Under `AreNonCollinear Y`, `mobilityCompletion0 Y c F` realizes the prescribed force-torque
data `F`. -/
theorem transpose_rigidBodyMatrix_mulVec_mobilityCompletion0 {N : ℕ}
    {Y : Fin N → EuclideanSpace ℝ (Fin 3)} (hY : AreNonCollinear Y)
    (c : EuclideanSpace ℝ (Fin 3)) (F : Fin 3 ⊕ Fin 3 → ℝ) :
    (rigidBodyMatrix Y c)ᵀ *ᵥ mobilityCompletion0 Y c F = F := by
  rw [mobilityCompletion0_def, Matrix.mulVec_mulVec, ← rigidGram_def, Matrix.mulVec_mulVec,
    rigidGram_mul_inv hY c, Matrix.one_mulVec]

/-- Under `AreNonCollinear Y`, `mobilityCompletion0 Y c F` is fixed by `mobilityProj Y c`. -/
theorem mobilityProj_mulVec_mobilityCompletion0 {N : ℕ}
    {Y : Fin N → EuclideanSpace ℝ (Fin 3)} (hY : AreNonCollinear Y)
    (c : EuclideanSpace ℝ (Fin 3)) (F : Fin 3 ⊕ Fin 3 → ℝ) :
    mobilityProj Y c *ᵥ mobilityCompletion0 Y c F = mobilityCompletion0 Y c F := by
  rw [mobilityCompletion0_def, Matrix.mulVec_mulVec, mobilityProj_mul_rigidBodyMatrix hY c]

/-- Under `AreNonCollinear Y`, `mobilityCompletion0 Y c F` is annihilated by the complementary
projector `1 - mobilityProj Y c`. -/
theorem one_sub_mobilityProj_mulVec_mobilityCompletion0 {N : ℕ}
    {Y : Fin N → EuclideanSpace ℝ (Fin 3)} (hY : AreNonCollinear Y)
    (c : EuclideanSpace ℝ (Fin 3)) (F : Fin 3 ⊕ Fin 3 → ℝ) :
    (1 - mobilityProj Y c) *ᵥ mobilityCompletion0 Y c F = 0 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, mobilityProj_mulVec_mobilityCompletion0 hY c F,
    sub_self]

/-- Under `AreNonCollinear Y`, the recompleted proxy strength vector
`(1 - mobilityProj Y c) *ᵥ lam + mobilityCompletion0 Y c F` imparts exact net force-torque `F`. -/
theorem transpose_rigidBodyMatrix_mulVec_recompleted {N : ℕ}
    {Y : Fin N → EuclideanSpace ℝ (Fin 3)} (hY : AreNonCollinear Y)
    (c : EuclideanSpace ℝ (Fin 3)) (F : Fin 3 ⊕ Fin 3 → ℝ) (lam : Fin N × Fin 3 → ℝ) :
    (rigidBodyMatrix Y c)ᵀ *ᵥ ((1 - mobilityProj Y c) *ᵥ lam + mobilityCompletion0 Y c F) = F := by
  rw [Matrix.mulVec_add, transpose_rigidBodyMatrix_mulVec_one_sub_mobilityProj hY c lam,
    transpose_rigidBodyMatrix_mulVec_mobilityCompletion0 hY c F, zero_add]

/-- Adjointness of `Aᵀ *ᵥ x` and `A *ᵥ y` with respect to the standard real dot product. -/
private theorem transpose_mulVec_dotProduct {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (x : I → ℝ) (y : J → ℝ) :
    (Aᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y) := by
  have h : Aᵀ *ᵥ x = x ᵥ* A := funext fun _ ↦ dotProduct_comm _ _
  rw [h, ← Matrix.dotProduct_mulVec]

/-- Orthogonal Euclidean Pythagorean identity for `mobilityCompletion0 Y c F`: under
`AreNonCollinear Y`, any proxy strength vector `μ` with `(rigidBodyMatrix Y c)ᵀ *ᵥ μ = F` satisfies
`‖μ‖₂² = ‖mobilityCompletion0 Y c F‖₂² + ‖μ - mobilityCompletion0 Y c F‖₂²`. -/
theorem norm_sq_eq_mobilityCompletion0_add_sub {N : ℕ}
    {Y : Fin N → EuclideanSpace ℝ (Fin 3)} (hY : AreNonCollinear Y)
    (c : EuclideanSpace ℝ (Fin 3)) {F : Fin 3 ⊕ Fin 3 → ℝ} {μ : Fin N × Fin 3 → ℝ}
    (hμ : (rigidBodyMatrix Y c)ᵀ *ᵥ μ = F) :
    ‖WithLp.toLp 2 μ‖ ^ 2 =
      ‖WithLp.toLp 2 (mobilityCompletion0 Y c F)‖ ^ 2 +
        ‖WithLp.toLp 2 (μ - mobilityCompletion0 Y c F)‖ ^ 2 := by
  let lam0 := mobilityCompletion0 Y c F
  let r := μ - lam0
  have hKr : (rigidBodyMatrix Y c)ᵀ *ᵥ r = 0 := by
    rw [Matrix.mulVec_sub, hμ, transpose_rigidBodyMatrix_mulVec_mobilityCompletion0 hY c F,
      sub_self]
  have horth : ∑ idx : Fin N × Fin 3, lam0 idx * r idx = 0 := by
    calc
      ∑ idx : Fin N × Fin 3, lam0 idx * r idx
          = r ⬝ᵥ (rigidBodyMatrix Y c *ᵥ ((rigidGram Y c)⁻¹ *ᵥ F)) :=
            dotProduct_comm lam0 r
      _ = ((rigidBodyMatrix Y c)ᵀ *ᵥ r) ⬝ᵥ ((rigidGram Y c)⁻¹ *ᵥ F) :=
            (transpose_mulVec_dotProduct (rigidBodyMatrix Y c) r _).symm
      _ = 0 := by rw [hKr, zero_dotProduct]
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  have hpt : ∀ idx : Fin N × Fin 3,
      (μ idx) ^ 2 = (lam0 idx) ^ 2 + (r idx) ^ 2 + 2 * (lam0 idx * r idx) := by
    intro idx
    have hμi : μ idx = lam0 idx + r idx := by simp [r]
    rw [hμi]; ring
  calc
    ∑ idx : Fin N × Fin 3, (WithLp.toLp 2 μ idx) ^ 2
        = ∑ idx : Fin N × Fin 3, ((lam0 idx) ^ 2 + (r idx) ^ 2 + 2 * (lam0 idx * r idx)) :=
          Finset.sum_congr rfl fun idx _ ↦ hpt idx
    _ = (∑ idx : Fin N × Fin 3, (lam0 idx) ^ 2 + ∑ idx : Fin N × Fin 3, (r idx) ^ 2) +
          2 * ∑ idx : Fin N × Fin 3, lam0 idx * r idx := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = ∑ idx : Fin N × Fin 3, (WithLp.toLp 2 lam0 idx) ^ 2 +
          ∑ idx : Fin N × Fin 3, (WithLp.toLp 2 r idx) ^ 2 := by
          rw [horth, mul_zero, add_zero]

/-- Among all proxy strength vectors `μ` realizing net force-torque `F`, `mobilityCompletion0 Y c F`
minimizes the squared Euclidean norm `‖WithLp.toLp 2 μ‖ ^ 2`. -/
theorem norm_sq_mobilityCompletion0_le {N : ℕ}
    {Y : Fin N → EuclideanSpace ℝ (Fin 3)} (hY : AreNonCollinear Y)
    (c : EuclideanSpace ℝ (Fin 3)) {F : Fin 3 ⊕ Fin 3 → ℝ} {μ : Fin N × Fin 3 → ℝ}
    (hμ : (rigidBodyMatrix Y c)ᵀ *ᵥ μ = F) :
    ‖WithLp.toLp 2 (mobilityCompletion0 Y c F)‖ ^ 2 ≤ ‖WithLp.toLp 2 μ‖ ^ 2 := by
  rw [norm_sq_eq_mobilityCompletion0_add_sub hY c hμ]
  linarith [sq_nonneg ‖WithLp.toLp 2 (μ - mobilityCompletion0 Y c F)‖]

/-- Uniqueness of the minimum-norm completion vector: under `AreNonCollinear Y`, a proxy strength
vector `μ` satisfying `(rigidBodyMatrix Y c)ᵀ *ᵥ μ = F` attains the minimum Euclidean norm if and
only if `μ = mobilityCompletion0 Y c F`. -/
theorem norm_eq_mobilityCompletion0_iff {N : ℕ}
    {Y : Fin N → EuclideanSpace ℝ (Fin 3)} (hY : AreNonCollinear Y)
    (c : EuclideanSpace ℝ (Fin 3)) {F : Fin 3 ⊕ Fin 3 → ℝ} {μ : Fin N × Fin 3 → ℝ}
    (hμ : (rigidBodyMatrix Y c)ᵀ *ᵥ μ = F) :
    ‖WithLp.toLp 2 μ‖ = ‖WithLp.toLp 2 (mobilityCompletion0 Y c F)‖ ↔
      μ = mobilityCompletion0 Y c F := by
  constructor
  · intro hnorm
    have hsq := norm_sq_eq_mobilityCompletion0_add_sub hY c hμ
    rw [hnorm] at hsq
    have hsub_sq : ‖WithLp.toLp 2 (μ - mobilityCompletion0 Y c F)‖ ^ 2 = 0 := by linarith
    have hsub_zero : WithLp.toLp 2 (μ - mobilityCompletion0 Y c F) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hsub_sq)
    exact sub_eq_zero.mp (congr_arg WithLp.ofLp hsub_zero)
  · rintro rfl; rfl

/-- Multi-body stacked force-torque completion vector assembling `mobilityCompletion0 (Y k) (c k)
(blockSlice F k)` across all `P` particles. -/
def multiMobilityCompletion0 {P N : ℕ} (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 3))
    (c : Fin P → EuclideanSpace ℝ (Fin 3)) (F : Fin P × (Fin 3 ⊕ Fin 3) → ℝ) :
    Fin P × (Fin N × Fin 3) → ℝ :=
  ofBlockSlices fun k ↦ mobilityCompletion0 (Y k) (c k) (blockSlice F k)

/-- Unfolding equation for `multiMobilityCompletion0`. -/
theorem multiMobilityCompletion0_def {P N : ℕ} (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 3))
    (c : Fin P → EuclideanSpace ℝ (Fin 3)) (F : Fin P × (Fin 3 ⊕ Fin 3) → ℝ) :
    multiMobilityCompletion0 Y c F =
      ofBlockSlices fun k ↦ mobilityCompletion0 (Y k) (c k) (blockSlice F k) := rfl

/-- The `k`-th body slice of `multiMobilityCompletion0 Y c F` is
`mobilityCompletion0 (Y k) (c k) (blockSlice F k)`. -/
@[simp]
theorem blockSlice_multiMobilityCompletion0 {P N : ℕ}
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 3))
    (c : Fin P → EuclideanSpace ℝ (Fin 3)) (F : Fin P × (Fin 3 ⊕ Fin 3) → ℝ) (k : Fin P) :
    blockSlice (multiMobilityCompletion0 Y c F) k =
      mobilityCompletion0 (Y k) (c k) (blockSlice F k) := rfl

/-- Independent per-body translations `t k` leave `multiMobilityCompletion0` unchanged. -/
theorem multiMobilityCompletion0_translate {P N : ℕ}
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 3))
    (c t : Fin P → EuclideanSpace ℝ (Fin 3)) (F : Fin P × (Fin 3 ⊕ Fin 3) → ℝ) :
    multiMobilityCompletion0 (fun k j ↦ t k + Y k j) (fun k ↦ t k + c k) F =
      multiMobilityCompletion0 Y c F := by
  refine blockVec_ext fun k ↦ ?_
  simp [mobilityCompletion0_translate]

/-- `multiMobilityCompletion0 Y c` maps zero multi-body force-torque data to zero. -/
@[simp]
theorem multiMobilityCompletion0_zero {P N : ℕ}
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 3))
    (c : Fin P → EuclideanSpace ℝ (Fin 3)) :
    multiMobilityCompletion0 Y c 0 = 0 := by
  refine blockVec_ext fun k ↦ by simp

/-- `multiMobilityCompletion0 Y c` is additive in the stacked force-torque vector `F`. -/
theorem multiMobilityCompletion0_add {P N : ℕ}
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 3))
    (c : Fin P → EuclideanSpace ℝ (Fin 3)) (F₁ F₂ : Fin P × (Fin 3 ⊕ Fin 3) → ℝ) :
    multiMobilityCompletion0 Y c (F₁ + F₂) =
      multiMobilityCompletion0 Y c F₁ + multiMobilityCompletion0 Y c F₂ := by
  refine blockVec_ext fun k ↦ ?_
  simp [blockSlice_add, mobilityCompletion0_add]

/-- `multiMobilityCompletion0 Y c` commutes with real scalar multiplication in `F`. -/
theorem multiMobilityCompletion0_smul {P N : ℕ}
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 3))
    (c : Fin P → EuclideanSpace ℝ (Fin 3)) (a : ℝ) (F : Fin P × (Fin 3 ⊕ Fin 3) → ℝ) :
    multiMobilityCompletion0 Y c (a • F) = a • multiMobilityCompletion0 Y c F := by
  refine blockVec_ext fun k ↦ ?_
  simp [blockSlice_smul, mobilityCompletion0_smul]

/-- Applying `multiMobilityProj Y c` to `μ` evaluates `multiMobilityCompletion0 Y c` on the
extracted multi-body force-torque vector `(multiRigidBodyMatrix Y c)ᵀ *ᵥ μ`. -/
theorem multiMobilityProj_mulVec_eq_multiMobilityCompletion0 {P N : ℕ}
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 3))
    (c : Fin P → EuclideanSpace ℝ (Fin 3)) (μ : Fin P × (Fin N × Fin 3) → ℝ) :
    multiMobilityProj Y c *ᵥ μ =
      multiMobilityCompletion0 Y c ((multiRigidBodyMatrix Y c)ᵀ *ᵥ μ) := by
  refine blockVec_ext fun k ↦ ?_
  simp [mobilityProj_mulVec_eq_mobilityCompletion0]

/-- When every body's proxy configuration `Y k` is non-collinear, `multiMobilityCompletion0 Y c F`
realizes the prescribed multi-body force-torque vector `F`. -/
theorem transpose_multiRigidBodyMatrix_mulVec_multiMobilityCompletion0 {P N : ℕ}
    {Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 3)}
    (hY : ∀ k : Fin P, AreNonCollinear (Y k))
    (c : Fin P → EuclideanSpace ℝ (Fin 3)) (F : Fin P × (Fin 3 ⊕ Fin 3) → ℝ) :
    (multiRigidBodyMatrix Y c)ᵀ *ᵥ multiMobilityCompletion0 Y c F = F := by
  refine blockVec_ext fun k ↦ ?_
  simp [transpose_rigidBodyMatrix_mulVec_mobilityCompletion0 (hY k) (c k)]

/-- When every body's proxy configuration `Y k` is non-collinear, `multiMobilityCompletion0 Y c F`
is fixed by `multiMobilityProj Y c`. -/
theorem multiMobilityProj_mulVec_multiMobilityCompletion0 {P N : ℕ}
    {Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 3)}
    (hY : ∀ k : Fin P, AreNonCollinear (Y k))
    (c : Fin P → EuclideanSpace ℝ (Fin 3)) (F : Fin P × (Fin 3 ⊕ Fin 3) → ℝ) :
    multiMobilityProj Y c *ᵥ multiMobilityCompletion0 Y c F = multiMobilityCompletion0 Y c F := by
  refine blockVec_ext fun k ↦ ?_
  simp [mobilityProj_mulVec_mobilityCompletion0 (hY k) (c k)]

/-- When every body's proxy configuration `Y k` is non-collinear, `multiMobilityCompletion0 Y c F`
is annihilated by `1 - multiMobilityProj Y c`. -/
theorem one_sub_multiMobilityProj_mulVec_multiMobilityCompletion0 {P N : ℕ}
    {Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 3)}
    (hY : ∀ k : Fin P, AreNonCollinear (Y k))
    (c : Fin P → EuclideanSpace ℝ (Fin 3)) (F : Fin P × (Fin 3 ⊕ Fin 3) → ℝ) :
    (1 - multiMobilityProj Y c) *ᵥ multiMobilityCompletion0 Y c F = 0 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec,
    multiMobilityProj_mulVec_multiMobilityCompletion0 hY c F, sub_self]

/-- When every body's proxy configuration `Y k` is non-collinear, the recompleted multi-body proxy
strength vector `(1 - multiMobilityProj Y c) *ᵥ lam + multiMobilityCompletion0 Y c F` imparts exact
net forces and torques `F` across all `P` bodies. -/
theorem transpose_multiRigidBodyMatrix_mulVec_recompleted {P N : ℕ}
    {Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 3)}
    (hY : ∀ k : Fin P, AreNonCollinear (Y k))
    (c : Fin P → EuclideanSpace ℝ (Fin 3)) (F : Fin P × (Fin 3 ⊕ Fin 3) → ℝ)
    (lam : Fin P × (Fin N × Fin 3) → ℝ) :
    (multiRigidBodyMatrix Y c)ᵀ *ᵥ
        ((1 - multiMobilityProj Y c) *ᵥ lam + multiMobilityCompletion0 Y c F) = F := by
  rw [Matrix.mulVec_add, transpose_multiRigidBodyMatrix_mulVec_one_sub_multiMobilityProj hY c lam,
    transpose_multiRigidBodyMatrix_mulVec_multiMobilityCompletion0 hY c F, zero_add]

/-! ### Rectangular rigid-body mobility coupling matrices -/

/-- Rectangular `3M × 3N` rigid-body mobility coupling matrix `L_r = K_M K_Nᵀ` between collocation
nodes `X` and proxy source nodes `Y` with common reference center `c`. -/
def mobilityRect {M N : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin 3))
    (Y : Fin N → EuclideanSpace ℝ (Fin 3)) (c : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin M × Fin 3) (Fin N × Fin 3) ℝ :=
  rigidBodyMatrix X c * (rigidBodyMatrix Y c)ᵀ

/-- Unfolding equation for `mobilityRect`. -/
theorem mobilityRect_def {M N : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin 3))
    (Y : Fin N → EuclideanSpace ℝ (Fin 3)) (c : EuclideanSpace ℝ (Fin 3)) :
    mobilityRect X Y c = rigidBodyMatrix X c * (rigidBodyMatrix Y c)ᵀ := rfl

/-- Transposing `mobilityRect X Y c` swaps collocation nodes `X` and proxy nodes `Y`. -/
@[simp]
theorem transpose_mobilityRect {M N : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin 3))
    (Y : Fin N → EuclideanSpace ℝ (Fin 3)) (c : EuclideanSpace ℝ (Fin 3)) :
    (mobilityRect X Y c)ᵀ = mobilityRect Y X c := by
  simp [mobilityRect, Matrix.transpose_mul]

/-- Simultaneous translation of `X`, `Y`, and `c` leaves `mobilityRect` invariant. -/
theorem mobilityRect_translate {M N : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin 3))
    (Y : Fin N → EuclideanSpace ℝ (Fin 3)) (c t : EuclideanSpace ℝ (Fin 3)) :
    mobilityRect (fun i ↦ t + X i) (fun j ↦ t + Y j) (t + c) = mobilityRect X Y c := by
  simp [mobilityRect, rigidBodyMatrix_translate]

/-- Applying `mobilityRect X Y c` to `lam` evaluates `rigidBodyMatrix X c` on
`(rigidBodyMatrix Y c)ᵀ *ᵥ lam`. -/
theorem mobilityRect_mulVec {M N : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin 3))
    (Y : Fin N → EuclideanSpace ℝ (Fin 3)) (c : EuclideanSpace ℝ (Fin 3))
    (lam : Fin N × Fin 3 → ℝ) :
    mobilityRect X Y c *ᵥ lam = rigidBodyMatrix X c *ᵥ ((rigidBodyMatrix Y c)ᵀ *ᵥ lam) := by
  rw [mobilityRect_def, Matrix.mulVec_mulVec]

/-- Applying `-mobilityRect X Y c` to `lam` evaluates rigid-body surface velocities on `X` for the
extracted velocity ansatz `U = -(rigidBodyMatrix Y c)ᵀ *ᵥ lam`. -/
theorem neg_mobilityRect_mulVec {M N : ℕ} (X : Fin M → EuclideanSpace ℝ (Fin 3))
    (Y : Fin N → EuclideanSpace ℝ (Fin 3)) (c : EuclideanSpace ℝ (Fin 3))
    (lam : Fin N × Fin 3 → ℝ) :
    -(mobilityRect X Y c *ᵥ lam) =
      rigidBodyMatrix X c *ᵥ (-((rigidBodyMatrix Y c)ᵀ *ᵥ lam)) := by
  rw [mobilityRect_mulVec, Matrix.mulVec_neg]

/-- Under `AreNonCollinear Y`, `mobilityRect X Y c` absorbs `mobilityProj Y c` on the right. -/
theorem mobilityRect_mul_mobilityProj {M N : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin 3)) {Y : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hY : AreNonCollinear Y) (c : EuclideanSpace ℝ (Fin 3)) :
    mobilityRect X Y c * mobilityProj Y c = mobilityRect X Y c := by
  rw [mobilityRect_def, Matrix.mul_assoc, transpose_rigidBodyMatrix_mul_mobilityProj hY c]

/-- Under `AreNonCollinear Y`, `mobilityRect X Y c` annihilates `1 - mobilityProj Y c` on the
right. -/
theorem mobilityRect_mul_one_sub_mobilityProj {M N : ℕ}
    (X : Fin M → EuclideanSpace ℝ (Fin 3)) {Y : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hY : AreNonCollinear Y) (c : EuclideanSpace ℝ (Fin 3)) :
    mobilityRect X Y c * (1 - mobilityProj Y c) = 0 := by
  rw [mobilityRect_def, Matrix.mul_assoc,
    transpose_rigidBodyMatrix_mul_one_sub_mobilityProj hY c, Matrix.mul_zero]

/-- Multi-body block-diagonal rectangular coupling matrix `L_r ∈ ℝ^{3MP × 3NP}` placing
`mobilityRect (X k) (Y k) (c k)` on each diagonal block `k : Fin P`. -/
def multiMobilityRect {P M N : ℕ} (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 3))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 3))
    (c : Fin P → EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin P × (Fin M × Fin 3)) (Fin P × (Fin N × Fin 3)) ℝ :=
  blockDiagMatrix fun k ↦ mobilityRect (X k) (Y k) (c k)

/-- Unfolding equation for `multiMobilityRect`. -/
theorem multiMobilityRect_def {P M N : ℕ} (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 3))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 3))
    (c : Fin P → EuclideanSpace ℝ (Fin 3)) :
    multiMobilityRect X Y c = blockDiagMatrix fun k ↦ mobilityRect (X k) (Y k) (c k) := rfl

/-- Entrywise characterization of `multiMobilityRect X Y c`. -/
@[simp, grind =]
theorem multiMobilityRect_apply {P M N : ℕ} (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 3))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 3))
    (c : Fin P → EuclideanSpace ℝ (Fin 3))
    (k k' : Fin P) (row : Fin M × Fin 3) (col : Fin N × Fin 3) :
    multiMobilityRect X Y c (k, row) (k', col) =
      if k = k' then mobilityRect (X k) (Y k) (c k) row col else 0 := rfl

/-- The `k`-th body slice of `multiMobilityRect X Y c *ᵥ lam` applies
`mobilityRect (X k) (Y k) (c k)` to `blockSlice lam k`. -/
@[simp]
theorem blockSlice_multiMobilityRect_mulVec {P M N : ℕ}
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 3))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 3))
    (c : Fin P → EuclideanSpace ℝ (Fin 3))
    (lam : Fin P × (Fin N × Fin 3) → ℝ) (k : Fin P) :
    blockSlice (multiMobilityRect X Y c *ᵥ lam) k =
      mobilityRect (X k) (Y k) (c k) *ᵥ blockSlice lam k :=
  blockSlice_blockDiagMatrix_mulVec (fun k ↦ mobilityRect (X k) (Y k) (c k)) lam k

/-- `multiMobilityRect X Y c` factors globally as
`multiRigidBodyMatrix X c * (multiRigidBodyMatrix Y c)ᵀ`. -/
theorem multiMobilityRect_eq_mul_transpose {P M N : ℕ}
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 3))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 3))
    (c : Fin P → EuclideanSpace ℝ (Fin 3)) :
    multiMobilityRect X Y c = multiRigidBodyMatrix X c * (multiRigidBodyMatrix Y c)ᵀ := by
  rw [multiMobilityRect_def, multiRigidBodyMatrix_def, transpose_multiRigidBodyMatrix,
    blockDiagMatrix_mul]
  rfl

/-- Transposing `multiMobilityRect X Y c` swaps `X` and `Y`. -/
@[simp]
theorem transpose_multiMobilityRect {P M N : ℕ}
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 3))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 3))
    (c : Fin P → EuclideanSpace ℝ (Fin 3)) :
    (multiMobilityRect X Y c)ᵀ = multiMobilityRect Y X c := by
  simp [multiMobilityRect_def]

/-- Independent per-body translations `t k` leave `multiMobilityRect` unchanged. -/
theorem multiMobilityRect_translate {P M N : ℕ}
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 3))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 3))
    (c t : Fin P → EuclideanSpace ℝ (Fin 3)) :
    multiMobilityRect (fun k i ↦ t k + X k i) (fun k j ↦ t k + Y k j) (fun k ↦ t k + c k) =
      multiMobilityRect X Y c := by
  simp [multiMobilityRect, mobilityRect_translate]

/-- Applying `-multiMobilityRect X Y c` to `lam` evaluates `multiRigidBodyMatrix X c` on the
extracted global rigid-body velocity vector `-((multiRigidBodyMatrix Y c)ᵀ *ᵥ lam)`. -/
theorem neg_multiMobilityRect_mulVec {P M N : ℕ}
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 3))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 3))
    (c : Fin P → EuclideanSpace ℝ (Fin 3))
    (lam : Fin P × (Fin N × Fin 3) → ℝ) :
    -(multiMobilityRect X Y c *ᵥ lam) =
      multiRigidBodyMatrix X c *ᵥ (-((multiRigidBodyMatrix Y c)ᵀ *ᵥ lam)) := by
  rw [multiMobilityRect_eq_mul_transpose, ← Matrix.mulVec_mulVec, Matrix.mulVec_neg]

/-- When every body's proxy configuration `Y k` is non-collinear, `multiMobilityRect X Y c` absorbs
`multiMobilityProj Y c` on the right. -/
theorem multiMobilityRect_mul_multiMobilityProj {P M N : ℕ}
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 3))
    {Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 3)}
    (hY : ∀ k : Fin P, AreNonCollinear (Y k))
    (c : Fin P → EuclideanSpace ℝ (Fin 3)) :
    multiMobilityRect X Y c * multiMobilityProj Y c = multiMobilityRect X Y c := by
  rw [multiMobilityRect_def, multiMobilityProj_def, blockDiagMatrix_mul]
  exact congr_arg blockDiagMatrix (funext fun k ↦ mobilityRect_mul_mobilityProj (X k) (hY k) (c k))

/-- When every body's proxy configuration `Y k` is non-collinear, `multiMobilityRect X Y c`
annihilates `1 - multiMobilityProj Y c` on the right. -/
theorem multiMobilityRect_mul_one_sub_multiMobilityProj {P M N : ℕ}
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 3))
    {Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 3)}
    (hY : ∀ k : Fin P, AreNonCollinear (Y k))
    (c : Fin P → EuclideanSpace ℝ (Fin 3)) :
    multiMobilityRect X Y c * (1 - multiMobilityProj Y c) = 0 := by
  rw [multiMobilityRect_def, one_sub_multiMobilityProj_eq_blockDiagMatrix, blockDiagMatrix_mul]
  convert blockDiagMatrix_zero with k
  exact mobilityRect_mul_one_sub_mobilityProj (X k) (hY k) (c k)

/-! ### Block-diagonal rotation matrices, transformation laws, and orientation separation -/

/-- Block-diagonal `3m × 3m` matrix placing a `3 × 3` matrix `R` on each of the `m` node blocks. -/
def blockRotMatrix (m : ℕ) (R : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℝ :=
  Matrix.of fun (i, α) (j, β) ↦ if i = j then R α β else 0

/-- Unfolding equation for `blockRotMatrix`. -/
theorem blockRotMatrix_def (m : ℕ) (R : Matrix (Fin 3) (Fin 3) ℝ) :
    blockRotMatrix m R = Matrix.of fun (i, α) (j, β) ↦ if i = j then R α β else 0 := rfl

/-- Entry formula for `blockRotMatrix m R`. -/
@[simp, grind =]
theorem blockRotMatrix_apply (m : ℕ) (R : Matrix (Fin 3) (Fin 3) ℝ)
    (i j : Fin m) (α β : Fin 3) :
    blockRotMatrix m R (i, α) (j, β) = if i = j then R α β else 0 := rfl

/-- `blockRotMatrix m R` coincides with `blockDiagMatrix` of the constant family `fun _ ↦ R`. -/
theorem blockRotMatrix_eq_blockDiagMatrix (m : ℕ) (R : Matrix (Fin 3) (Fin 3) ℝ) :
    blockRotMatrix m R = blockDiagMatrix fun _ : Fin m ↦ R := rfl

/-- `blockRotMatrix m` maps the `3 × 3` identity matrix to the `3m × 3m` identity matrix. -/
@[simp]
theorem blockRotMatrix_one (m : ℕ) : blockRotMatrix m 1 = 1 :=
  blockDiagMatrix_one

/-- `blockRotMatrix m` preserves matrix multiplication. -/
theorem blockRotMatrix_mul (m : ℕ) (R₁ R₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    blockRotMatrix m R₁ * blockRotMatrix m R₂ = blockRotMatrix m (R₁ * R₂) :=
  blockDiagMatrix_mul (fun _ : Fin m ↦ R₁) (fun _ : Fin m ↦ R₂)

/-- Transposing `blockRotMatrix m R` transposes each diagonal block `R`. -/
@[simp]
theorem transpose_blockRotMatrix (m : ℕ) (R : Matrix (Fin 3) (Fin 3) ℝ) :
    (blockRotMatrix m R)ᵀ = blockRotMatrix m Rᵀ :=
  transpose_blockDiagMatrix (fun _ : Fin m ↦ R)

/-- For `R ∈ O(3)`, `blockRotMatrix m R * (blockRotMatrix m R)ᵀ = 1`. -/
theorem blockRotMatrix_mul_transpose {m : ℕ} {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    blockRotMatrix m R * (blockRotMatrix m R)ᵀ = 1 := by
  rw [transpose_blockRotMatrix, blockRotMatrix_mul,
    (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hR, blockRotMatrix_one]

/-- For `R ∈ O(3)`, `(blockRotMatrix m R)ᵀ * blockRotMatrix m R = 1`. -/
theorem transpose_mul_blockRotMatrix {m : ℕ} {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    (blockRotMatrix m R)ᵀ * blockRotMatrix m R = 1 := by
  rw [transpose_blockRotMatrix, blockRotMatrix_mul,
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hR, blockRotMatrix_one]

/-- For `R ∈ O(3)`, `blockRotMatrix m R` belongs to `O(3m)`. -/
theorem blockRotMatrix_mem_orthogonalGroup {m : ℕ} {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    blockRotMatrix m R ∈ Matrix.orthogonalGroup (Fin m × Fin 3) ℝ :=
  (Matrix.mem_orthogonalGroup_iff (Fin m × Fin 3) ℝ).mpr (blockRotMatrix_mul_transpose hR)

/-- `blockRotMatrix m R` acts blockwise by `R` on each node's 3-vector. -/
theorem blockRotMatrix_mulVec_apply (m : ℕ) (R : Matrix (Fin 3) (Fin 3) ℝ)
    (lam : Fin m × Fin 3 → ℝ) (i : Fin m) (α : Fin 3) :
    (blockRotMatrix m R *ᵥ lam) (i, α) = (R *ᵥ fun β ↦ lam (i, β)) α := by
  change blockSlice (blockDiagMatrix (fun _ : Fin m ↦ R) *ᵥ lam) i α = _
  rw [blockSlice_blockDiagMatrix_mulVec]
  rfl

/-- Block-diagonal `6 × 6` rotation matrix `fromBlocks R 0 0 R` acting separately on translational
and rotational 3-vectors. -/
def rigidRotMatrix (R : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks R 0 0 R

/-- Unfolding equation for `rigidRotMatrix`. -/
theorem rigidRotMatrix_def (R : Matrix (Fin 3) (Fin 3) ℝ) :
    rigidRotMatrix R = Matrix.fromBlocks R 0 0 R := rfl

/-- `rigidRotMatrix` maps the `3 × 3` identity matrix to the `6 × 6` identity matrix. -/
@[simp]
theorem rigidRotMatrix_one : rigidRotMatrix 1 = 1 :=
  Matrix.fromBlocks_one

/-- `rigidRotMatrix` preserves matrix multiplication. -/
theorem rigidRotMatrix_mul (R₁ R₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    rigidRotMatrix R₁ * rigidRotMatrix R₂ = rigidRotMatrix (R₁ * R₂) := by
  simp [rigidRotMatrix, Matrix.fromBlocks_multiply]

/-- Transposing `rigidRotMatrix R` transposes both `3 × 3` diagonal blocks. -/
@[simp]
theorem transpose_rigidRotMatrix (R : Matrix (Fin 3) (Fin 3) ℝ) :
    (rigidRotMatrix R)ᵀ = rigidRotMatrix Rᵀ := by
  simp [rigidRotMatrix, Matrix.fromBlocks_transpose]

/-- For `R ∈ O(3)`, `rigidRotMatrix R * (rigidRotMatrix R)ᵀ = 1`. -/
theorem rigidRotMatrix_mul_transpose {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    rigidRotMatrix R * (rigidRotMatrix R)ᵀ = 1 := by
  rw [transpose_rigidRotMatrix, rigidRotMatrix_mul,
    (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hR, rigidRotMatrix_one]

/-- For `R ∈ O(3)`, `(rigidRotMatrix R)ᵀ * rigidRotMatrix R = 1`. -/
theorem transpose_mul_rigidRotMatrix {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    (rigidRotMatrix R)ᵀ * rigidRotMatrix R = 1 := by
  rw [transpose_rigidRotMatrix, rigidRotMatrix_mul,
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hR, rigidRotMatrix_one]

/-- For `R ∈ O(3)`, `rigidRotMatrix R` belongs to `O(6)`. -/
theorem rigidRotMatrix_mem_orthogonalGroup {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    rigidRotMatrix R ∈ Matrix.orthogonalGroup (Fin 3 ⊕ Fin 3) ℝ :=
  (Matrix.mem_orthogonalGroup_iff (Fin 3 ⊕ Fin 3) ℝ).mpr (rigidRotMatrix_mul_transpose hR)

/-- `rigidRotMatrix R` rotates both 3-vector components of `rigidPair v ω` by `R`. -/
@[simp]
theorem rigidRotMatrix_mulVec_rigidPair (R : Matrix (Fin 3) (Fin 3) ℝ) (v ω : Fin 3 → ℝ) :
    rigidRotMatrix R *ᵥ rigidPair v ω = rigidPair (R *ᵥ v) (R *ᵥ ω) := by
  simp [rigidRotMatrix, rigidPair_def, Matrix.fromBlocks_mulVec]

/-- Inverse conjugation identity `(U * G * Uᵀ)⁻¹ = U * G⁻¹ * Uᵀ` for any finite orthogonal matrix
`U` and square matrix `G` (holding whether `G` is invertible or singular). -/
private theorem orthogonal_conj_nonsing_inv {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℝ} (hU : U ∈ Matrix.orthogonalGroup n ℝ) (G : Matrix n n ℝ) :
    (U * G * Uᵀ)⁻¹ = U * G⁻¹ * Uᵀ := by
  have hUUt : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff n ℝ).mp hU
  have hUtU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hU
  by_cases hG : IsUnit G.det
  · refine Matrix.inv_eq_right_inv ?_
    calc
      (U * G * Uᵀ) * (U * G⁻¹ * Uᵀ)
          = U * G * (Uᵀ * U) * G⁻¹ * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (G * G⁻¹) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv G hG, Matrix.mul_one, hUUt]
  · have hG0 : G.det = 0 := not_ne_iff.mp (mt isUnit_iff_ne_zero.mpr hG)
    have hUGUt : ¬ IsUnit (U * G * Uᵀ).det := by
      rw [Matrix.det_mul, Matrix.det_mul, hG0, mul_zero, zero_mul]
      exact not_isUnit_zero
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hUGUt, Matrix.nonsing_inv_apply_not_isUnit _ hG,
      Matrix.mul_zero, Matrix.zero_mul]

/-- Exact proper-rotation transformation law for `rigidBodyMatrix`: if `R ∈ SO(3)` and each node
`pts i` is obtained from a base node `pts0 i` by proper rotation `R` and translation to center `c`,
then `rigidBodyMatrix pts c = blockRotMatrix m R * rigidBodyMatrix pts0 0 * (rigidRotMatrix R)ᵀ`. -/
theorem rigidBodyMatrix_rotated {m : ℕ} {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pts0 pts : Fin m → EuclideanSpace ℝ (Fin 3)) (c : EuclideanSpace ℝ (Fin 3))
    (hpts : ∀ i : Fin m, pts i = c + WithLp.toLp 2 (R *ᵥ (pts0 i).ofLp)) :
    rigidBodyMatrix pts c =
      blockRotMatrix m R * rigidBodyMatrix pts0 0 * (rigidRotMatrix R)ᵀ := by
  have hRO : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1
  have hRRt : R * Rᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hRO
  have hleft : ∀ (i : Fin m) (α : Fin 3) (col : Fin 3 ⊕ Fin 3),
      (blockRotMatrix m R * rigidBodyMatrix pts0 0) (i, α) col =
        match col with
        | Sum.inl γ => R α γ
        | Sum.inr γ => (R * rightCrossMatrix (pts0 i).ofLp) α γ := by
    intro i α col
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockRotMatrix_apply]
    rw [Finset.sum_eq_single i]
    · cases col with
      | inl γ => simp [Matrix.one_apply]
      | inr γ => simp [sub_zero]
    · intro j _ hji
      simp [hji.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  ext ⟨i, α⟩ col
  have hdisp : (pts i - c).ofLp = R *ᵥ (pts0 i).ofLp := by
    rw [hpts i, add_sub_cancel_left]
  rw [Matrix.mul_apply, Fintype.sum_sum_type, transpose_rigidRotMatrix]
  cases col with
  | inl β =>
    simp only [rigidBodyMatrix_apply_inl, hleft, rigidRotMatrix_def, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    exact (congr_fun (congr_fun hRRt α) β).symm
  | inr β =>
    simp only [rigidBodyMatrix_apply_inr, hdisp, rightCrossMatrix_mulVec_rot hR, hleft,
      rigidRotMatrix_def, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      mul_zero, Finset.sum_const_zero, zero_add]
    rfl

/-- Proper rotation `R ∈ SO(3)` and translation `c` preserve `AreNonCollinear`. -/
theorem areNonCollinear_rotated_iff {m : ℕ} {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pts0 pts : Fin m → EuclideanSpace ℝ (Fin 3)) (c : EuclideanSpace ℝ (Fin 3))
    (hpts : ∀ i : Fin m, pts i = c + WithLp.toLp 2 (R *ᵥ (pts0 i).ofLp)) :
    AreNonCollinear pts ↔ AreNonCollinear pts0 := by
  have heq : pts = fun i ↦ c + WithLp.toLp 2 (R *ᵥ (pts0 i).ofLp) := funext hpts
  rw [heq, areNonCollinear_translate_iff, areNonCollinear_rot_iff pts0 hR]

/-- Under a proper rotation `R ∈ SO(3)` and translation `c`, the `6 × 6` Gram matrix conjugates by
`rigidRotMatrix R`. -/
theorem rigidGram_rotated {m : ℕ} {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pts0 pts : Fin m → EuclideanSpace ℝ (Fin 3)) (c : EuclideanSpace ℝ (Fin 3))
    (hpts : ∀ i : Fin m, pts i = c + WithLp.toLp 2 (R *ᵥ (pts0 i).ofLp)) :
    rigidGram pts c =
      rigidRotMatrix R * rigidGram pts0 0 * (rigidRotMatrix R)ᵀ := by
  have hRO : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1
  rw [rigidGram_def, rigidBodyMatrix_rotated hR pts0 pts c hpts]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    rigidRotMatrix R * ((rigidBodyMatrix pts0 0)ᵀ * (blockRotMatrix m R)ᵀ) *
        (blockRotMatrix m R * rigidBodyMatrix pts0 0 * (rigidRotMatrix R)ᵀ)
        = rigidRotMatrix R * (rigidBodyMatrix pts0 0)ᵀ *
            ((blockRotMatrix m R)ᵀ * blockRotMatrix m R) *
            rigidBodyMatrix pts0 0 * (rigidRotMatrix R)ᵀ := by
          simp only [Matrix.mul_assoc]
    _ = rigidRotMatrix R * rigidGram pts0 0 * (rigidRotMatrix R)ᵀ := by
          rw [transpose_mul_blockRotMatrix hRO, Matrix.mul_one, rigidGram_def]
          simp only [Matrix.mul_assoc]

/-- Under a proper rotation `R ∈ SO(3)` and translation `c`, the mobility projector conjugates by
`blockRotMatrix N R`:
`mobilityProj Y c = blockRotMatrix N R * mobilityProj Y0 0 * (blockRotMatrix N R)ᵀ`. -/
theorem mobilityProj_rotated {N : ℕ} {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (Y0 Y : Fin N → EuclideanSpace ℝ (Fin 3)) (c : EuclideanSpace ℝ (Fin 3))
    (hY : ∀ j : Fin N, Y j = c + WithLp.toLp 2 (R *ᵥ (Y0 j).ofLp)) :
    mobilityProj Y c =
      blockRotMatrix N R * mobilityProj Y0 0 * (blockRotMatrix N R)ᵀ := by
  have hRO : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1
  have hR2O : rigidRotMatrix R ∈ Matrix.orthogonalGroup (Fin 3 ⊕ Fin 3) ℝ :=
    rigidRotMatrix_mem_orthogonalGroup hRO
  rw [mobilityProj_def, rigidBodyMatrix_rotated hR Y0 Y c hY,
    rigidGram_rotated hR Y0 Y c hY, orthogonal_conj_nonsing_inv hR2O]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    blockRotMatrix N R * rigidBodyMatrix Y0 0 * (rigidRotMatrix R)ᵀ *
        (rigidRotMatrix R * (rigidGram Y0 0)⁻¹ * (rigidRotMatrix R)ᵀ) *
        (rigidRotMatrix R * ((rigidBodyMatrix Y0 0)ᵀ * (blockRotMatrix N R)ᵀ))
        = blockRotMatrix N R * rigidBodyMatrix Y0 0 *
            ((rigidRotMatrix R)ᵀ * rigidRotMatrix R) * (rigidGram Y0 0)⁻¹ *
            ((rigidRotMatrix R)ᵀ * rigidRotMatrix R) *
            (rigidBodyMatrix Y0 0)ᵀ * (blockRotMatrix N R)ᵀ := by
          simp only [Matrix.mul_assoc]
    _ = blockRotMatrix N R * mobilityProj Y0 0 * (blockRotMatrix N R)ᵀ := by
          rw [transpose_mul_rigidRotMatrix hRO, Matrix.mul_one, Matrix.mul_one, mobilityProj_def]
          simp only [Matrix.mul_assoc]

/-- Under a proper rotation `R ∈ SO(3)` and translation `c`, the minimum-norm completion vector is
equivariant: `mobilityCompletion0 Y c (rigidRotMatrix R *ᵥ F0) =
blockRotMatrix N R *ᵥ mobilityCompletion0 Y0 0 F0`. -/
theorem mobilityCompletion0_rotated {N : ℕ} {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (Y0 Y : Fin N → EuclideanSpace ℝ (Fin 3)) (c : EuclideanSpace ℝ (Fin 3))
    (hY : ∀ j : Fin N, Y j = c + WithLp.toLp 2 (R *ᵥ (Y0 j).ofLp))
    (F0 : Fin 3 ⊕ Fin 3 → ℝ) :
    mobilityCompletion0 Y c (rigidRotMatrix R *ᵥ F0) =
      blockRotMatrix N R *ᵥ mobilityCompletion0 Y0 0 F0 := by
  have hRO : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1
  have hR2O : rigidRotMatrix R ∈ Matrix.orthogonalGroup (Fin 3 ⊕ Fin 3) ℝ :=
    rigidRotMatrix_mem_orthogonalGroup hRO
  have hmat :
      rigidBodyMatrix Y c * (rigidGram Y c)⁻¹ * rigidRotMatrix R =
        blockRotMatrix N R * rigidBodyMatrix Y0 0 * (rigidGram Y0 0)⁻¹ := by
    rw [rigidBodyMatrix_rotated hR Y0 Y c hY, rigidGram_rotated hR Y0 Y c hY,
      orthogonal_conj_nonsing_inv hR2O]
    calc
      blockRotMatrix N R * rigidBodyMatrix Y0 0 * (rigidRotMatrix R)ᵀ *
          (rigidRotMatrix R * (rigidGram Y0 0)⁻¹ * (rigidRotMatrix R)ᵀ) * rigidRotMatrix R
          = blockRotMatrix N R * rigidBodyMatrix Y0 0 *
              ((rigidRotMatrix R)ᵀ * rigidRotMatrix R) * (rigidGram Y0 0)⁻¹ *
              ((rigidRotMatrix R)ᵀ * rigidRotMatrix R) := by
            simp only [Matrix.mul_assoc]
      _ = blockRotMatrix N R * rigidBodyMatrix Y0 0 * (rigidGram Y0 0)⁻¹ := by
            rw [transpose_mul_rigidRotMatrix hRO, Matrix.mul_one, Matrix.mul_one]
  calc
    mobilityCompletion0 Y c (rigidRotMatrix R *ᵥ F0)
        = (rigidBodyMatrix Y c * (rigidGram Y c)⁻¹ * rigidRotMatrix R) *ᵥ F0 := by
          simp only [mobilityCompletion0_def, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = (blockRotMatrix N R * rigidBodyMatrix Y0 0 * (rigidGram Y0 0)⁻¹) *ᵥ F0 := by
          rw [hmat]
    _ = blockRotMatrix N R *ᵥ mobilityCompletion0 Y0 0 F0 := by
          simp only [mobilityCompletion0_def, Matrix.mul_assoc, Matrix.mulVec_mulVec]

/-- Under a proper rotation `R ∈ SO(3)` and translation `c`, the rectangular coupling matrix
transforms by `mobilityRect X Y c =
blockRotMatrix M R * mobilityRect X0 Y0 0 * (blockRotMatrix N R)ᵀ`. -/
theorem mobilityRect_rotated {M N : ℕ} {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (X0 X : Fin M → EuclideanSpace ℝ (Fin 3))
    (Y0 Y : Fin N → EuclideanSpace ℝ (Fin 3)) (c : EuclideanSpace ℝ (Fin 3))
    (hX : ∀ i : Fin M, X i = c + WithLp.toLp 2 (R *ᵥ (X0 i).ofLp))
    (hY : ∀ j : Fin N, Y j = c + WithLp.toLp 2 (R *ᵥ (Y0 j).ofLp)) :
    mobilityRect X Y c =
      blockRotMatrix M R * mobilityRect X0 Y0 0 * (blockRotMatrix N R)ᵀ := by
  have hRO : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1
  rw [mobilityRect_def, rigidBodyMatrix_rotated hR X0 X c hX,
    rigidBodyMatrix_rotated hR Y0 Y c hY]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    blockRotMatrix M R * rigidBodyMatrix X0 0 * (rigidRotMatrix R)ᵀ *
        (rigidRotMatrix R * ((rigidBodyMatrix Y0 0)ᵀ * (blockRotMatrix N R)ᵀ))
        = blockRotMatrix M R * rigidBodyMatrix X0 0 *
            ((rigidRotMatrix R)ᵀ * rigidRotMatrix R) *
            (rigidBodyMatrix Y0 0)ᵀ * (blockRotMatrix N R)ᵀ := by
          simp only [Matrix.mul_assoc]
    _ = blockRotMatrix M R * mobilityRect X0 Y0 0 * (blockRotMatrix N R)ᵀ := by
          rw [transpose_mul_rigidRotMatrix hRO, Matrix.mul_one, mobilityRect_def]
          simp only [Matrix.mul_assoc]

/-! ### Explicit proxy configurations, rotation counterexample, and orientation separation -/

/-- Counterclockwise `90°` proper rotation around the `x`-axis sending `(x, y, z)` to
`(x, -z, y)`. -/
def rotX90 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]]

/-- Unfolding equation for `rotX90`. -/
theorem rotX90_def :
    rotX90 = Matrix.of ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]] := rfl

/-- `rotX90` belongs to `SO(3)`. -/
theorem rotX90_mem_specialOrthogonalGroup :
    rotX90 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotX90, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [rotX90, Matrix.det_fin_three]

/-- Non-collinear 3-point proxy configuration `{(r, 0, 0), (0, r, 0), (-r, 0, 0)}` in the
`xy`-plane centered at the origin. -/
def demoProxyXY (r : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![r, 0, 0], WithLp.toLp 2 ![0, r, 0], WithLp.toLp 2 ![-r, 0, 0]]

/-- Unfolding equation for `demoProxyXY`. -/
theorem demoProxyXY_def (r : ℝ) :
    demoProxyXY r =
      ![WithLp.toLp 2 ![r, 0, 0], WithLp.toLp 2 ![0, r, 0], WithLp.toLp 2 ![-r, 0, 0]] := rfl

/-- Non-collinear 3-point proxy configuration `{c + (r, 0, 0), c + (0, 0, r), c + (-r, 0, 0)}` in
the plane parallel to the `xz`-plane through `c`, obtained by rotating `demoProxyXY r` via
`rotX90`. -/
def demoProxyXZ (r : ℝ) (c : EuclideanSpace ℝ (Fin 3)) : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![c + WithLp.toLp 2 ![r, 0, 0], c + WithLp.toLp 2 ![0, 0, r], c + WithLp.toLp 2 ![-r, 0, 0]]

/-- Unfolding equation for `demoProxyXZ`. -/
theorem demoProxyXZ_def (r : ℝ) (c : EuclideanSpace ℝ (Fin 3)) :
    demoProxyXZ r c =
      ![c + WithLp.toLp 2 ![r, 0, 0], c + WithLp.toLp 2 ![0, 0, r],
        c + WithLp.toLp 2 ![-r, 0, 0]] := rfl

/-- `demoProxyXZ r c` is obtained from `demoProxyXY r` by applying the proper rotation `rotX90` and
translating by `c`. -/
theorem demoProxyXZ_eq_rotated (r : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    demoProxyXZ r c j = c + WithLp.toLp 2 (rotX90 *ᵥ (demoProxyXY r j).ofLp) := by
  fin_cases j <;>
    · apply WithLp.ofLp_injective 2
      ext α
      fin_cases α <;> simp [demoProxyXZ, demoProxyXY, rotX90]

/-- For `0 < r`, `demoProxyXY r` is non-collinear. -/
theorem areNonCollinear_demoProxyXY {r : ℝ} (hr : 0 < r) :
    AreNonCollinear (demoProxyXY r) := by
  refine ⟨0, 1, 2, fun h0 ↦ ?_⟩
  have hval : ((demoProxyXY r 1 - demoProxyXY r 0).ofLp ⨯₃
      (demoProxyXY r 2 - demoProxyXY r 0).ofLp) 2 = 2 * r ^ 2 := by
    simp [demoProxyXY, cross_apply]
    ring
  have hzero : ((demoProxyXY r 1 - demoProxyXY r 0).ofLp ⨯₃
      (demoProxyXY r 2 - demoProxyXY r 0).ofLp) 2 = 0 := congr_fun h0 2
  nlinarith

/-- For `0 < r`, `demoProxyXZ r c` is non-collinear. -/
theorem areNonCollinear_demoProxyXZ {r : ℝ} (hr : 0 < r) (c : EuclideanSpace ℝ (Fin 3)) :
    AreNonCollinear (demoProxyXZ r c) :=
  (areNonCollinear_rotated_iff rotX90_mem_specialOrthogonalGroup (demoProxyXY r)
    (demoProxyXZ r c) c (demoProxyXZ_eq_rotated r c)).mpr (areNonCollinear_demoProxyXY hr)

/-- At radius `r = 1 / 2`, every point of `demoProxyXY (1 / 2)` lies strictly inside the open unit
ball `Metric.ball 0 1`. -/
theorem demoProxyXY_half_mem_unitBall (j : Fin 3) :
    demoProxyXY (1 / 2) j ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [EuclideanSpace.ball_zero_eq 1 zero_le_one, Set.mem_ofPred_eq]
  fin_cases j <;> simp [demoProxyXY, Fin.sum_univ_three] <;> norm_num

/-- At radius `r = 1 / 2`, every point of `demoProxyXZ (1 / 2) c` lies strictly inside the open
unit ball `Metric.ball c 1` centered at `c`. -/
theorem demoProxyXZ_half_mem_ball (c : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    demoProxyXZ (1 / 2) c j ∈ Metric.ball c 1 := by
  have hsub : demoProxyXZ (1 / 2) c j - c = demoProxyXZ (1 / 2) 0 j := by
    fin_cases j <;> simp [demoProxyXZ]
  rw [Metric.mem_ball, dist_eq_norm, hsub, ← dist_zero_right, ← Metric.mem_ball,
    EuclideanSpace.ball_zero_eq 1 zero_le_one, Set.mem_ofPred_eq]
  fin_cases j <;> simp [demoProxyXZ, Fin.sum_univ_three] <;> norm_num

/-- Counterexample to the literal untransposed rotation formula: for the non-collinear proxy
configuration `demoProxyXY (1 / 2)` inside the open unit ball and the proper rotation
`rotX90 ∈ SO(3)`, `rigidBodyMatrix` on the rotated points is not equal to
`blockRotMatrix 3 rotX90 * rigidBodyMatrix (demoProxyXY (1 / 2)) 0 * rigidRotMatrix rotX90`. -/
theorem not_literal_rigidBodyMatrix_rot :
    rigidBodyMatrix (fun j ↦ WithLp.toLp 2 (rotX90 *ᵥ (demoProxyXY (1 / 2) j).ofLp)) 0 ≠
      blockRotMatrix 3 rotX90 * rigidBodyMatrix (demoProxyXY (1 / 2)) 0 *
        rigidRotMatrix rotX90 := by
  intro hEq
  have h11 := congr_fun (congr_fun hEq (0, 1)) (Sum.inl 1)
  have hlhs :
      rigidBodyMatrix (fun j ↦ WithLp.toLp 2 (rotX90 *ᵥ (demoProxyXY (1 / 2) j).ofLp)) 0
        (0, 1) (Sum.inl 1) = 1 := by simp
  have hrhs :
      (blockRotMatrix 3 rotX90 * rigidBodyMatrix (demoProxyXY (1 / 2)) 0 *
        rigidRotMatrix rotX90) (0, 1) (Sum.inl 1) = -1 := by
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three,
      blockRotMatrix, rigidRotMatrix, rotX90, Matrix.one_apply]
  linarith

/-- Self-equilibrated pure-`y` proxy vector `((0, -1/2, 0), (0, 1, 0), (0, -1/2, 0))` on three
nodes. -/
def demoQuadVec : Fin 3 × Fin 3 → ℝ :=
  fun (j, α) ↦
    if α = 1 then
      match j with
      | 0 => -(1 / 2 : ℝ)
      | 1 => 1
      | 2 => -(1 / 2 : ℝ)
    else 0

/-- Unfolding equation for `demoQuadVec`. -/
theorem demoQuadVec_def (j α : Fin 3) :
    demoQuadVec (j, α) =
      if α = 1 then
        match j with
        | 0 => -(1 / 2 : ℝ)
        | 1 => 1
        | 2 => -(1 / 2 : ℝ)
      else 0 := rfl

/-- `demoQuadVec` has vanishing `x`- and `z`-components at every node. -/
theorem demoQuadVec_pure_y (j : Fin 3) :
    demoQuadVec (j, 0) = 0 ∧ demoQuadVec (j, 2) = 0 := by
  simp [demoQuadVec]

/-- On the `xy`-plane configuration `demoProxyXY r`, `demoQuadVec` generates zero net force and
zero net torque. -/
theorem transpose_rigidBodyMatrix_demoProxyXY_mulVec_demoQuadVec (r : ℝ) :
    (rigidBodyMatrix (demoProxyXY r) 0)ᵀ *ᵥ demoQuadVec = 0 := by
  ext col
  cases col with
  | inl α =>
    rw [transpose_rigidBodyMatrix_mulVec_inl]
    fin_cases α <;> norm_num [demoQuadVec, Fin.sum_univ_three]
  | inr α =>
    rw [transpose_rigidBodyMatrix_mulVec_inr]
    fin_cases α <;> simp [demoProxyXY, demoQuadVec, cross_apply, Fin.sum_univ_three]

/-- On `demoProxyXY r`, the mobility projector annihilates `demoQuadVec`. -/
theorem mobilityProj_demoProxyXY_mulVec_demoQuadVec (r : ℝ) :
    mobilityProj (demoProxyXY r) 0 *ᵥ demoQuadVec = 0 := by
  rw [mobilityProj_mulVec_eq_mobilityCompletion0,
    transpose_rigidBodyMatrix_demoProxyXY_mulVec_demoQuadVec r, mobilityCompletion0_zero]

/-- For `0 < r`, every pure-`y` proxy vector `μ` lies in the column space of
`rigidBodyMatrix (demoProxyXZ r c) c`. -/
theorem exists_rigidBodyMatrix_demoProxyXZ_mulVec_of_pure_y {r : ℝ} (hr : 0 < r)
    (c : EuclideanSpace ℝ (Fin 3)) {μ : Fin 3 × Fin 3 → ℝ}
    (hμ : ∀ j : Fin 3, μ (j, 0) = 0 ∧ μ (j, 2) = 0) :
    ∃ U : Fin 3 ⊕ Fin 3 → ℝ, rigidBodyMatrix (demoProxyXZ r c) c *ᵥ U = μ := by
  have hr0 : r ≠ 0 := hr.ne'
  let a := μ (0, 1)
  let b := μ (1, 1)
  let d := μ (2, 1)
  let v : Fin 3 → ℝ := ![0, (a + d) / 2, 0]
  let ω : Fin 3 → ℝ := ![((a + d) / 2 - b) / r, 0, (a - d) / (2 * r)]
  refine ⟨rigidPair v ω, ?_⟩
  ext ⟨j, α⟩
  rw [rigidBodyMatrix_mulVec_rigidPair]
  have h0 := (hμ 0).1
  have h0' := (hμ 0).2
  have h1 := (hμ 1).1
  have h1' := (hμ 1).2
  have h2 := (hμ 2).1
  have h2' := (hμ 2).2
  fin_cases j <;> fin_cases α <;>
    simp [demoProxyXZ, v, ω, a, b, d, cross_apply, h0, h0', h1, h1', h2, h2']
  · field_simp [hr0]; ring
  · field_simp [hr0]; ring
  · field_simp [hr0]; ring

/-- For `0 < r`, `mobilityProj (demoProxyXZ r c) c` fixes every pure-`y` proxy vector `μ`. -/
theorem mobilityProj_demoProxyXZ_mulVec_of_pure_y {r : ℝ} (hr : 0 < r)
    (c : EuclideanSpace ℝ (Fin 3)) {μ : Fin 3 × Fin 3 → ℝ}
    (hμ : ∀ j : Fin 3, μ (j, 0) = 0 ∧ μ (j, 2) = 0) :
    mobilityProj (demoProxyXZ r c) c *ᵥ μ = μ := by
  obtain ⟨U, rfl⟩ := exists_rigidBodyMatrix_demoProxyXZ_mulVec_of_pure_y hr c hμ
  rw [Matrix.mulVec_mulVec, mobilityProj_mul_rigidBodyMatrix (areNonCollinear_demoProxyXZ hr c) c]

/-- For `0 < r`, the complementary projector `1 - mobilityProj (demoProxyXZ r c) c` annihilates
every pure-`y` proxy vector `μ`. -/
theorem one_sub_mobilityProj_demoProxyXZ_mulVec_of_pure_y {r : ℝ} (hr : 0 < r)
    (c : EuclideanSpace ℝ (Fin 3)) {μ : Fin 3 × Fin 3 → ℝ}
    (hμ : ∀ j : Fin 3, μ (j, 0) = 0 ∧ μ (j, 2) = 0) :
    (1 - mobilityProj (demoProxyXZ r c) c) *ᵥ μ = 0 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec,
    mobilityProj_demoProxyXZ_mulVec_of_pure_y hr c hμ, sub_self]

/-- For `0 < r`, `mobilityProj (demoProxyXZ r c) c` fixes `demoQuadVec`. -/
theorem mobilityProj_demoProxyXZ_mulVec_demoQuadVec {r : ℝ} (hr : 0 < r)
    (c : EuclideanSpace ℝ (Fin 3)) :
    mobilityProj (demoProxyXZ r c) c *ᵥ demoQuadVec = demoQuadVec :=
  mobilityProj_demoProxyXZ_mulVec_of_pure_y hr c demoQuadVec_pure_y

/-- Multi-orientation projector separation: for `0 < r`, the mobility projector of `demoProxyXY r`
differs from that of the `90°`-rotated configuration `demoProxyXZ r c`. -/
theorem mobilityProj_demoProxyXY_ne_demoProxyXZ {r : ℝ} (hr : 0 < r)
    (c : EuclideanSpace ℝ (Fin 3)) :
    mobilityProj (demoProxyXY r) 0 ≠ mobilityProj (demoProxyXZ r c) c := by
  intro hEq
  have hmul :
      (mobilityProj (demoProxyXY r) 0 *ᵥ demoQuadVec) (1, 1) =
        (mobilityProj (demoProxyXZ r c) c *ᵥ demoQuadVec) (1, 1) := by
    rw [hEq]
  rw [mobilityProj_demoProxyXY_mulVec_demoQuadVec r,
    mobilityProj_demoProxyXZ_mulVec_demoQuadVec hr c] at hmul
  simp [demoQuadVec] at hmul

end Papers.arxiv_2409_04215
