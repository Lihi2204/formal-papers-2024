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

public import Papers.arxiv_2409_04215.FundamentalSolutions
public import Papers.arxiv_2409_04215.OneBodyPreconditioning

/-!
# Three-Dimensional Stokes Mobility Formulation, Preconditioning, and Multi-Orientation Analysis

This module formalizes, under standard Lean axioms, the 3D Stokes resistance and recompleted
mobility Method of Fundamental Solutions (MFS) formulations, congruent-particle transformation
laws, saddle-point Schur-complement relations, right-preconditioned mobility equivalences, and
multi-orientation projector analysis for Broms, Barnett, and Tornberg (`arXiv:2409.04215`).

## Main declarations

* `rigidBodyVelField`, `stokesMfsBlock`, `stokesMfsMatrix`, `stokesMfsBlock_smul_pos`,
  `stokesMfsBlock_orth_conj`, `relTruncSvdPinv_recompletedStokesBlock_rotated`,
  `sphereTraction_stokesMfs_eq_transpose_multiRigidBodyMatrix`: rigid-body boundary velocities,
  Stokeslet MFS blocks and global collocation matrix, dilation/rotation laws, and spherical
  traction-to-$K_N^T$ bridge.
* `recompletedMobilityStrength`, `recompletedMobilityVel`, `recompletedMobilityPress`,
  `mobilityExtractTwist`, `mobilityRhs0`, `oneBodyMobilityBlock`, `mobilitySystemMatrix`,
  `literalMobilitySystemMatrix`, `literalMobilitySystemMatrix_eq_of_eq_proj`: recompleted mobility
  representation, twist extraction, source-projected vs. literal target-projected collocation
  systems, and same-projector coincidence.
* `mobility_formulation`, `mobility_formulation_sphereTraction`, `resistance_sol_of_mobility_sol`,
  `mobility_sol_of_resistance_sol`, `mulVec_oneBodyMobilityBlock_injective_iff`: exterior Stokes
  PDE satisfaction, decay, rigid-body collocation, force-torque realization, resistance–mobility
  equivalence, and one-body nullspace removal.
* `oneBodyMobilitySaddle`, `mfsResistanceMatrix`, `mfsMobilitySchur`, `mobilityPrecondMatrix`,
  `mobilityPrecondMatvec`, `mobilityPrecondMatvec_eq_mulVec`, `mobilityPrecond_sol_iff`,
  `preconditioned_mobility_formulation`, `not_literal_mobility_formulation`,
  `mobility_twoSphere_repaired_witness`: single-body saddle-point Schur complement, one-body right
  preconditioning and fast `matvec`, multi-orientation counterexample, and repaired witness.

## Source correspondence

* Section 1.2 eqs. (7), (10), Section 2.2–2.3 eqs. (18)–(27), (32)–(33), Remark 4
  (`mfs_mobility.tex`, lines 381–807): `rigidBodyVelField`, `stokesMfsBlock`, `stokesMfsMatrix`,
  `stokesMfsBlock_smul_pos`, `stokesMfsBlock_orth_conj`,
  `relTruncSvdPinv_recompletedStokesBlock_rotated`,
  `sphereTraction_stokesMfs_eq_transpose_multiRigidBodyMatrix`.
* Section 3.2–3.3 eqs. (42)–(55), Proposition 2, Remark 7 (`mfs_mobility.tex`, lines 987–1161):
  `recompletedMobilityStrength`, `mobilitySystemMatrix`, `literalMobilitySystemMatrix`,
  `mobility_formulation`, `mobility_formulation_sphereTraction`,
  `literalMobilitySystemMatrix_eq_of_eq_proj`, `resistance_sol_of_mobility_sol`,
  `mobility_sol_of_resistance_sol`, `mulVec_oneBodyMobilityBlock_injective_iff`,
  `oneBodyMobilitySaddle`, `mfsMobilitySchur`, `mobilityPrecondMatrix`, `mobilityPrecondMatvec`,
  `mobilityPrecondMatvec_eq_mulVec`, `preconditioned_mobility_formulation`.

## Formalization Notes

* In `arXiv:2409.04215` (`mfs_mobility.tex`, Section 3.2, eq. (48), line 1047,
  and Proposition 2, eq. (50), line 1068), the off-diagonal block
  $\mathbf{S}^{(kk')}(\mathbf{I} - \mathbf{L}^{(k)})$ writes the target projector
  $\mathbf{L}^{(k)}$ instead of the source projector $\mathbf{L}^{(k')}$ required by eq. (46)
  (`\label{multirep}`, line 1031) and eq. (55) (`\label{2esysprec}`, line 1128). Both coincide
  whenever $\mathbf{L}^{(k)} = \mathbf{L}^{(k')}$ (`literalMobilitySystemMatrix_eq_of_eq_proj`);
  for differently oriented spheres, `not_literal_mobility_formulation` disproves rigid-body
  collocation for the literal system, while `mobility_formulation` and
  `mobility_twoSphere_repaired_witness` establish the source-projected system.
-/

public section
noncomputable section
open Filter Metric Set Topology
open scoped Matrix RealInnerProductSpace
namespace Papers.arxiv_2409_04215

/-! ### Rigid-body surface velocity field and Stokeslet MFS collocation blocks -/

/-- Continuous rigid-body velocity field $v + \omega \times (x - c)$ about center $c$. -/
def rigidBodyVelField (c : Vec3) (U : Fin 3 ⊕ Fin 3 → ℝ) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 (rigidTrans U + rigidRot U ⨯₃ (x - c).ofLp)
/-- Unfolding formula for `rigidBodyVelField`. -/
theorem rigidBodyVelField_def (c : Vec3) (U : Fin 3 ⊕ Fin 3 → ℝ) (x : Vec3) :
    rigidBodyVelField c U x = WithLp.toLp 2 (rigidTrans U + rigidRot U ⨯₃ (x - c).ofLp) := by rfl
/-- Underlying coordinate triple of `rigidBodyVelField c U x`. -/
@[simp, grind =] theorem rigidBodyVelField_ofLp (c : Vec3) (U : Fin 3 ⊕ Fin 3 → ℝ) (x : Vec3) :
    (rigidBodyVelField c U x).ofLp = rigidTrans U + rigidRot U ⨯₃ (x - c).ofLp := by rfl
/-- Single-body collocation bridge from `rigidBodyVelField` to `rigidBodyMatrix`. -/
theorem rigidBodyVelField_collocation {M : ℕ} (X : Fin M → Vec3) (c : Vec3)
    (U : Fin 3 ⊕ Fin 3 → ℝ) (i : Fin M) (α : Fin 3) :
    (rigidBodyVelField c U (X i)).ofLp α = (rigidBodyMatrix X c *ᵥ U) (i, α) :=
  (rigidBodyMatrix_mulVec_apply X c U i α).symm

/-- Single-pair Stokeslet MFS collocation block $S^{(kk')} \in \mathbb{R}^{3M \times 3N}$. -/
def stokesMfsBlock {M N : ℕ} (μ : ℝ) (X : Fin M → Vec3) (Y : Fin N → Vec3) :
    Matrix (Fin M × Fin 3) (Fin N × Fin 3) ℝ :=
  Matrix.of fun (i, α) (j, β) ↦ stokesletMatrix μ (X i) (Y j) α β
/-- Unfolding formula for `stokesMfsBlock`. -/
theorem stokesMfsBlock_def {M N : ℕ} (μ : ℝ) (X : Fin M → Vec3) (Y : Fin N → Vec3) :
    stokesMfsBlock μ X Y = Matrix.of fun (i, α) (j, β) ↦ stokesletMatrix μ (X i) (Y j) α β := by
  rfl
/-- Entrywise evaluation of `stokesMfsBlock`. -/
@[simp, grind =] theorem stokesMfsBlock_apply {M N : ℕ} (μ : ℝ) (X : Fin M → Vec3)
    (Y : Fin N → Vec3) (i : Fin M) (α : Fin 3) (j : Fin N) (β : Fin 3) :
    stokesMfsBlock μ X Y (i, α) (j, β) = stokesletMatrix μ (X i) (Y j) α β := by rfl

/-- Global multi-body Stokeslet MFS collocation matrix $S \in \mathbb{R}^{3PM \times 3PN}$. -/
def stokesMfsMatrix {P M N : ℕ} (μ : ℝ) (X : Fin P → Fin M → Vec3) (Y : Fin P → Fin N → Vec3) :
    Matrix (Fin P × Fin M × Fin 3) (Fin P × Fin N × Fin 3) ℝ :=
  fromBlockMatrix fun k k' ↦ stokesMfsBlock μ (X k) (Y k')
/-- Unfolding formula for `stokesMfsMatrix`. -/
theorem stokesMfsMatrix_def {P M N : ℕ} (μ : ℝ) (X : Fin P → Fin M → Vec3)
    (Y : Fin P → Fin N → Vec3) :
    stokesMfsMatrix μ X Y = fromBlockMatrix fun k k' ↦ stokesMfsBlock μ (X k) (Y k') := by rfl
/-- Entrywise evaluation of `stokesMfsMatrix`. -/
@[simp, grind =] theorem stokesMfsMatrix_apply {P M N : ℕ} (μ : ℝ) (X : Fin P → Fin M → Vec3)
    (Y : Fin P → Fin N → Vec3) (k k' : Fin P) (r : Fin M × Fin 3) (c : Fin N × Fin 3) :
    stokesMfsMatrix μ X Y (k, r) (k', c) = stokesMfsBlock μ (X k) (Y k') r c := by rfl

/-- Single-body collocation bridge from `stokesBodyVel` to `stokesMfsBlock`. -/
theorem stokesBodyVel_collocation {M N : ℕ} (μ : ℝ) (X : Fin M → Vec3) (Y : Fin N → Vec3)
    (lam : Fin N × Fin 3 → ℝ) (i : Fin M) (α : Fin 3) :
    (stokesBodyVel μ Y lam (X i)).ofLp α = (stokesMfsBlock μ X Y *ᵥ lam) (i, α) := by
  rw [stokesBodyVel_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, Matrix.mulVec, dotProduct, stokesMfsBlock_apply]
/-- Multi-body collocation bridge from `stokesMfsVel` to `stokesMfsMatrix`. -/
theorem stokesMfsVel_collocation {P M N : ℕ} (μ : ℝ) (X : Fin P → Fin M → Vec3)
    (Y : Fin P → Fin N → Vec3) (lam : Fin P × Fin N × Fin 3 → ℝ) (k : Fin P) (i : Fin M)
    (α : Fin 3) : (stokesMfsVel μ Y (blockSlice lam) (X k i)).ofLp α =
      (stokesMfsMatrix μ X Y *ᵥ lam) (k, (i, α)) := by
  change _ = blockSlice (stokesMfsMatrix μ X Y *ᵥ lam) k (i, α)
  rw [stokesMfsVel_def, stokesMfsMatrix_def, blockSlice_fromBlockMatrix_mulVec, WithLp.ofLp_sum,
    Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k' _ ↦ stokesBodyVel_collocation μ (X k) (Y k') _ i α

/-- Simultaneous translation of target and source points leaves `stokesMfsBlock` invariant. -/
theorem stokesMfsBlock_translate {M N : ℕ} (μ : ℝ) (X : Fin M → Vec3) (Y : Fin N → Vec3)
    (c : Vec3) : stokesMfsBlock μ (fun i ↦ c + X i) (fun j ↦ c + Y j) = stokesMfsBlock μ X Y := by
  ext ⟨i, α⟩ ⟨j, β⟩; simp [stokesletMatrix_def, add_sub_add_left_eq_sub]
/-- Positive spatial rescaling of `(X0, Y0)` by `0 < κ` rescales `stokesMfsBlock` by `κ⁻¹`. -/
theorem stokesMfsBlock_smul_pos {M N : ℕ} (μ : ℝ) {κ : ℝ} (hκ : 0 < κ) (X0 : Fin M → Vec3)
    (Y0 : Fin N → Vec3) (c : Vec3) :
    stokesMfsBlock μ (fun i ↦ c + κ • X0 i) (fun j ↦ c + κ • Y0 j) =
      κ⁻¹ • stokesMfsBlock μ X0 Y0 := by
  rw [stokesMfsBlock_translate]; ext ⟨i, α⟩ ⟨j, β⟩; simp [stokesletMatrix_smul_pos μ hκ]
/-- Rescaling a Stokeslet block's geometry by `0 < κ` multiplies `relTruncSvdPinv` by `κ`. -/
theorem relTruncSvdPinv_stokesMfsBlock_smul_pos {M N : ℕ} (μ : ℝ) {κ : ℝ} (hκ : 0 < κ)
    (X0 : Fin M → Vec3) (Y0 : Fin N → Vec3) (c : Vec3) (ε : ℝ) :
    relTruncSvdPinv (stokesMfsBlock μ (fun i ↦ c + κ • X0 i) (fun j ↦ c + κ • Y0 j)) ε =
      κ • relTruncSvdPinv (stokesMfsBlock μ X0 Y0) ε := by
  rw [stokesMfsBlock_smul_pos μ hκ X0 Y0 c, relTruncSvdPinv_inv_smul_eq hκ]

/-- Orthogonal transformation law for `stokesMfsBlock` under `R ∈ O(3)` and translation `c`. -/
theorem stokesMfsBlock_orth_conj {M N : ℕ} (μ : ℝ) {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) {X0 X : Fin M → Vec3} {Y0 Y : Fin N → Vec3}
    {c : Vec3} (hX : ∀ i, X i = c + WithLp.toLp 2 (R *ᵥ (X0 i).ofLp))
    (hY : ∀ j, Y j = c + WithLp.toLp 2 (R *ᵥ (Y0 j).ofLp)) :
    stokesMfsBlock μ X Y = blockRotMatrix M R * stokesMfsBlock μ X0 Y0 * (blockRotMatrix N R)ᵀ := by
  rw [show X = _ from funext hX, show Y = _ from funext hY, stokesMfsBlock_translate]
  ext ⟨i, α⟩ ⟨j, β⟩; rw [stokesMfsBlock_apply, stokesletMatrix_orth_conj μ hR (X0 i) (Y0 j)]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockRotMatrix_apply, Matrix.transpose_apply,
    stokesMfsBlock_apply]
  rw [Finset.sum_eq_single j (fun j' _ h ↦ by simp [h.symm]) (fun h ↦ absurd (Finset.mem_univ j) h)]
  simp only [↓reduceIte]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Finset.sum_eq_single i (fun i' _ h ↦ by simp [h.symm]) (fun h ↦ absurd (Finset.mem_univ i) h)]
  simp
/-- Unconditional `SO(3)` pseudoinverse reuse for the recompleted Stokes mobility diagonal block. -/
theorem relTruncSvdPinv_recompletedStokesBlock_rotated {M N : ℕ} (μ : ℝ)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {X0 X : Fin M → Vec3} {Y0 Y : Fin N → Vec3} {c : Vec3}
    (hX : ∀ i, X i = c + WithLp.toLp 2 (R *ᵥ (X0 i).ofLp))
    (hY : ∀ j, Y j = c + WithLp.toLp 2 (R *ᵥ (Y0 j).ofLp)) (ε : ℝ) :
    relTruncSvdPinv (stokesMfsBlock μ X Y * (1 - mobilityProj Y c) + mobilityRect X Y c) ε =
      blockRotMatrix N R * relTruncSvdPinv
        (stokesMfsBlock μ X0 Y0 * (1 - mobilityProj Y0 0) + mobilityRect X0 Y0 0) ε *
        (blockRotMatrix M R)ᵀ :=
  relTruncSvdPinv_recompletedMobilityBlock_rotated hR _ _
    (stokesMfsBlock_orth_conj μ (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1 hX hY)
    X0 X Y0 Y c hX hY ε

/-- Continuous spherical hydrodynamic force-torque bridge on well-separated spheres. -/
theorem sphereTraction_stokesMfs_eq_transpose_multiRigidBodyMatrix {P N : ℕ} {c : Fin P → Vec3}
    {R : Fin P → ℝ} {μ : ℝ} (hR : ∀ k, 0 < R k) (hμ : 0 < μ)
    (hsep : Pairwise fun k₁ k₂ ↦ R k₁ + R k₂ < dist (c k₁) (c k₂)) {Y : Fin P → Fin N → Vec3}
    (hY : ∀ k j, Y k j ∈ Metric.ball (c k) (R k)) (lam : Fin P × Fin N × Fin 3 → ℝ) (k : Fin P) :
    rigidPair (sphereFluidForce (c k) (R k) μ
        (stokesMfsVel μ Y (blockSlice lam)) (stokesMfsPress Y (blockSlice lam))).ofLp
      (sphereFluidTorque (c k) (R k) μ
        (stokesMfsVel μ Y (blockSlice lam)) (stokesMfsPress Y (blockSlice lam))).ofLp =
      blockSlice ((multiRigidBodyMatrix Y c)ᵀ *ᵥ lam) k := by
  rw [blockSlice_transpose_multiRigidBodyMatrix_mulVec_eq_rigidPair,
    funext fun α ↦ sphereFluidForce_stokesMfs hR hμ hsep hY (blockSlice lam) k α,
    sphereFluidTorque_stokesMfs hR hμ hsep hY (blockSlice lam) k]
  congr 1; ext α; simp [Finset.sum_apply, blockSlice_apply]

/-! ### Recompleted MFS mobility formulation and multi-orientation projector analysis -/

/-- Recompleted proxy strength vector `(1 - L^(k)) lam^(k) + lam_0^(k)` on particle `k`. -/
def recompletedMobilityStrength {P N : ℕ} (Y : Fin P → Fin N → Vec3) (c : Fin P → Vec3)
    (F : Fin P × (Fin 3 ⊕ Fin 3) → ℝ) (lam : Fin P × Fin N × Fin 3 → ℝ) (k : Fin P) :
    Fin N × Fin 3 → ℝ :=
  (1 - mobilityProj (Y k) (c k)) *ᵥ blockSlice lam k +
    mobilityCompletion0 (Y k) (c k) (blockSlice F k)
/-- Unfolding formula for `recompletedMobilityStrength`. -/
theorem recompletedMobilityStrength_def {P N : ℕ} (Y : Fin P → Fin N → Vec3) (c : Fin P → Vec3)
    (F : Fin P × (Fin 3 ⊕ Fin 3) → ℝ) (lam : Fin P × Fin N × Fin 3 → ℝ) (k : Fin P) :
    recompletedMobilityStrength Y c F lam k = (1 - mobilityProj (Y k) (c k)) *ᵥ blockSlice lam k +
      mobilityCompletion0 (Y k) (c k) (blockSlice F k) := by rfl
/-- Entrywise evaluation of `recompletedMobilityStrength`. -/
@[simp, grind =] theorem recompletedMobilityStrength_apply {P N : ℕ} (Y : Fin P → Fin N → Vec3)
    (c : Fin P → Vec3) (F : Fin P × (Fin 3 ⊕ Fin 3) → ℝ) (lam : Fin P × Fin N × Fin 3 → ℝ)
    (k : Fin P) (idx : Fin N × Fin 3) : recompletedMobilityStrength Y c F lam k idx =
      ((1 - mobilityProj (Y k) (c k)) *ᵥ blockSlice lam k) idx +
        mobilityCompletion0 (Y k) (c k) (blockSlice F k) idx := by rfl
private lemma ofBlockSlices_recompletedMobilityStrength {P N : ℕ} (Y : Fin P → Fin N → Vec3)
    (c : Fin P → Vec3) (F : Fin P × (Fin 3 ⊕ Fin 3) → ℝ) (lam : Fin P × Fin N × Fin 3 → ℝ) :
    ofBlockSlices (recompletedMobilityStrength Y c F lam) =
      (1 - multiMobilityProj Y c) *ᵥ lam + multiMobilityCompletion0 Y c F :=
  blockVec_ext fun k ↦ by
    rw [blockSlice_ofBlockSlices, recompletedMobilityStrength_def, blockSlice_add,
      blockSlice_one_sub_multiMobilityProj_mulVec, blockSlice_multiMobilityCompletion0]

/-- Recompleted multi-body Stokeslet MFS velocity field. -/
def recompletedMobilityVel {P N : ℕ} (μ : ℝ) (Y : Fin P → Fin N → Vec3) (c : Fin P → Vec3)
    (F : Fin P × (Fin 3 ⊕ Fin 3) → ℝ) (lam : Fin P × Fin N × Fin 3 → ℝ) (x : Vec3) : Vec3 :=
  stokesMfsVel μ Y (recompletedMobilityStrength Y c F lam) x
/-- Unfolding formula for `recompletedMobilityVel`. -/
theorem recompletedMobilityVel_def {P N : ℕ} (μ : ℝ) (Y : Fin P → Fin N → Vec3) (c : Fin P → Vec3)
    (F : Fin P × (Fin 3 ⊕ Fin 3) → ℝ) (lam : Fin P × Fin N × Fin 3 → ℝ) :
    recompletedMobilityVel μ Y c F lam =
      stokesMfsVel μ Y (recompletedMobilityStrength Y c F lam) := by rfl
/-- Pointwise evaluation of `recompletedMobilityVel`. -/
@[simp, grind =] theorem recompletedMobilityVel_apply {P N : ℕ} (μ : ℝ) (Y : Fin P → Fin N → Vec3)
    (c : Fin P → Vec3) (F : Fin P × (Fin 3 ⊕ Fin 3) → ℝ) (lam : Fin P × Fin N × Fin 3 → ℝ)
    (x : Vec3) : recompletedMobilityVel μ Y c F lam x =
      stokesMfsVel μ Y (recompletedMobilityStrength Y c F lam) x := by rfl

/-- Recompleted multi-body Stokeslet MFS pressure field. -/
def recompletedMobilityPress {P N : ℕ} (Y : Fin P → Fin N → Vec3) (c : Fin P → Vec3)
    (F : Fin P × (Fin 3 ⊕ Fin 3) → ℝ) (lam : Fin P × Fin N × Fin 3 → ℝ) (x : Vec3) : ℝ :=
  stokesMfsPress Y (recompletedMobilityStrength Y c F lam) x
/-- Unfolding formula for `recompletedMobilityPress`. -/
theorem recompletedMobilityPress_def {P N : ℕ} (Y : Fin P → Fin N → Vec3) (c : Fin P → Vec3)
    (F : Fin P × (Fin 3 ⊕ Fin 3) → ℝ) (lam : Fin P × Fin N × Fin 3 → ℝ) :
    recompletedMobilityPress Y c F lam =
      stokesMfsPress Y (recompletedMobilityStrength Y c F lam) := by rfl
/-- Pointwise evaluation of `recompletedMobilityPress`. -/
@[simp, grind =] theorem recompletedMobilityPress_apply {P N : ℕ} (Y : Fin P → Fin N → Vec3)
    (c : Fin P → Vec3) (F : Fin P × (Fin 3 ⊕ Fin 3) → ℝ) (lam : Fin P × Fin N × Fin 3 → ℝ)
    (x : Vec3) : recompletedMobilityPress Y c F lam x =
      stokesMfsPress Y (recompletedMobilityStrength Y c F lam) x := by rfl

/-- Stacked rigid-body twist extraction $U = -K_N^T \lambda$ from `lam`. -/
def mobilityExtractTwist {P N : ℕ} (Y : Fin P → Fin N → Vec3) (c : Fin P → Vec3)
    (lam : Fin P × Fin N × Fin 3 → ℝ) : Fin P × (Fin 3 ⊕ Fin 3) → ℝ :=
  -((multiRigidBodyMatrix Y c)ᵀ *ᵥ lam)
/-- Unfolding formula for `mobilityExtractTwist`. -/
theorem mobilityExtractTwist_def {P N : ℕ} (Y : Fin P → Fin N → Vec3) (c : Fin P → Vec3)
    (lam : Fin P × Fin N × Fin 3 → ℝ) :
    mobilityExtractTwist Y c lam = -((multiRigidBodyMatrix Y c)ᵀ *ᵥ lam) := by rfl
/-- Single-body slice of `mobilityExtractTwist Y c lam` on particle `k`. -/
@[simp, grind =] theorem blockSlice_mobilityExtractTwist {P N : ℕ} (Y : Fin P → Fin N → Vec3)
    (c : Fin P → Vec3) (lam : Fin P × Fin N × Fin 3 → ℝ) (k : Fin P) :
    blockSlice (mobilityExtractTwist Y c lam) k =
      -((rigidBodyMatrix (Y k) (c k))ᵀ *ᵥ blockSlice lam k) := by
  rw [mobilityExtractTwist_def, blockSlice_neg, blockSlice_transpose_multiRigidBodyMatrix_mulVec]

/-- Completion velocity vector $u_0 = S \lambda_0$ for the mobility right-hand side. -/
def mobilityRhs0 {P M N : ℕ} (μ : ℝ) (X : Fin P → Fin M → Vec3) (Y : Fin P → Fin N → Vec3)
    (c : Fin P → Vec3) (F : Fin P × (Fin 3 ⊕ Fin 3) → ℝ) : Fin P × Fin M × Fin 3 → ℝ :=
  stokesMfsMatrix μ X Y *ᵥ multiMobilityCompletion0 Y c F
/-- Unfolding formula for `mobilityRhs0`. -/
theorem mobilityRhs0_def {P M N : ℕ} (μ : ℝ) (X : Fin P → Fin M → Vec3) (Y : Fin P → Fin N → Vec3)
    (c : Fin P → Vec3) (F : Fin P × (Fin 3 ⊕ Fin 3) → ℝ) :
    mobilityRhs0 μ X Y c F = stokesMfsMatrix μ X Y *ᵥ multiMobilityCompletion0 Y c F := by rfl
private lemma blockSlice_mobilityRhs0 {P M N : ℕ} (μ : ℝ) (X : Fin P → Fin M → Vec3)
    (Y : Fin P → Fin N → Vec3) (c : Fin P → Vec3) (F : Fin P × (Fin 3 ⊕ Fin 3) → ℝ) (k : Fin P) :
    blockSlice (mobilityRhs0 μ X Y c F) k = ∑ k' : Fin P,
      stokesMfsBlock μ (X k) (Y k') *ᵥ mobilityCompletion0 (Y k') (c k') (blockSlice F k') := by
  rw [mobilityRhs0_def, stokesMfsMatrix_def, blockSlice_fromBlockMatrix_mulVec]
  exact Finset.sum_congr rfl fun k' _ ↦ by rw [blockSlice_multiMobilityCompletion0]

/-- Single-body recompleted mobility diagonal block $S^{(kk)}(I - L^{(k)}) + L_r^{(k)}$. -/
def oneBodyMobilityBlock {M N : ℕ} (μ : ℝ) (X : Fin M → Vec3) (Y : Fin N → Vec3) (c : Vec3) :
    Matrix (Fin M × Fin 3) (Fin N × Fin 3) ℝ :=
  recompletedDiagBlock (stokesMfsBlock μ X Y) (mobilityProj Y c) (mobilityRect X Y c)
/-- Unfolding formula for `oneBodyMobilityBlock`. -/
theorem oneBodyMobilityBlock_def {M N : ℕ} (μ : ℝ) (X : Fin M → Vec3) (Y : Fin N → Vec3)
    (c : Vec3) : oneBodyMobilityBlock μ X Y c =
      recompletedDiagBlock (stokesMfsBlock μ X Y) (mobilityProj Y c) (mobilityRect X Y c) := by rfl
private lemma oneBodyMobilityBlock_eq {M N : ℕ} (μ : ℝ) (X : Fin M → Vec3) (Y : Fin N → Vec3)
    (c : Vec3) : oneBodyMobilityBlock μ X Y c =
      stokesMfsBlock μ X Y * (1 - mobilityProj Y c) + mobilityRect X Y c := by rfl

/-- Repaired global mobility MFS matrix $S(I - L) + L_r$ with source-projected off-diagonals. -/
def mobilitySystemMatrix {P M N : ℕ} (μ : ℝ) (X : Fin P → Fin M → Vec3) (Y : Fin P → Fin N → Vec3)
    (c : Fin P → Vec3) : Matrix (Fin P × Fin M × Fin 3) (Fin P × Fin N × Fin 3) ℝ :=
  fromBlockMatrix fun k k' ↦ if k = k' then oneBodyMobilityBlock μ (X k) (Y k) (c k)
    else stokesMfsBlock μ (X k) (Y k') * (1 - mobilityProj (Y k') (c k'))
/-- Unfolding formula for `mobilitySystemMatrix`. -/
theorem mobilitySystemMatrix_def {P M N : ℕ} (μ : ℝ) (X : Fin P → Fin M → Vec3)
    (Y : Fin P → Fin N → Vec3) (c : Fin P → Vec3) : mobilitySystemMatrix μ X Y c =
      fromBlockMatrix fun k k' ↦ if k = k' then oneBodyMobilityBlock μ (X k) (Y k) (c k)
        else stokesMfsBlock μ (X k) (Y k') * (1 - mobilityProj (Y k') (c k')) := by rfl
/-- Entrywise evaluation of `mobilitySystemMatrix`. -/
@[simp, grind =] theorem mobilitySystemMatrix_apply {P M N : ℕ} (μ : ℝ) (X : Fin P → Fin M → Vec3)
    (Y : Fin P → Fin N → Vec3) (c : Fin P → Vec3) (k k' : Fin P) (r : Fin M × Fin 3)
    (s : Fin N × Fin 3) : mobilitySystemMatrix μ X Y c (k, r) (k', s) =
      (if k = k' then oneBodyMobilityBlock μ (X k) (Y k) (c k)
       else stokesMfsBlock μ (X k) (Y k') * (1 - mobilityProj (Y k') (c k'))) r s := by rfl
private lemma mobilitySystemMatrix_eq_add {P M N : ℕ} (μ : ℝ) (X : Fin P → Fin M → Vec3)
    (Y : Fin P → Fin N → Vec3) (c : Fin P → Vec3) : mobilitySystemMatrix μ X Y c =
      stokesMfsMatrix μ X Y * (1 - multiMobilityProj Y c) + multiMobilityRect X Y c := by
  rw [mobilitySystemMatrix_def, stokesMfsMatrix_def, one_sub_multiMobilityProj_eq_blockDiagMatrix,
    fromBlockMatrix_mul_blockDiagMatrix, multiMobilityRect_def]
  ext ⟨k, r⟩ ⟨k', s⟩; rcases eq_or_ne k k' with rfl | hne <;> simp [oneBodyMobilityBlock_eq, *]
private lemma blockSlice_mobilitySystemMatrix_mulVec {P M N : ℕ} (μ : ℝ) (X : Fin P → Fin M → Vec3)
    (Y : Fin P → Fin N → Vec3) (c : Fin P → Vec3) (lam : Fin P × Fin N × Fin 3 → ℝ) (k : Fin P) :
    blockSlice (mobilitySystemMatrix μ X Y c *ᵥ lam) k =
      oneBodyMobilityBlock μ (X k) (Y k) (c k) *ᵥ blockSlice lam k + ∑ k' ∈ Finset.univ.erase k,
        (stokesMfsBlock μ (X k) (Y k') * (1 - mobilityProj (Y k') (c k'))) *ᵥ
          blockSlice lam k' := by
  rw [mobilitySystemMatrix_def, blockSlice_fromBlockMatrix_mulVec,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]; simp only [↓reduceIte]; congr 1
  exact Finset.sum_congr rfl fun k' hk' ↦ by
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hk')]

/-- Literal global mobility MFS matrix with target-body projector `1 - mobilityProj (Y k) (c k)`
on off-diagonal blocks `k ≠ k'`. -/
def literalMobilitySystemMatrix {P M N : ℕ} (μ : ℝ) (X : Fin P → Fin M → Vec3)
    (Y : Fin P → Fin N → Vec3) (c : Fin P → Vec3) :
    Matrix (Fin P × Fin M × Fin 3) (Fin P × Fin N × Fin 3) ℝ :=
  fromBlockMatrix fun k k' ↦ if k = k' then oneBodyMobilityBlock μ (X k) (Y k) (c k)
    else stokesMfsBlock μ (X k) (Y k') * (1 - mobilityProj (Y k) (c k))
/-- Unfolding formula for `literalMobilitySystemMatrix`. -/
theorem literalMobilitySystemMatrix_def {P M N : ℕ} (μ : ℝ) (X : Fin P → Fin M → Vec3)
    (Y : Fin P → Fin N → Vec3) (c : Fin P → Vec3) : literalMobilitySystemMatrix μ X Y c =
      fromBlockMatrix fun k k' ↦ if k = k' then oneBodyMobilityBlock μ (X k) (Y k) (c k)
        else stokesMfsBlock μ (X k) (Y k') * (1 - mobilityProj (Y k) (c k)) := by rfl
/-- Entrywise evaluation of `literalMobilitySystemMatrix`. -/
@[simp, grind =] theorem literalMobilitySystemMatrix_apply {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → Vec3) (Y : Fin P → Fin N → Vec3) (c : Fin P → Vec3) (k k' : Fin P)
    (r : Fin M × Fin 3) (s : Fin N × Fin 3) : literalMobilitySystemMatrix μ X Y c (k, r) (k', s) =
      (if k = k' then oneBodyMobilityBlock μ (X k) (Y k) (c k)
       else stokesMfsBlock μ (X k) (Y k') * (1 - mobilityProj (Y k) (c k))) r s := by rfl
/-- Same-orientation coincidence: when all particles share the same rigid-body projector,
`literalMobilitySystemMatrix` coincides with `mobilitySystemMatrix`. -/
theorem literalMobilitySystemMatrix_eq_of_eq_proj {P M N : ℕ} (μ : ℝ) (X : Fin P → Fin M → Vec3)
    (Y : Fin P → Fin N → Vec3) (c : Fin P → Vec3)
    (hproj : ∀ k k', mobilityProj (Y k) (c k) = mobilityProj (Y k') (c k')) :
    literalMobilitySystemMatrix μ X Y c = mobilitySystemMatrix μ X Y c := by
  ext ⟨k, r⟩ ⟨k', s⟩; simp [hproj k k']

private lemma stokesMfsMatrix_mulVec_recompleted {P M N : ℕ} {μ : ℝ} {X : Fin P → Fin M → Vec3}
    {Y : Fin P → Fin N → Vec3} {c : Fin P → Vec3} {F : Fin P × (Fin 3 ⊕ Fin 3) → ℝ}
    {lam : Fin P × Fin N × Fin 3 → ℝ}
    (hsol : mobilitySystemMatrix μ X Y c *ᵥ lam = -mobilityRhs0 μ X Y c F) :
    stokesMfsMatrix μ X Y *ᵥ ofBlockSlices (recompletedMobilityStrength Y c F lam) =
      multiRigidBodyMatrix X c *ᵥ mobilityExtractTwist Y c lam := by
  rw [ofBlockSlices_recompletedMobilityStrength, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    ← mobilityRhs0_def, mobilityExtractTwist_def, ← neg_multiMobilityRect_mulVec]
  have h0 := add_eq_zero_iff_eq_neg.mpr hsol
  rw [mobilitySystemMatrix_eq_add, Matrix.add_mulVec] at h0
  exact eq_neg_of_add_eq_zero_left (by convert h0 using 1; abel)

private lemma recompletedMobility_collocation {P M N : ℕ} {μ : ℝ} {X : Fin P → Fin M → Vec3}
    {Y : Fin P → Fin N → Vec3} {c : Fin P → Vec3} {F : Fin P × (Fin 3 ⊕ Fin 3) → ℝ}
    {lam : Fin P × Fin N × Fin 3 → ℝ}
    (hsol : mobilitySystemMatrix μ X Y c *ᵥ lam = -mobilityRhs0 μ X Y c F) (k : Fin P) (i : Fin M) :
    recompletedMobilityVel μ Y c F lam (X k i) =
      rigidBodyVelField (c k) (blockSlice (mobilityExtractTwist Y c lam) k) (X k i) := by
  apply WithLp.ofLp_injective 2; ext α
  have hslice := (funext (blockSlice_ofBlockSlices (recompletedMobilityStrength Y c F lam))).symm
  rw [recompletedMobilityVel_apply, hslice, stokesMfsVel_collocation,
    stokesMfsMatrix_mulVec_recompleted hsol, multiRigidBodyMatrix_mulVec_apply]; rfl

/-- **Repaired Stokes mobility formulation.** When `0 < μ`, each `Y k` is non-collinear inside
`Ω k`, and `lam` solves `mobilitySystemMatrix`, the recompleted flow satisfies the homogeneous
Stokes PDE on `multiBodyExt Ω`, decays at infinity, matches `mobilityExtractTwist Y c lam` on `X`,
and realizes `F`. -/
theorem mobility_formulation {P M N : ℕ} {Ω : Fin P → Set Vec3} {μ : ℝ} (hμ : 0 < μ)
    {X : Fin P → Fin M → Vec3} {Y : Fin P → Fin N → Vec3} (hY_nc : ∀ k, AreNonCollinear (Y k))
    (hY_in : ∀ k j, Y k j ∈ Ω k) {c : Fin P → Vec3} {F : Fin P × (Fin 3 ⊕ Fin 3) → ℝ}
    {lam : Fin P × Fin N × Fin 3 → ℝ}
    (hsol : mobilitySystemMatrix μ X Y c *ᵥ lam = -mobilityRhs0 μ X Y c F) :
    TauCeti.PDE.IsHomogeneousStokesOn (multiBodyExt Ω) μ
        (recompletedMobilityVel μ Y c F lam) (recompletedMobilityPress Y c F lam) ∧
      (Tendsto (recompletedMobilityVel μ Y c F lam) (cocompact Vec3) (nhds 0) ∧
        Tendsto (recompletedMobilityPress Y c F lam) (cocompact Vec3) (nhds 0)) ∧
      (∀ k i, recompletedMobilityVel μ Y c F lam (X k i) =
        rigidBodyVelField (c k) (blockSlice (mobilityExtractTwist Y c lam) k) (X k i)) ∧
      (multiRigidBodyMatrix Y c)ᵀ *ᵥ ofBlockSlices (recompletedMobilityStrength Y c F lam) = F :=
  ⟨isHomogeneousStokesOn_stokesMfs hμ hY_in _,
    ⟨tendsto_stokesMfsVel_cocompact hμ Y _, tendsto_stokesMfsPress_cocompact Y _⟩,
    recompletedMobility_collocation hsol, by
      rw [ofBlockSlices_recompletedMobilityStrength]
      exact transpose_multiRigidBodyMatrix_mulVec_recompleted hY_nc c F lam⟩

/-- Continuous spherical hydrodynamic traction corollary for the recompleted mobility flow. -/
theorem mobility_formulation_sphereTraction {P N : ℕ} {c : Fin P → Vec3} {R : Fin P → ℝ} {μ : ℝ}
    (hR : ∀ k, 0 < R k) (hμ : 0 < μ) (hsep : Pairwise fun k₁ k₂ ↦ R k₁ + R k₂ < dist (c k₁) (c k₂))
    {Y : Fin P → Fin N → Vec3} (hY_nc : ∀ k, AreNonCollinear (Y k))
    (hY_in : ∀ k j, Y k j ∈ Metric.ball (c k) (R k)) (F : Fin P × (Fin 3 ⊕ Fin 3) → ℝ)
    (lam : Fin P × Fin N × Fin 3 → ℝ) (k : Fin P) :
    rigidPair (sphereFluidForce (c k) (R k) μ
        (recompletedMobilityVel μ Y c F lam) (recompletedMobilityPress Y c F lam)).ofLp
      (sphereFluidTorque (c k) (R k) μ
        (recompletedMobilityVel μ Y c F lam) (recompletedMobilityPress Y c F lam)).ofLp =
      blockSlice F k := by
  have hslice := (funext (blockSlice_ofBlockSlices (recompletedMobilityStrength Y c F lam))).symm
  rw [recompletedMobilityVel_def, recompletedMobilityPress_def, hslice,
    sphereTraction_stokesMfs_eq_transpose_multiRigidBodyMatrix hR hμ hsep hY_in,
    ofBlockSlices_recompletedMobilityStrength,
    transpose_multiRigidBodyMatrix_mulVec_recompleted hY_nc c F lam]

/-! ### Resistance-mobility equivalence, nullspace removal, saddle point, and preconditioning -/

/-- Forward collocation equivalence from recompleted mobility to constrained resistance. -/
theorem resistance_sol_of_mobility_sol {P M N : ℕ} {μ : ℝ} {X : Fin P → Fin M → Vec3}
    {Y : Fin P → Fin N → Vec3} (hY_nc : ∀ k, AreNonCollinear (Y k)) {c : Fin P → Vec3}
    {F : Fin P × (Fin 3 ⊕ Fin 3) → ℝ} {lam : Fin P × Fin N × Fin 3 → ℝ}
    (hsol : mobilitySystemMatrix μ X Y c *ᵥ lam = -mobilityRhs0 μ X Y c F) :
    let β := ofBlockSlices (recompletedMobilityStrength Y c F lam)
    let U := mobilityExtractTwist Y c lam
    stokesMfsMatrix μ X Y *ᵥ β = multiRigidBodyMatrix X c *ᵥ U ∧
      (multiRigidBodyMatrix Y c)ᵀ *ᵥ β = F :=
  ⟨stokesMfsMatrix_mulVec_recompleted hsol, by
    rw [ofBlockSlices_recompletedMobilityStrength]
    exact transpose_multiRigidBodyMatrix_mulVec_recompleted hY_nc c F lam⟩

/-- Converse collocation equivalence from constrained resistance to recompleted mobility. -/
theorem mobility_sol_of_resistance_sol {P M N : ℕ} {μ : ℝ} {X : Fin P → Fin M → Vec3}
    {Y : Fin P → Fin N → Vec3} (hY_nc : ∀ k, AreNonCollinear (Y k)) {c : Fin P → Vec3}
    {F U : Fin P × (Fin 3 ⊕ Fin 3) → ℝ} {β : Fin P × Fin N × Fin 3 → ℝ}
    (hS : stokesMfsMatrix μ X Y *ᵥ β = multiRigidBodyMatrix X c *ᵥ U)
    (hF : (multiRigidBodyMatrix Y c)ᵀ *ᵥ β = F) :
    let lam := (1 - multiMobilityProj Y c) *ᵥ β - multiMobilityCompletion0 Y c U
    mobilitySystemMatrix μ X Y c *ᵥ lam = -mobilityRhs0 μ X Y c F ∧
      ofBlockSlices (recompletedMobilityStrength Y c F lam) = β ∧
      mobilityExtractTwist Y c lam = U := by
  intro lam
  have hproj_lam : (1 - multiMobilityProj Y c) *ᵥ lam = (1 - multiMobilityProj Y c) *ᵥ β := by
    change (1 - multiMobilityProj Y c) *ᵥ
      ((1 - multiMobilityProj Y c) *ᵥ β - multiMobilityCompletion0 Y c U) = _
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, one_sub_multiMobilityProj_mul_self hY_nc,
      one_sub_multiMobilityProj_mulVec_multiMobilityCompletion0 hY_nc, sub_zero]
  have hβ_rec : ofBlockSlices (recompletedMobilityStrength Y c F lam) = β := by
    rw [ofBlockSlices_recompletedMobilityStrength, hproj_lam, ← hF,
      ← multiMobilityProj_mulVec_eq_multiMobilityCompletion0, Matrix.sub_mulVec, Matrix.one_mulVec,
      sub_add_cancel]
  have hU_rec : mobilityExtractTwist Y c lam = U := by
    rw [mobilityExtractTwist_def]; simp only [lam, Matrix.mulVec_sub,
      transpose_multiRigidBodyMatrix_mulVec_one_sub_multiMobilityProj hY_nc,
      transpose_multiRigidBodyMatrix_mulVec_multiMobilityCompletion0 hY_nc, zero_sub, neg_neg]
  refine ⟨eq_neg_iff_add_eq_zero.mpr ?_, hβ_rec, hU_rec⟩
  have hmul := congrArg (stokesMfsMatrix μ X Y).mulVec hβ_rec
  rw [ofBlockSlices_recompletedMobilityStrength, Matrix.mulVec_add, ← mobilityRhs0_def, hS,
    ← hU_rec, mobilityExtractTwist_def, ← neg_multiMobilityRect_mulVec] at hmul
  rw [mobilitySystemMatrix_eq_add, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
  exact sub_eq_zero.mp (by convert sub_eq_zero.mpr hmul using 1; abel)

/-- One-body rigid-subspace nullspace removal characterization for `oneBodyMobilityBlock`. -/
theorem mulVec_oneBodyMobilityBlock_injective_iff {M N : ℕ} (μ : ℝ) {X : Fin M → Vec3}
    {Y : Fin N → Vec3} (hX : AreNonCollinear X) (hY : AreNonCollinear Y) (c : Vec3) :
    Function.Injective (oneBodyMobilityBlock μ X Y c).mulVec ↔
      ∀ (β : Fin N × Fin 3 → ℝ) (U : Fin 3 ⊕ Fin 3 → ℝ), (rigidBodyMatrix Y c)ᵀ *ᵥ β = 0 →
        stokesMfsBlock μ X Y *ᵥ β = rigidBodyMatrix X c *ᵥ U → β = 0 := by
  constructor
  · intro hinj β U hβ0 hSU; let lam := β - mobilityCompletion0 Y c U
    have h1 : (1 - mobilityProj Y c) *ᵥ lam = β := by
      simp only [lam, Matrix.mulVec_sub, (one_sub_mobilityProj_mulVec_eq_self_iff hY c β).mpr hβ0,
        one_sub_mobilityProj_mulVec_mobilityCompletion0 hY, sub_zero]
    have h2 : mobilityRect X Y c *ᵥ lam = -(rigidBodyMatrix X c *ᵥ U) := by
      rw [mobilityRect_mulVec]; simp only [lam, Matrix.mulVec_sub, hβ0,
        transpose_rigidBodyMatrix_mulVec_mobilityCompletion0 hY, zero_sub, Matrix.mulVec_neg]
    have h0 : oneBodyMobilityBlock μ X Y c *ᵥ lam = oneBodyMobilityBlock μ X Y c *ᵥ 0 := by
      rw [Matrix.mulVec_zero, oneBodyMobilityBlock_eq, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
        h1, h2, hSU, add_neg_cancel]
    rw [← h1, hinj h0, Matrix.mulVec_zero]
  · intro htriv lam₁ lam₂ heq; let δ := lam₁ - lam₂
    have hδ : oneBodyMobilityBlock μ X Y c *ᵥ δ = 0 := by rw [Matrix.mulVec_sub, heq, sub_self]
    let β := (1 - mobilityProj Y c) *ᵥ δ; let U := -((rigidBodyMatrix Y c)ᵀ *ᵥ δ)
    have hSU : stokesMfsBlock μ X Y *ᵥ β = rigidBodyMatrix X c *ᵥ U := by
      rw [oneBodyMobilityBlock_eq, Matrix.add_mulVec, ← Matrix.mulVec_mulVec] at hδ
      exact (eq_neg_of_add_eq_zero_left hδ).trans (neg_mobilityRect_mulVec X Y c δ)
    have hβ0 := htriv β U (transpose_rigidBodyMatrix_mulVec_one_sub_mobilityProj hY c δ) hSU
    have hU0 : U = 0 := (mulVec_rigidBodyMatrix_injective_iff X c).mpr hX (by
      rw [← hSU, hβ0, Matrix.mulVec_zero, Matrix.mulVec_zero])
    have hL0 : mobilityProj Y c *ᵥ δ = 0 := by
      rw [mobilityProj_mulVec_eq_mobilityCompletion0, neg_eq_zero.mp hU0, mobilityCompletion0_zero]
    refine sub_eq_zero.mp (?_ : δ = 0)
    rw [show δ = β + mobilityProj Y c *ᵥ δ by
      change δ = (1 - mobilityProj Y c) *ᵥ δ + _; rw [Matrix.sub_mulVec, Matrix.one_mulVec,
        sub_add_cancel], hβ0, hL0, add_zero]

/-- Single-body constrained resistance-mobility saddle-point matrix. -/
def oneBodyMobilitySaddle {I J K : Type*} (S : Matrix I J ℝ) (K_M : Matrix I K ℝ)
    (K_N : Matrix J K ℝ) : Matrix (I ⊕ K) (J ⊕ K) ℝ := Matrix.fromBlocks S (-K_M) (-K_Nᵀ) 0
/-- Unfolding formula for `oneBodyMobilitySaddle`. -/
theorem oneBodyMobilitySaddle_def {I J K : Type*} (S : Matrix I J ℝ) (K_M : Matrix I K ℝ)
    (K_N : Matrix J K ℝ) : oneBodyMobilitySaddle S K_M K_N = Matrix.fromBlocks S (-K_M) (-K_Nᵀ) 0 :=
  by rfl
/-- Characterization of the single-body saddle-point linear system. -/
@[simp, grind =] theorem oneBodyMobilitySaddle_mulVec_eq_iff {I J K : Type*} [Fintype J] [Fintype K]
    (S : Matrix I J ℝ) (K_M : Matrix I K ℝ) (K_N : Matrix J K ℝ) (lam : J → ℝ) (U F : K → ℝ) :
    oneBodyMobilitySaddle S K_M K_N *ᵥ Sum.elim lam U = Sum.elim (0 : I → ℝ) (-F) ↔
      S *ᵥ lam = K_M *ᵥ U ∧ K_Nᵀ *ᵥ lam = F := by
  rw [oneBodyMobilitySaddle_def, Matrix.fromBlocks_mulVec]
  simp only [Matrix.neg_mulVec, Matrix.zero_mulVec, add_zero, Sum.elim_eq_iff, neg_inj]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h1), h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by simp [h1], h2⟩⟩

/-- Discrete single-body MFS resistance matrix $R = K_N^T S^+ K_M$. -/
def mfsResistanceMatrix {I J K : Type*} [Fintype I] [Fintype J] (K_N : Matrix J K ℝ)
    (S_pinv : Matrix J I ℝ) (K_M : Matrix I K ℝ) : Matrix K K ℝ := K_Nᵀ * S_pinv * K_M
/-- Unfolding formula for `mfsResistanceMatrix`. -/
theorem mfsResistanceMatrix_def {I J K : Type*} [Fintype I] [Fintype J] (K_N : Matrix J K ℝ)
    (S_pinv : Matrix J I ℝ) (K_M : Matrix I K ℝ) :
    mfsResistanceMatrix K_N S_pinv K_M = K_Nᵀ * S_pinv * K_M := by rfl
/-- Discrete single-body Schur-complement MFS mobility matrix $M = (K_N^T S^+ K_M)^{-1}$. -/
def mfsMobilitySchur {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]
    (K_N : Matrix J K ℝ) (S_pinv : Matrix J I ℝ) (K_M : Matrix I K ℝ) : Matrix K K ℝ :=
  (mfsResistanceMatrix K_N S_pinv K_M)⁻¹
/-- Unfolding formula for `mfsMobilitySchur`. -/
theorem mfsMobilitySchur_def {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]
    (K_N : Matrix J K ℝ) (S_pinv : Matrix J I ℝ) (K_M : Matrix I K ℝ) :
    mfsMobilitySchur K_N S_pinv K_M = (mfsResistanceMatrix K_N S_pinv K_M)⁻¹ := by rfl

/-- Schur-complement rigid-velocity extraction for any solution of `oneBodyMobilitySaddle`. -/
theorem mfsMobilitySchur_mulVec_of_saddle_sol {I J K : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] [Fintype K] [DecidableEq K] {S : Matrix I J ℝ} {S_pinv : Matrix J I ℝ}
    {K_M : Matrix I K ℝ} {K_N : Matrix J K ℝ} (hleft : S_pinv * S = 1)
    (hunit : IsUnit (mfsResistanceMatrix K_N S_pinv K_M)) {lam : J → ℝ} {U F : K → ℝ}
    (hsol : oneBodyMobilitySaddle S K_M K_N *ᵥ Sum.elim lam U = Sum.elim (0 : I → ℝ) (-F)) :
    mfsMobilitySchur K_N S_pinv K_M *ᵥ F = U ∧ lam = S_pinv *ᵥ (K_M *ᵥ U) := by
  obtain ⟨hS, hKt⟩ := (oneBodyMobilitySaddle_mulVec_eq_iff S K_M K_N lam U F).mp hsol
  have hlam : lam = S_pinv *ᵥ (K_M *ᵥ U) := by
    rw [← hS, Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec]
  have hRU : mfsResistanceMatrix K_N S_pinv K_M *ᵥ U = F := by
    rw [mfsResistanceMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← hlam, hKt]
  have hinv := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  exact ⟨by rw [mfsMobilitySchur_def, ← hRU, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec], hlam⟩

/-- Converse Schur-complement existence when `K_M *ᵥ (mfsMobilitySchur ... *ᵥ F) ∈
Set.range S.mulVec`. -/
theorem exists_oneBodyMobilitySaddle_sol_of_range {I J K : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] [Fintype K] [DecidableEq K] {S : Matrix I J ℝ} {S_pinv : Matrix J I ℝ}
    {K_M : Matrix I K ℝ} {K_N : Matrix J K ℝ} (hleft : S_pinv * S = 1)
    (hunit : IsUnit (mfsResistanceMatrix K_N S_pinv K_M)) {F : K → ℝ}
    (hrange : K_M *ᵥ (mfsMobilitySchur K_N S_pinv K_M *ᵥ F) ∈ Set.range S.mulVec) :
    let U := mfsMobilitySchur K_N S_pinv K_M *ᵥ F; let lam := S_pinv *ᵥ (K_M *ᵥ U)
    oneBodyMobilitySaddle S K_M K_N *ᵥ Sum.elim lam U = Sum.elim (0 : I → ℝ) (-F) := by
  intro U lam; rw [oneBodyMobilitySaddle_mulVec_eq_iff]; obtain ⟨ξ, hξ⟩ := hrange
  have hmul := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  refine ⟨by change S *ᵥ (S_pinv *ᵥ _) = _; rw [← hξ]; congr 1
             rw [Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec], ?_⟩
  rw [show K_Nᵀ *ᵥ lam = mfsResistanceMatrix K_N S_pinv K_M *ᵥ U by
    simp [lam, mfsResistanceMatrix_def, Matrix.mul_assoc, Matrix.mulVec_mulVec],
    show U = (mfsResistanceMatrix K_N S_pinv K_M)⁻¹ *ᵥ F from rfl,
    Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]

/-- Single-body solvability equivalence between `oneBodyMobilitySaddle` and
`oneBodyMobilityBlock`. -/
theorem oneBodyMobilitySaddle_iff_recompleted {M N : ℕ} (μ : ℝ) (X : Fin M → Vec3)
    {Y : Fin N → Vec3} (hY : AreNonCollinear Y) (c : Vec3) (F : Fin 3 ⊕ Fin 3 → ℝ) :
    (∃ (β : Fin N × Fin 3 → ℝ) (U : Fin 3 ⊕ Fin 3 → ℝ),
      oneBodyMobilitySaddle (stokesMfsBlock μ X Y) (rigidBodyMatrix X c) (rigidBodyMatrix Y c) *ᵥ
        Sum.elim β U = Sum.elim (0 : Fin M × Fin 3 → ℝ) (-F)) ↔
      ∃ lam : Fin N × Fin 3 → ℝ, oneBodyMobilityBlock μ X Y c *ᵥ lam =
        -(stokesMfsBlock μ X Y *ᵥ mobilityCompletion0 Y c F) := by
  constructor
  · rintro ⟨β, U, hsol⟩
    obtain ⟨hS, hF⟩ := (oneBodyMobilitySaddle_mulVec_eq_iff _ _ _ β U F).mp hsol
    let lam := (1 - mobilityProj Y c) *ᵥ β - mobilityCompletion0 Y c U
    have h1 : (1 - mobilityProj Y c) *ᵥ lam = β - mobilityCompletion0 Y c F := by
      change (1 - mobilityProj Y c) *ᵥ ((1 - mobilityProj Y c) *ᵥ β - _) = _
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, one_sub_mobilityProj_mul_self hY,
        one_sub_mobilityProj_mulVec_mobilityCompletion0 hY, sub_zero, ← hF,
        ← mobilityProj_mulVec_eq_mobilityCompletion0, Matrix.sub_mulVec, Matrix.one_mulVec]
    have h2 : mobilityRect X Y c *ᵥ lam = -(rigidBodyMatrix X c *ᵥ U) := by
      change mobilityRect X Y c *ᵥ ((1 - mobilityProj Y c) *ᵥ β - _) = _
      rw [mobilityRect_mulVec, Matrix.mulVec_sub,
        transpose_rigidBodyMatrix_mulVec_one_sub_mobilityProj hY,
        transpose_rigidBodyMatrix_mulVec_mobilityCompletion0 hY, zero_sub, Matrix.mulVec_neg]
    exact ⟨lam, by rw [oneBodyMobilityBlock_eq, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, h1, h2,
      Matrix.mulVec_sub, hS]; abel⟩
  · rintro ⟨lam, hlam⟩; let β := (1 - mobilityProj Y c) *ᵥ lam + mobilityCompletion0 Y c F
    refine ⟨β, -((rigidBodyMatrix Y c)ᵀ *ᵥ lam), (oneBodyMobilitySaddle_mulVec_eq_iff _ _ _ _ _
      F).mpr ⟨?_, transpose_rigidBodyMatrix_mulVec_recompleted hY c F lam⟩⟩
    have h0 := add_eq_zero_iff_eq_neg.mpr hlam
    rw [oneBodyMobilityBlock_eq, Matrix.add_mulVec, ← Matrix.mulVec_mulVec] at h0
    refine (Matrix.mulVec_add _ _ _).trans
      ((eq_neg_of_add_eq_zero_left ?_).trans (neg_mobilityRect_mulVec X Y c lam))
    convert h0 using 1; abel

/-- Global square matrix of the one-body right-preconditioned recompleted Stokes mobility system. -/
def mobilityPrecondMatrix {P M N : ℕ} (μ : ℝ) (X : Fin P → Fin M → Vec3) (Y : Fin P → Fin N → Vec3)
    (c : Fin P → Vec3) (PinvL : Fin P → Matrix (Fin N × Fin 3) (Fin M × Fin 3) ℝ) :
    Matrix (Fin P × Fin M × Fin 3) (Fin P × Fin M × Fin 3) ℝ :=
  recompletedPrecondMatrix (fun k k' ↦ stokesMfsBlock μ (X k) (Y k'))
    (fun k ↦ mobilityProj (Y k) (c k)) PinvL
/-- Unfolding formula for `mobilityPrecondMatrix`. -/
theorem mobilityPrecondMatrix_def {P M N : ℕ} (μ : ℝ) (X : Fin P → Fin M → Vec3)
    (Y : Fin P → Fin N → Vec3) (c : Fin P → Vec3)
    (PinvL : Fin P → Matrix (Fin N × Fin 3) (Fin M × Fin 3) ℝ) :
    mobilityPrecondMatrix μ X Y c PinvL = recompletedPrecondMatrix
      (fun k k' ↦ stokesMfsBlock μ (X k) (Y k')) (fun k ↦ mobilityProj (Y k) (c k)) PinvL := by rfl
/-- Four-stage fast matrix-vector product for the right-preconditioned Stokes mobility system. -/
def mobilityPrecondMatvec {P M N : ℕ} (μ : ℝ) (X : Fin P → Fin M → Vec3) (Y : Fin P → Fin N → Vec3)
    (c : Fin P → Vec3) (PinvL : Fin P → Matrix (Fin N × Fin 3) (Fin M × Fin 3) ℝ)
    (γ : Fin P × Fin M × Fin 3 → ℝ) : Fin P × Fin M × Fin 3 → ℝ :=
  recompletedPrecondMatvec (fun k k' ↦ stokesMfsBlock μ (X k) (Y k'))
    (fun k ↦ mobilityProj (Y k) (c k)) PinvL γ
/-- Unfolding formula for `mobilityPrecondMatvec`. -/
theorem mobilityPrecondMatvec_def {P M N : ℕ} (μ : ℝ) (X : Fin P → Fin M → Vec3)
    (Y : Fin P → Fin N → Vec3) (c : Fin P → Vec3)
    (PinvL : Fin P → Matrix (Fin N × Fin 3) (Fin M × Fin 3) ℝ) (γ : Fin P × Fin M × Fin 3 → ℝ) :
    mobilityPrecondMatvec μ X Y c PinvL γ = recompletedPrecondMatvec
      (fun k k' ↦ stokesMfsBlock μ (X k) (Y k')) (fun k ↦ mobilityProj (Y k) (c k)) PinvL γ := by
  rfl
/-- **Exact four-stage `matvec` equivalence** for `mobilityPrecondMatrix`. -/
theorem mobilityPrecondMatvec_eq_mulVec {P M N : ℕ} (μ : ℝ) (X : Fin P → Fin M → Vec3)
    (Y : Fin P → Fin N → Vec3) (c : Fin P → Vec3)
    (PinvL : Fin P → Matrix (Fin N × Fin 3) (Fin M × Fin 3) ℝ) (γ : Fin P × Fin M × Fin 3 → ℝ) :
    mobilityPrecondMatvec μ X Y c PinvL γ = mobilityPrecondMatrix μ X Y c PinvL *ᵥ γ := by
  rw [mobilityPrecondMatvec_def, mobilityPrecondMatrix_def]
  exact recompletedPrecondMatvec_eq_mulVec _ _ PinvL γ

private lemma mobilitySystem_row_iff {P M N : ℕ} (μ : ℝ) (X : Fin P → Fin M → Vec3)
    (Y : Fin P → Fin N → Vec3) (c : Fin P → Vec3) (F : Fin P × (Fin 3 ⊕ Fin 3) → ℝ)
    (lam : Fin P × Fin N × Fin 3 → ℝ) :
    mobilitySystemMatrix μ X Y c *ᵥ lam = -mobilityRhs0 μ X Y c F ↔ ∀ k : Fin P,
      recompletedDiagBlock (stokesMfsBlock μ (X k) (Y k)) (mobilityProj (Y k) (c k))
          (mobilityRect (X k) (Y k) (c k)) *ᵥ blockSlice lam k + ∑ k' ∈ Finset.univ.erase k,
        (stokesMfsBlock μ (X k) (Y k') * (1 - mobilityProj (Y k') (c k'))) *ᵥ blockSlice lam k' =
      -blockSlice (mobilityRhs0 μ X Y c F) k :=
  ⟨fun h k ↦ by
    have hk := congrArg (fun v ↦ blockSlice v k) h
    rwa [blockSlice_mobilitySystemMatrix_mulVec, blockSlice_neg, oneBodyMobilityBlock_def] at hk,
   fun h ↦ blockVec_ext fun k ↦ by
    rw [blockSlice_mobilitySystemMatrix_mulVec, blockSlice_neg, oneBodyMobilityBlock_def]
    exact h k⟩

/-- Solvability correspondence between `mobilitySystemMatrix` and `mobilityPrecondMatrix`. -/
theorem mobilityPrecond_sol_iff {P M N : ℕ} (μ : ℝ) (X : Fin P → Fin M → Vec3)
    (Y : Fin P → Fin N → Vec3) (c : Fin P → Vec3)
    (PinvL : Fin P → Matrix (Fin N × Fin 3) (Fin M × Fin 3) ℝ)
    (hleft : ∀ k, PinvL k * oneBodyMobilityBlock μ (X k) (Y k) (c k) = 1)
    (F : Fin P × (Fin 3 ⊕ Fin 3) → ℝ) :
    (∃ lam : Fin P × Fin N × Fin 3 → ℝ,
      mobilitySystemMatrix μ X Y c *ᵥ lam = -mobilityRhs0 μ X Y c F) ↔
      ∃ γ : Fin P × Fin M × Fin 3 → ℝ,
        (∀ k, oneBodyMobilityBlock μ (X k) (Y k) (c k) *ᵥ (PinvL k *ᵥ blockSlice γ k) =
          blockSlice γ k) ∧ mobilityPrecondMatrix μ X Y c PinvL *ᵥ γ = -mobilityRhs0 μ X Y c F := by
  simp_rw [mobilitySystem_row_iff]
  exact recompletedPrecond_sol_iff (fun k k' ↦ stokesMfsBlock μ (X k) (Y k'))
    (fun k ↦ mobilityProj (Y k) (c k)) (fun k ↦ mobilityRect (X k) (Y k) (c k)) PinvL
    hleft (mobilityRhs0 μ X Y c F)

/-- End-to-end preconditioned mobility theorem connecting `mobilityPrecondMatrix` to
`mobility_formulation`. -/
theorem preconditioned_mobility_formulation {P M N : ℕ} {Ω : Fin P → Set Vec3} {μ : ℝ} (hμ : 0 < μ)
    {X : Fin P → Fin M → Vec3} {Y : Fin P → Fin N → Vec3} (hY_nc : ∀ k, AreNonCollinear (Y k))
    (hY_in : ∀ k j, Y k j ∈ Ω k) {c : Fin P → Vec3}
    {PinvL : Fin P → Matrix (Fin N × Fin 3) (Fin M × Fin 3) ℝ} {F : Fin P × (Fin 3 ⊕ Fin 3) → ℝ}
    {γ : Fin P × Fin M × Fin 3 → ℝ}
    (hγ : ∀ k, oneBodyMobilityBlock μ (X k) (Y k) (c k) *ᵥ (PinvL k *ᵥ blockSlice γ k) =
      blockSlice γ k) (hsol : mobilityPrecondMatrix μ X Y c PinvL *ᵥ γ = -mobilityRhs0 μ X Y c F) :
    let lam := ofBlockSlices fun k ↦ PinvL k *ᵥ blockSlice γ k
    mobilitySystemMatrix μ X Y c *ᵥ lam = -mobilityRhs0 μ X Y c F ∧
      TauCeti.PDE.IsHomogeneousStokesOn (multiBodyExt Ω) μ
        (recompletedMobilityVel μ Y c F lam) (recompletedMobilityPress Y c F lam) ∧
      (Tendsto (recompletedMobilityVel μ Y c F lam) (cocompact Vec3) (nhds 0) ∧
        Tendsto (recompletedMobilityPress Y c F lam) (cocompact Vec3) (nhds 0)) ∧
      (∀ k i, recompletedMobilityVel μ Y c F lam (X k i) =
        rigidBodyVelField (c k) (blockSlice (mobilityExtractTwist Y c lam) k) (X k i)) ∧
      (multiRigidBodyMatrix Y c)ᵀ *ᵥ ofBlockSlices (recompletedMobilityStrength Y c F lam) = F := by
  intro lam
  have hlam := (mobilitySystem_row_iff μ X Y c F lam).mpr <| recompletedPrecond_sol_forward
    (fun k k' ↦ stokesMfsBlock μ (X k) (Y k')) (fun k ↦ mobilityProj (Y k) (c k))
    (fun k ↦ mobilityRect (X k) (Y k) (c k)) PinvL hγ hsol
  exact ⟨hlam, mobility_formulation hμ hY_nc hY_in hlam⟩

/-! ### Two-sphere multi-orientation counterexample and repaired mobility witness -/

private abbrev v3 (x y z : ℝ) : Vec3 := WithLp.toLp 2 ![x, y, z]
private def ringXY (r : ℝ) : Fin 4 → Vec3 := ![v3 r 0 0, v3 0 r 0, v3 (-r) 0 0, v3 0 (-r) 0]
private def ringXZ (r : ℝ) (c : Vec3) : Fin 4 → Vec3 :=
  ![c + v3 r 0 0, c + v3 0 0 r, c + v3 (-r) 0 0, c + v3 0 0 (-r)]
private def exC : Fin 2 → Vec3 := ![0, v3 4 0 0]
private def exR : Fin 2 → ℝ := ![1, 1]
private def exY : Fin 2 → Fin 4 → Vec3 := ![ringXY (1 / 2), ringXZ (1 / 2) (exC 1)]
private def exX : Fin 2 → Fin 4 → Vec3 := fun k ↦ ringXZ 1 (exC k)
private def modeVec (γ : Fin 3) : Fin 4 × Fin 3 → ℝ :=
  fun (j, α) ↦ if α = γ then match j with | 0 | 2 => 0 | 1 => 1 | 3 => -1 else 0
private abbrev modeY : Fin 4 × Fin 3 → ℝ := modeVec 1
private abbrev modeZ : Fin 4 × Fin 3 → ℝ := modeVec 2

private lemma exR_eq (k : Fin 2) : exR k = 1 := by
  rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;> rfl
private lemma exR_pos (k : Fin 2) : 0 < exR k := (exR_eq k).symm ▸ zero_lt_one
private lemma ex_sep : Pairwise fun k₁ k₂ : Fin 2 ↦ exR k₁ + exR k₂ < dist (exC k₁) (exC k₂) := by
  intro k₁ k₂ hne; rw [exR_eq, exR_eq]
  have h01 : dist (exC 0) (exC 1) = 4 := by
    rw [dist_comm, dist_eq_norm, show exC 0 = 0 from rfl, sub_zero, EuclideanSpace.norm_eq]
    simp [exC, v3, Fin.sum_univ_three]
  rcases Fin.exists_fin_two.mp ⟨k₁, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨k₂, rfl⟩ with rfl | rfl
  · exact absurd rfl hne
  · rw [h01]; norm_num
  · rw [dist_comm, h01]; norm_num
  · exact absurd rfl hne
private lemma exY_mem (k : Fin 2) (j : Fin 4) : exY k j ∈ Metric.ball (exC k) (exR k) := by
  rw [exR_eq, Metric.mem_ball, dist_eq_norm]
  have hsq : ‖exY k j - exC k‖ ^ 2 < 1 := by
    rw [EuclideanSpace.norm_sq_eq]; rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;>
      fin_cases j <;> norm_num [exY, ringXY, ringXZ, exC, v3, Fin.sum_univ_three]
  nlinarith [norm_nonneg (exY k j - exC k)]
private lemma exX_mem (k : Fin 2) (i : Fin 4) : exX k i ∈ frontier (sphereBodies exC exR k) := by
  rw [sphereBodies_def, exR_eq, frontier_ball _ one_ne_zero, Metric.mem_sphere, dist_eq_norm]
  have hsq : ‖exX k i - exC k‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; fin_cases i <;> norm_num [exX, ringXZ, v3, Fin.sum_univ_three]
  nlinarith [norm_nonneg (exX k i - exC k)]
private lemma exY_nc (k : Fin 2) : AreNonCollinear (exY k) := by
  rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
  · refine ⟨0, 1, 2, fun h0 ↦ ?_⟩
    have h2 := congrFun h0 2; norm_num [exY, ringXY, v3, cross_apply] at h2
  · refine ⟨0, 1, 2, fun h0 ↦ ?_⟩
    have h1 := congrFun h0 1; norm_num [exY, ringXZ, exC, v3, cross_apply] at h1
private lemma exX_nc (k : Fin 2) : AreNonCollinear (exX k) :=
  ⟨0, 1, 2, fun h0 ↦ by have h1 := congrFun h0 1; norm_num [exX, ringXZ, v3, cross_apply] at h1⟩

private lemma kt_modeVec (k : Fin 2) (γ : Fin 3) (t : Fin 3 → ℝ)
    (ht : ∀ α, (∑ j : Fin 4, ((exY k j - exC k).ofLp ⨯₃ fun β ↦ modeVec γ (j, β)) α) = t α) :
    (rigidBodyMatrix (exY k) (exC k))ᵀ *ᵥ modeVec γ = rigidPair 0 t := by
  ext (α | α)
  · rw [transpose_rigidBodyMatrix_mulVec_inl]
    fin_cases γ <;> fin_cases α <;> simp [modeVec, Fin.sum_univ_four]
  · rw [transpose_rigidBodyMatrix_mulVec_inr, ht]; rfl

private lemma ex_proj_modes :
    (1 - mobilityProj (exY 0) (exC 0)) *ᵥ modeZ = 0 ∧
      (1 - mobilityProj (exY 1) (exC 1)) *ᵥ modeZ = modeZ ∧
      (1 - mobilityProj (exY 0) (exC 0)) *ᵥ modeY = modeY ∧
      (1 - mobilityProj (exY 1) (exC 1)) *ᵥ modeY = 0 ∧
      mobilityRect (exX 0) (exY 0) (exC 0) *ᵥ modeZ = -modeY ∧
      mobilityRect (exX 1) (exY 1) (exC 1) *ᵥ modeY = modeY := by
  have hu0_r : rigidBodyMatrix (exY 0) (exC 0) *ᵥ rigidPair 0 ![2, 0, 0] = modeZ := by
    ext ⟨j, α⟩; rw [rigidBodyMatrix_mulVec_rigidPair]
    fin_cases j <;> fin_cases α <;> norm_num [exY, ringXY, exC, v3, modeVec, cross_apply]
  have hw_r : rigidBodyMatrix (exY 1) (exC 1) *ᵥ rigidPair 0 ![-2, 0, 0] = modeY := by
    ext ⟨j, α⟩; rw [rigidBodyMatrix_mulVec_rigidPair]
    fin_cases j <;> fin_cases α <;> norm_num [exY, ringXZ, exC, v3, modeVec, cross_apply]
  have hu0_k1 : (rigidBodyMatrix (exY 1) (exC 1))ᵀ *ᵥ modeZ = 0 :=
    rigidPair_zero_zero ▸ kt_modeVec 1 2 0 fun α ↦ by
      fin_cases α <;> simp [exY, ringXZ, exC, v3, modeVec, cross_apply, Fin.sum_univ_four]
  have hw_k0 : (rigidBodyMatrix (exY 0) (exC 0))ᵀ *ᵥ modeY = 0 :=
    rigidPair_zero_zero ▸ kt_modeVec 0 1 0 fun α ↦ by
      fin_cases α <;> simp [exY, ringXY, exC, v3, modeVec, cross_apply, Fin.sum_univ_four]
  have hu0_Kt0 : (rigidBodyMatrix (exY 0) (exC 0))ᵀ *ᵥ modeZ = rigidPair 0 ![1, 0, 0] :=
    kt_modeVec 0 2 _ fun α ↦ by
      fin_cases α <;> norm_num [exY, ringXY, exC, v3, modeVec, cross_apply, Fin.sum_univ_four]
  have hw_Kt1 : (rigidBodyMatrix (exY 1) (exC 1))ᵀ *ᵥ modeY = rigidPair 0 ![-1, 0, 0] :=
    kt_modeVec 1 1 _ fun α ↦ by
      fin_cases α <;> norm_num [exY, ringXZ, exC, v3, modeVec, cross_apply, Fin.sum_univ_four]
  refine ⟨?_, (one_sub_mobilityProj_mulVec_eq_self_iff (exY_nc 1) _ _).mpr hu0_k1,
    (one_sub_mobilityProj_mulVec_eq_self_iff (exY_nc 0) _ _).mpr hw_k0, ?_, ?_, ?_⟩
  · rw [← hu0_r, Matrix.mulVec_mulVec, one_sub_mobilityProj_mul_rigidBodyMatrix (exY_nc 0),
      Matrix.zero_mulVec]
  · rw [← hw_r, Matrix.mulVec_mulVec, one_sub_mobilityProj_mul_rigidBodyMatrix (exY_nc 1),
      Matrix.zero_mulVec]
  · rw [mobilityRect_mulVec, hu0_Kt0]; ext ⟨i, α⟩
    rw [Pi.neg_apply, rigidBodyMatrix_mulVec_rigidPair]
    fin_cases i <;> fin_cases α <;> simp [exX, ringXZ, exC, v3, modeVec, cross_apply]
  · rw [mobilityRect_mulVec, hw_Kt1]; ext ⟨i, α⟩; rw [rigidBodyMatrix_mulVec_rigidPair]
    fin_cases i <;> fin_cases α <;> simp [exX, ringXZ, exC, v3, modeVec, cross_apply]

private lemma stokes_modeVec_apply (X Y : Fin 4 → Vec3) (γ : Fin 3) (i : Fin 4) (α : Fin 3) :
    (stokesMfsBlock 1 X Y *ᵥ modeVec γ) (i, α) =
      stokesletMatrix 1 (X i) (Y 1) α γ - stokesletMatrix 1 (X i) (Y 3) α γ := by
  fin_cases γ <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four, modeVec,
      sub_eq_add_neg]
private lemma stokeslet_one_apply {x y : Vec3} (hxy : x ≠ y) (α γ : Fin 3) :
    stokesletMatrix 1 x y α γ = (8 * Real.pi *
      Real.sqrt (((x - y).ofLp 0) ^ 2 + ((x - y).ofLp 1) ^ 2 + ((x - y).ofLp 2) ^ 2))⁻¹ *
        ((if α = γ then 1 else 0) + (((x - y).ofLp 0) ^ 2 + ((x - y).ofLp 1) ^ 2 +
          ((x - y).ofLp 2) ^ 2)⁻¹ * ((x - y).ofLp α * (x - y).ofLp γ)) := by
  let s := ((x - y).ofLp 0) ^ 2 + ((x - y).ofLp 1) ^ 2 + ((x - y).ofLp 2) ^ 2
  have hn2 : ‖x - y‖ ^ 2 = s := by
    rw [EuclideanSpace.norm_sq_eq]; simp [s, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  rw [stokesletMatrix_of_ne 1 hxy, hn2, show ‖x - y‖ = Real.sqrt s by
    rw [← hn2, Real.sqrt_sq (norm_nonneg _)]]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, mul_one]; rfl

private lemma ex_stokes_modes :
    let S := fun k k' : Fin 2 ↦ stokesMfsBlock 1 (exX k) (exY k')
    ∃ σ11 σ01 σ10 : ℝ, S 1 1 *ᵥ modeY = σ11 • modeY ∧ S 0 1 *ᵥ modeY = σ01 • modeY ∧
      S 1 0 *ᵥ modeZ = σ10 • modeY ∧ 0 < σ01 ∧ 0 < 1 + σ01 * σ10 ∧ 0 < σ11 + σ01 * σ10 := by
  intro S
  have hne (k k' : Fin 2) (i j : Fin 4) : exX k i ≠ exY k' j := fun heq ↦ by
    have hmem := Metric.mem_ball.mp (exY_mem k' j); have hfr := exX_mem k i
    rw [sphereBodies_def, exR_eq, frontier_ball _ one_ne_zero, Metric.mem_sphere] at hfr
    rw [exR_eq] at hmem; rcases eq_or_ne k k' with rfl | hkk'
    · rw [← heq, hfr] at hmem; exact lt_irrefl _ hmem
    · have hsep : exR k + exR k' < dist (exC k) (exC k') := ex_sep hkk'
      have ht1 := dist_triangle (exC k) (exX k i) (exC k')
      rw [exR_eq, exR_eq] at hsep; rw [dist_comm (exC k) (exX k i), hfr, heq] at ht1; linarith
  let σ11 : ℝ := (6 * Real.pi)⁻¹
  let σ01 : ℝ := (8 * Real.pi)⁻¹ * (2 / Real.sqrt 65 - 2 / Real.sqrt 73)
  let σ10 : ℝ := -(Real.pi * (Real.sqrt 69) ^ 3)⁻¹
  have hrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h69_3 : Real.sqrt 69 ^ 3 = 69 * Real.sqrt 69 := by rw [pow_succ, Real.sq_sqrt (by norm_num)]
  have h69_ne : Real.sqrt 69 ≠ 0 := by positivity
  have hS11 : S 1 1 *ᵥ modeY = σ11 • modeY := by
    ext ⟨i, α⟩; rw [stokes_modeVec_apply, stokeslet_one_apply (hne 1 1 i 1),
      stokeslet_one_apply (hne 1 1 i 3), Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases α <;> norm_num [exX, exY, ringXZ, exC, v3, modeVec, σ11]
    all_goals field_simp [Real.pi_ne_zero]; rw [hrt4, hrt9]; ring
  have hS01 : S 0 1 *ᵥ modeY = σ01 • modeY := by
    ext ⟨i, α⟩; rw [stokes_modeVec_apply, stokeslet_one_apply (hne 0 1 i 1),
      stokeslet_one_apply (hne 0 1 i 3), Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases α <;> norm_num [exX, exY, ringXZ, exC, v3, modeVec, σ01]
    all_goals rw [hrt4]; ring
  have hS10 : S 1 0 *ᵥ modeZ = σ10 • modeY := by
    ext ⟨i, α⟩; rw [stokes_modeVec_apply, stokeslet_one_apply (hne 1 0 i 1),
      stokeslet_one_apply (hne 1 0 i 3), Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases α <;> norm_num [exX, exY, ringXY, ringXZ, exC, v3, modeVec, σ10]
    all_goals rw [hrt4, h69_3]; field_simp [Real.pi_ne_zero, h69_ne]; ring
  have h65 : (8 : ℝ) < Real.sqrt 65 := by
    rw [show (8 : ℝ) = Real.sqrt (8 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h69 : (8 : ℝ) < Real.sqrt 69 := lt_trans h65 (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have h01_pos : 0 < σ01 := mul_pos (by positivity) (sub_pos.mpr (div_lt_div_of_pos_left
    (by norm_num) (by positivity) (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))))
  have h01_lt : σ01 < σ11 := by
    have hsub : 2 / Real.sqrt 65 - 2 / Real.sqrt 73 < 4 / 3 := by
      linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) (by norm_num) h65,
        (by positivity : 0 < 2 / Real.sqrt 73)]
    calc σ01 < (8 * Real.pi)⁻¹ * (4 / 3) := mul_lt_mul_of_pos_left hsub (by positivity)
      _ = σ11 := by simp only [σ11]; field_simp [Real.pi_ne_zero]; ring
  have h11_lt : σ11 < 1 := by
    rw [← inv_one, inv_lt_inv₀ (by positivity) (by positivity)]; linarith [Real.two_le_pi]
  have h10_gt : -1 < σ10 := by
    change -(Real.pi * Real.sqrt 69 ^ 3)⁻¹ > -1
    rw [gt_iff_lt, neg_lt_neg_iff, ← inv_one, inv_lt_inv₀ (by positivity) (by positivity)]
    nlinarith [Real.two_le_pi,
      pow_lt_pow_left₀ h69 (by norm_num : (0 : ℝ) ≤ 8) (by norm_num : 3 ≠ 0)]
  have hprod : 0 < σ01 * (1 + σ10) := mul_pos h01_pos (by linarith)
  exact ⟨σ11, σ01, σ10, hS11, hS01, hS10, h01_pos, by linarith, by linarith⟩

private def exF : Fin 2 × (Fin 3 ⊕ Fin 3) → ℝ :=
  ofBlockSlices ![0, (rigidBodyMatrix (exY 1) (exC 1))ᵀ *ᵥ modeY]
private lemma exF_comp1 : mobilityCompletion0 (exY 1) (exC 1) (blockSlice exF 1) = modeY := by
  change mobilityCompletion0 (exY 1) (exC 1) ((rigidBodyMatrix (exY 1) (exC 1))ᵀ *ᵥ modeY) = modeY
  rw [← mobilityProj_mulVec_eq_mobilityCompletion0]
  simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using
    congrArg (fun v ↦ modeY - v) ex_proj_modes.2.2.2.1
private lemma ex_rhs_slice {σ11 σ01 : ℝ}
    (hS11 : stokesMfsBlock 1 (exX 1) (exY 1) *ᵥ modeY = σ11 • modeY)
    (hS01 : stokesMfsBlock 1 (exX 0) (exY 1) *ᵥ modeY = σ01 • modeY) (k : Fin 2) :
    blockSlice (mobilityRhs0 1 exX exY exC exF) k =
      if k = 0 then σ01 • modeY else σ11 • modeY := by
  have hF0 : blockSlice exF 0 = 0 := rfl
  rw [blockSlice_mobilityRhs0, Fin.sum_univ_two, hF0, exF_comp1, mobilityCompletion0_zero,
    Matrix.mulVec_zero, zero_add]
  rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;> simp [hS01, hS11]

/-- **Counterexample to the literal target-projected mobility system for differently oriented
particles.** On two disjoint unit spheres with `90°`-rotated discretizations, an exact solution of
`literalMobilitySystemMatrix` fails rigid-body collocation at `X 0 1`. -/
theorem not_literal_mobility_formulation :
    ∃ (c : Fin 2 → Vec3) (R : Fin 2 → ℝ) (X Y : Fin 2 → Fin 4 → Vec3)
      (F : Fin 2 × (Fin 3 ⊕ Fin 3) → ℝ) (lam : Fin 2 × Fin 4 × Fin 3 → ℝ),
      IsDisjointBoundedBodies (sphereBodies c R) ∧
      (∀ k, 0 < R k) ∧ (∀ k, AreNonCollinear (Y k)) ∧ (∀ k, AreNonCollinear (X k)) ∧
      (∀ k j, Y k j ∈ sphereBodies c R k) ∧ (∀ k i, X k i ∈ frontier (sphereBodies c R k)) ∧
      literalMobilitySystemMatrix 1 X Y c *ᵥ lam = -mobilityRhs0 1 X Y c F ∧
      recompletedMobilityVel 1 Y c F lam (X 0 1) ≠
        rigidBodyVelField (c 0) (blockSlice (mobilityExtractTwist Y c lam) 0) (X 0 1) := by
  obtain ⟨hL0_z, hL1_z, hL0_y, hL1_y, hLr0, hLr1⟩ := ex_proj_modes
  obtain ⟨σ11, σ01, σ10, hS11, hS01, hS10, h01_pos, hden_pos, hnum_pos⟩ := ex_stokes_modes
  let τ := -(σ11 + σ01 * σ10) / (1 + σ01 * σ10); let γ := (τ + 1) * σ01
  let lam : Fin 2 × Fin 4 × Fin 3 → ℝ := ofBlockSlices ![γ • modeZ, τ • modeY]
  have hlam0 : blockSlice lam 0 = γ • modeZ := rfl; have hlam1 : blockSlice lam 1 = τ • modeY := rfl
  refine ⟨exC, exR, exX, exY, exF, lam, isDisjointBoundedBodies_sphereBodies exR_pos ex_sep,
    exR_pos, exY_nc, exX_nc, exY_mem, exX_mem, blockVec_ext fun k ↦ ?_, ?_⟩
  · rw [literalMobilitySystemMatrix_def, blockSlice_fromBlockMatrix_mulVec, blockSlice_neg,
      ex_rhs_slice hS11 hS01 k, Fin.sum_univ_two]
    rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
    · simp only [↓reduceIte, show ¬((0 : Fin 2) = 1) by decide, oneBodyMobilityBlock_eq, hlam0,
        hlam1, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, hL0_z, hL0_y, hLr0,
        hS01, Matrix.mulVec_zero, zero_add, smul_neg, smul_smul]
      ext idx; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, γ]; ring
    · simp only [↓reduceIte, show ¬((1 : Fin 2) = 0) by decide, oneBodyMobilityBlock_eq, hlam0,
        hlam1, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, hL1_z, hL1_y, hLr1,
        hS10, Matrix.mulVec_zero, smul_smul]
      ext idx; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        γ, τ]
      field_simp [hden_pos.ne']; ring
  · intro heq; have hcoord := congrArg (fun v : Vec3 ↦ v.ofLp 1) heq
    have hstr : recompletedMobilityStrength exY exC exF lam = ![0, modeY] := by
      ext k idx; rw [recompletedMobilityStrength_def]
      rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
      · have hF0 : blockSlice exF 0 = 0 := rfl
        rw [hlam0, hF0, Matrix.mulVec_smul, hL0_z, mobilityCompletion0_zero, smul_zero, add_zero]
        rfl
      · rw [hlam1, exF_comp1, Matrix.mulVec_smul, hL1_y, smul_zero, zero_add]; rfl
    have hlhs : (recompletedMobilityVel 1 exY exC exF lam (exX 0 1)).ofLp 1 = σ01 := by
      rw [recompletedMobilityVel_apply, hstr, stokesMfsVel_def, Fin.sum_univ_two, WithLp.ofLp_add]
      simp only [Pi.add_apply, stokesBodyVel_collocation, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.mulVec_zero, hS01]; simp [modeVec]
    have hrhs : (rigidBodyVelField (exC 0) (blockSlice (mobilityExtractTwist exY exC lam) 0)
        (exX 0 1)).ofLp 1 = γ := by
      rw [rigidBodyVelField_collocation, blockSlice_mobilityExtractTwist, Matrix.mulVec_neg,
        ← mobilityRect_mulVec, hlam0, Matrix.mulVec_smul, hLr0, smul_neg, neg_neg]; simp [modeVec]
    rw [hlhs, hrhs] at hcoord
    exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hnum_pos.ne') hden_pos.ne') h01_pos.ne'
      (by linear_combination -hcoord)

/-- **Multi-orientation two-sphere repaired mobility witness.** On the same two disjoint unit
spheres with nonzero force-torque data `F`, `mobilitySystemMatrix` admits an explicit exact
solution satisfying all PDE, collocation, and spherical traction conclusions. -/
theorem mobility_twoSphere_repaired_witness :
    ∃ (c : Fin 2 → Vec3) (R : Fin 2 → ℝ) (X Y : Fin 2 → Fin 4 → Vec3)
      (F : Fin 2 × (Fin 3 ⊕ Fin 3) → ℝ) (lam : Fin 2 × Fin 4 × Fin 3 → ℝ),
      IsDisjointBoundedBodies (sphereBodies c R) ∧ (∀ k, 0 < R k) ∧ F ≠ 0 ∧
      mobilityProj (Y 0) (c 0) ≠ mobilityProj (Y 1) (c 1) ∧
      mobilitySystemMatrix 1 X Y c *ᵥ lam = -mobilityRhs0 1 X Y c F ∧
      TauCeti.PDE.IsHomogeneousStokesOn (multiBodyExt (sphereBodies c R)) 1
        (recompletedMobilityVel 1 Y c F lam) (recompletedMobilityPress Y c F lam) ∧
      (∀ k i, recompletedMobilityVel 1 Y c F lam (X k i) =
        rigidBodyVelField (c k) (blockSlice (mobilityExtractTwist Y c lam) k) (X k i)) ∧
      (∀ k, rigidPair (sphereFluidForce (c k) (R k) 1
          (recompletedMobilityVel 1 Y c F lam) (recompletedMobilityPress Y c F lam)).ofLp
        (sphereFluidTorque (c k) (R k) 1
          (recompletedMobilityVel 1 Y c F lam) (recompletedMobilityPress Y c F lam)).ofLp =
        blockSlice F k) := by
  obtain ⟨hL0_z, _, hL0_y, hL1_y, hLr0, hLr1⟩ := ex_proj_modes
  obtain ⟨σ11, σ01, _, hS11, hS01, _, _, _, _⟩ := ex_stokes_modes
  have hcomp1 := exF_comp1
  have hF_ne : exF ≠ 0 := fun h0 ↦ by
    have h1 : blockSlice exF 1 = 0 := by simpa using congrArg (fun v ↦ blockSlice v 1) h0
    rw [h1, mobilityCompletion0_zero] at hcomp1
    have := congrFun hcomp1 (1, 1); simp [modeVec] at this
  have hproj_ne : mobilityProj (exY 0) (exC 0) ≠ mobilityProj (exY 1) (exC 1) := fun heq ↦ by
    have hsub : (1 - mobilityProj (exY 0) (exC 0)) *ᵥ modeY =
      (1 - mobilityProj (exY 1) (exC 1)) *ᵥ modeY := by rw [heq]
    rw [hL0_y, hL1_y] at hsub; have := congrFun hsub (1, 1); simp [modeVec] at this
  let lam : Fin 2 × Fin 4 × Fin 3 → ℝ := ofBlockSlices ![σ01 • modeZ, -(σ11 • modeY)]
  have hlam0 : blockSlice lam 0 = σ01 • modeZ := rfl
  have hlam1 : blockSlice lam 1 = -(σ11 • modeY) := rfl
  have hsol : mobilitySystemMatrix 1 exX exY exC *ᵥ lam = -mobilityRhs0 1 exX exY exC exF := by
    refine blockVec_ext fun k ↦ ?_
    rw [mobilitySystemMatrix_def, blockSlice_fromBlockMatrix_mulVec, blockSlice_neg,
      ex_rhs_slice hS11 hS01 k, Fin.sum_univ_two]
    rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
    · simp only [↓reduceIte, show ¬((0 : Fin 2) = 1) by decide, oneBodyMobilityBlock_eq, hlam0,
        hlam1, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_neg, Matrix.mulVec_smul,
        hL0_z, hL1_y, hLr0, Matrix.mulVec_zero, smul_zero, neg_zero, zero_add, smul_neg, add_zero]
    · simp only [↓reduceIte, show ¬((1 : Fin 2) = 0) by decide, oneBodyMobilityBlock_eq, hlam0,
        hlam1, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_neg, Matrix.mulVec_smul,
        hL0_z, hL1_y, hLr1, Matrix.mulVec_zero, smul_zero, zero_add]
  obtain ⟨hpde, _, hcol, _⟩ := mobility_formulation zero_lt_one exY_nc exY_mem hsol
  exact ⟨exC, exR, exX, exY, exF, lam, isDisjointBoundedBodies_sphereBodies exR_pos ex_sep,
    exR_pos, hF_ne, hproj_ne, hsol, hpde, hcol,
    mobility_formulation_sphereTraction exR_pos zero_lt_one ex_sep exY_nc exY_mem exF lam⟩

end Papers.arxiv_2409_04215
