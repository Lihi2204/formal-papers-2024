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
# Three-Dimensional MFS Capacitance and Recompleted Elastance Formulations

This module formalizes, under standard Lean axioms, the three-dimensional Laplace Method of
Fundamental Solutions (MFS) capacitance discretization, congruent and rescaled one-body block
symmetries, the recompleted constraint-free MFS elastance formulation, one-body right
preconditioning specializations, and an explicit multi-sphere non-vacuity witness for Broms,
Barnett, and Tornberg (`arXiv:2409.04215`).

## Main declarations

* `laplaceMfsBlock`, `laplaceMfsMatrix`, `laplaceMfsBlock_translate`, `laplaceMfsBlock_orth`,
  `laplaceMfsBlock_smul_pos`, `relTruncSvdPinv_laplaceMfsBlock_smul_pos`: Laplace MFS blocks,
  global collocation matrix, potential bridges, and geometric symmetry laws.
* `capacitanceRhs`, `laplaceExtractCharge`, `sphereNetCharge_eq_laplaceExtractCharge`,
  `mfsCapacitanceMatrix`, `inv_mfsCapacitanceMatrix_mulVec`: capacitance collocation data,
  net-charge extraction, and discrete capacitance/elastance matrices.
* `multiElastanceProj`, `multiElastanceRect`, `multiElastanceCompletion0`,
  `recompletedElastanceStrength`, `recompletedElastancePotential`, `elastanceExtractVoltage`,
  `elastanceRhs0`, `elastanceSystemMatrix`: multi-body elastance projectors, completions,
  recompleted potential, and collocation system.
* `elastance_formulation`, `elastance_formulation_sphereNetCharge`,
  `capacitance_sol_of_elastance_sol`, `elastance_sol_of_capacitance_sol`,
  `mulVec_oneBodyElastanceBlock_injective_iff`: harmonicity, decay, constant voltages, discrete
  and spherical net-charge laws, capacitance–elastance equivalence, and nullspace removal.
* `elastancePrecondMatrix`, `elastancePrecondMatvec_eq_mulVec`, `elastancePrecond_sol_iff`,
  `elastance_twoSphere_witness`: right-preconditioned square elastance system, four-stage
  `matvec`, solution correspondence, and an explicit $P = 2$ disjoint unit-sphere witness.

## Source correspondence

* Section 1.1, eq. (5) (`\label{qCv}`, `mfs_mobility.tex`, lines 348–368):
  `mfsCapacitanceMatrix`, `mfsCapacitanceMatrix_mulVec_apply`, `inv_mfsCapacitanceMatrix_mulVec`.
* Section 2.1, eqs. (12)–(17) and Section 2.3, Remark 4 (`\label{Skk}`–`\label{qkgauss}`,
  `mfs_mobility.tex`, lines 468–523, 797–800): `laplaceMfsBlock`,
  `laplaceMfsMatrix`, `capacitanceRhs`, `laplaceExtractCharge`,
  `sphereNetCharge_eq_laplaceExtractCharge`, `laplaceMfsBlock_translate`, `laplaceMfsBlock_orth`,
  `laplaceMfsBlock_smul_pos`, `relTruncSvdPinv_laplaceMfsBlock_smul_pos`.
* Section 3.1, eqs. (34)–(41) and Proposition 1 (`\label{erep1}`–`\label{vkal}`,
  `mfs_mobility.tex`, lines 822–938): `multiElastanceProj`, `multiElastanceRect`,
  `multiElastanceCompletion0`, `recompletedElastanceStrength`, `oneBodyElastancePotential`,
  `recompletedElastancePotential`, `elastanceExtractVoltage`, `elastanceRhs0`,
  `elastanceSystemBlocks`, `elastanceSystemMatrix`, `elastance_formulation`,
  `elastance_formulation_sphereNetCharge`, `capacitance_sol_of_elastance_sol`,
  `elastance_sol_of_capacitance_sol`, `mulVec_oneBodyElastanceBlock_injective_iff`.
* Section 3.3, eqs. (54)–(55) (`\label{2esysprec}`, `mfs_mobility.tex`, lines 1118–1160):
  `elastanceSystemBlocks_self_orth`, `elastancePrecondMatrix`, `elastancePrecondMatvec`,
  `elastancePrecondMatvec_eq_mulVec`, `elastancePrecond_sol_forward`, `elastancePrecond_sol_iff`,
  `elastance_twoSphere_witness`.
-/

public section
noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2409_04215

/-! ### Laplace MFS blocks, global collocation matrix, and geometric symmetries -/

/-- Target-from-source Laplace MFS block matrix $S_{ij} = G(X_i, Y_j)$. -/
def laplaceMfsBlock {M N : ℕ} (X : Fin M → Vec3) (Y : Fin N → Vec3) : Matrix (Fin M) (Fin N) ℝ :=
  Matrix.of fun i j ↦ laplaceKernel3D (X i) (Y j)
/-- Unfolding formula for `laplaceMfsBlock`. -/
theorem laplaceMfsBlock_def {M N : ℕ} (X : Fin M → Vec3) (Y : Fin N → Vec3) :
    laplaceMfsBlock X Y = Matrix.of fun i j ↦ laplaceKernel3D (X i) (Y j) := by rfl
/-- Entry of `laplaceMfsBlock X Y` at target index `i` and source index `j`. -/
@[simp, grind =] theorem laplaceMfsBlock_apply {M N : ℕ} (X : Fin M → Vec3) (Y : Fin N → Vec3)
    (i : Fin M) (j : Fin N) : laplaceMfsBlock X Y i j = laplaceKernel3D (X i) (Y j) := by rfl
/-- Evaluating `laplaceMfsBlock X Y *ᵥ α` at `i` gives `laplaceBodyPotential Y α (X i)`. -/
theorem laplaceMfsBlock_mulVec_apply {M N : ℕ} (X : Fin M → Vec3) (Y : Fin N → Vec3)
    (α : Fin N → ℝ) (i : Fin M) :
    (laplaceMfsBlock X Y *ᵥ α) i = laplaceBodyPotential Y α (X i) := by
  rw [laplaceBodyPotential_def]; simp only [Matrix.mulVec, dotProduct, laplaceMfsBlock_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Global $PM \times PN$ multi-body Laplace MFS collocation matrix. -/
def laplaceMfsMatrix {P M N : ℕ} (X : Fin P → Fin M → Vec3) (Y : Fin P → Fin N → Vec3) :
    Matrix (Fin P × Fin M) (Fin P × Fin N) ℝ :=
  fromBlockMatrix fun k k' ↦ laplaceMfsBlock (X k) (Y k')
/-- Unfolding formula for `laplaceMfsMatrix`. -/
theorem laplaceMfsMatrix_def {P M N : ℕ} (X : Fin P → Fin M → Vec3) (Y : Fin P → Fin N → Vec3) :
    laplaceMfsMatrix X Y = fromBlockMatrix fun k k' ↦ laplaceMfsBlock (X k) (Y k') := by rfl
/-- Entry of `laplaceMfsMatrix X Y` at target `(k, i)` and source `(k', j)`. -/
@[simp, grind =] theorem laplaceMfsMatrix_apply {P M N : ℕ} (X : Fin P → Fin M → Vec3)
    (Y : Fin P → Fin N → Vec3) (k k' : Fin P) (i : Fin M) (j : Fin N) :
    laplaceMfsMatrix X Y (k, i) (k', j) = laplaceKernel3D (X k i) (Y k' j) := by rfl
/-- Evaluates the `k`-th target body slice of `laplaceMfsMatrix X Y *ᵥ α`. -/
theorem blockSlice_laplaceMfsMatrix_mulVec {P M N : ℕ} (X : Fin P → Fin M → Vec3)
    (Y : Fin P → Fin N → Vec3) (α : Fin P × Fin N → ℝ) (k : Fin P) :
    blockSlice (laplaceMfsMatrix X Y *ᵥ α) k =
      ∑ k' : Fin P, laplaceMfsBlock (X k) (Y k') *ᵥ blockSlice α k' := by
  rw [laplaceMfsMatrix_def, blockSlice_fromBlockMatrix_mulVec]
/-- Evaluating `laplaceMfsMatrix X Y *ᵥ α` at `(k, i)` gives `laplaceMfsPotential` at `X k i`. -/
theorem laplaceMfsMatrix_mulVec_apply {P M N : ℕ} (X : Fin P → Fin M → Vec3)
    (Y : Fin P → Fin N → Vec3) (α : Fin P × Fin N → ℝ) (k : Fin P) (i : Fin M) :
    (laplaceMfsMatrix X Y *ᵥ α) (k, i) = laplaceMfsPotential Y (blockSlice α) (X k i) := by
  rw [← blockSlice_apply (laplaceMfsMatrix X Y *ᵥ α) k i, blockSlice_laplaceMfsMatrix_mulVec,
    Finset.sum_apply, laplaceMfsPotential_def]
  exact Finset.sum_congr rfl fun k' _ ↦
    laplaceMfsBlock_mulVec_apply (X k) (Y k') (blockSlice α k') i

/-- Simultaneous translation of `X` and `Y` by `t : Vec3` leaves `laplaceMfsBlock` invariant. -/
theorem laplaceMfsBlock_translate {M N : ℕ} (X : Fin M → Vec3) (Y : Fin N → Vec3) (t : Vec3) :
    laplaceMfsBlock (fun i ↦ t + X i) (fun j ↦ t + Y j) = laplaceMfsBlock X Y := by
  ext i j; simp only [laplaceMfsBlock_apply, laplaceKernel3D_def, add_sub_add_left_eq_sub]

private lemma norm_toLp_orth_mulVec {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    ‖(WithLp.toLp 2 (R *ᵥ v) : Vec3)‖ = ‖(WithLp.toLp 2 v : Vec3)‖ := by
  have hRtR : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hR
  have hsq : ‖(WithLp.toLp 2 (R *ᵥ v) : Vec3)‖ ^ 2 = ‖(WithLp.toLp 2 v : Vec3)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
      Matrix.vecMul_vecMul, hRtR, Matrix.vecMul_one]
  nlinarith [norm_nonneg (WithLp.toLp 2 (R *ᵥ v) : Vec3), norm_nonneg (WithLp.toLp 2 v : Vec3)]

/-- Simultaneous `O(3)` rotation and shift around `c` leaves `laplaceMfsBlock` invariant. -/
theorem laplaceMfsBlock_orth {M N : ℕ} {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (X0 X : Fin M → Vec3) (Y0 Y : Fin N → Vec3)
    (c : Vec3) (hX : ∀ i, X i = c + WithLp.toLp 2 (R *ᵥ (X0 i).ofLp))
    (hY : ∀ j, Y j = c + WithLp.toLp 2 (R *ᵥ (Y0 j).ofLp)) :
    laplaceMfsBlock X Y = laplaceMfsBlock X0 Y0 := by
  ext i j; have hsub : X i - Y j = WithLp.toLp 2 (R *ᵥ (X0 i - Y0 j).ofLp) := by
    rw [hX i, hY j]; ext α; simp [Matrix.mulVec_sub]
  rw [laplaceMfsBlock_apply, laplaceMfsBlock_apply, laplaceKernel3D_def, laplaceKernel3D_def,
    TauCeti.newtonianKernel_three, TauCeti.newtonianKernel_three, hsub, norm_toLp_orth_mulVec hR]

/-- Positive spatial rescaling by `κ > 0` about `c : Vec3` scales `laplaceMfsBlock` by `κ⁻¹`. -/
theorem laplaceMfsBlock_smul_pos {M N : ℕ} {κ : ℝ} (hκ : 0 < κ) (X0 X : Fin M → Vec3)
    (Y0 Y : Fin N → Vec3) (c : Vec3) (hX : ∀ i, X i = c + κ • X0 i)
    (hY : ∀ j, Y j = c + κ • Y0 j) : laplaceMfsBlock X Y = κ⁻¹ • laplaceMfsBlock X0 Y0 := by
  ext i j; rw [laplaceMfsBlock_apply, Matrix.smul_apply, laplaceMfsBlock_apply, hX i, hY j,
    smul_eq_mul, show laplaceKernel3D (c + κ • X0 i) (c + κ • Y0 j) =
      laplaceKernel3D (κ • X0 i) (κ • Y0 j) by simp [laplaceKernel3D_def],
    laplaceKernel3D_smul_pos hκ]
/-- Positive spatial rescaling by `κ > 0` scales `relTruncSvdPinv (laplaceMfsBlock X Y) ε`
by `κ`. -/
theorem relTruncSvdPinv_laplaceMfsBlock_smul_pos {M N : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (X0 X : Fin M → Vec3) (Y0 Y : Fin N → Vec3) (c : Vec3)
    (hX : ∀ i, X i = c + κ • X0 i) (hY : ∀ j, Y j = c + κ • Y0 j) (ε : ℝ) :
    relTruncSvdPinv (laplaceMfsBlock X Y) ε = κ • relTruncSvdPinv (laplaceMfsBlock X0 Y0) ε := by
  rw [laplaceMfsBlock_smul_pos hκ X0 X Y0 Y c hX hY, relTruncSvdPinv_inv_smul_eq hκ]

/-! ### Capacitance collocation data, net-charge extraction, and discrete capacitance matrix -/

/-- Stacked constant-voltage right-hand side `η^(k) = φ^(k) 1_M` for MFS capacitance. -/
def capacitanceRhs {P : ℕ} (M : ℕ) (φ : Fin P → ℝ) : Fin P × Fin M → ℝ :=
  ofBlockSlices fun k ↦ φ k • onesVec M
/-- Unfolding formula for `capacitanceRhs`. -/
theorem capacitanceRhs_def {P : ℕ} (M : ℕ) (φ : Fin P → ℝ) :
    capacitanceRhs M φ = ofBlockSlices fun k ↦ φ k • onesVec M := by rfl
/-- Evaluates `capacitanceRhs M φ` at collocation index `(k, i)`. -/
@[simp, grind =] theorem capacitanceRhs_apply {P : ℕ} (M : ℕ) (φ : Fin P → ℝ) (k : Fin P)
    (i : Fin M) : capacitanceRhs M φ (k, i) = φ k := by simp [capacitanceRhs_def]

/-- Discrete MFS net-charge extraction summing the proxy strengths on body `k`. -/
def laplaceExtractCharge {P N : ℕ} (α : Fin P × Fin N → ℝ) (k : Fin P) : ℝ :=
  ∑ j : Fin N, blockSlice α k j
/-- Unfolding formula for `laplaceExtractCharge`. -/
theorem laplaceExtractCharge_def {P N : ℕ} (α : Fin P × Fin N → ℝ) (k : Fin P) :
    laplaceExtractCharge α k = ∑ j : Fin N, blockSlice α k j := by rfl
/-- On well-separated spheres with interior proxy points, `sphereNetCharge` equals
`laplaceExtractCharge α k`. -/
theorem sphereNetCharge_eq_laplaceExtractCharge {P N : ℕ} {c : Fin P → Vec3} {R : Fin P → ℝ}
    (hR : ∀ k, 0 < R k) (hsep : Pairwise fun k₁ k₂ ↦ R k₁ + R k₂ < dist (c k₁) (c k₂))
    {Y : Fin P → Fin N → Vec3} (hY : ∀ k j, Y k j ∈ Metric.ball (c k) (R k))
    (α : Fin P × Fin N → ℝ) (k : Fin P) :
    sphereNetCharge (c k) (R k) (laplaceMfsPotential Y (blockSlice α)) =
      laplaceExtractCharge α k := by
  rw [sphereNetCharge_laplaceMfsPotential hR hsep hY (blockSlice α) k, laplaceExtractCharge_def]

/-- Discrete $P \times P$ MFS capacitance matrix induced by a linear solver `S_pinv`. -/
def mfsCapacitanceMatrix {P M N : ℕ} (S_pinv : Matrix (Fin P × Fin N) (Fin P × Fin M) ℝ) :
    Matrix (Fin P) (Fin P) ℝ :=
  Matrix.of fun k k' ↦ ∑ j : Fin N, ∑ i : Fin M, S_pinv (k, j) (k', i)
/-- Unfolding formula for `mfsCapacitanceMatrix`. -/
theorem mfsCapacitanceMatrix_def {P M N : ℕ} (S_pinv : Matrix (Fin P × Fin N) (Fin P × Fin M) ℝ) :
    mfsCapacitanceMatrix S_pinv =
      Matrix.of fun k k' ↦ ∑ j : Fin N, ∑ i : Fin M, S_pinv (k, j) (k', i) := by rfl
/-- Entry `(k, k')` of `mfsCapacitanceMatrix S_pinv`. -/
@[simp, grind =] theorem mfsCapacitanceMatrix_apply {P M N : ℕ}
    (S_pinv : Matrix (Fin P × Fin N) (Fin P × Fin M) ℝ) (k k' : Fin P) :
    mfsCapacitanceMatrix S_pinv k k' = ∑ j : Fin N, ∑ i : Fin M, S_pinv (k, j) (k', i) := by rfl
/-- Action `(mfsCapacitanceMatrix S_pinv *ᵥ φ) k` equals the extracted charge on body `k`. -/
theorem mfsCapacitanceMatrix_mulVec_apply {P M N : ℕ}
    (S_pinv : Matrix (Fin P × Fin N) (Fin P × Fin M) ℝ) (φ : Fin P → ℝ) (k : Fin P) :
    (mfsCapacitanceMatrix S_pinv *ᵥ φ) k =
      laplaceExtractCharge (S_pinv *ᵥ capacitanceRhs M φ) k := by
  rw [laplaceExtractCharge_def]
  simp only [Matrix.mulVec, dotProduct, mfsCapacitanceMatrix_apply, blockSlice_apply,
    Fintype.sum_prod_type, capacitanceRhs_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k' _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_mul Finset.univ _ (φ k')
/-- Elastance matrix inversion `(mfsCapacitanceMatrix S_pinv)⁻¹ *ᵥ q = φ` when `IsUnit`. -/
theorem inv_mfsCapacitanceMatrix_mulVec {P M N : ℕ}
    {S_pinv : Matrix (Fin P × Fin N) (Fin P × Fin M) ℝ}
    (hC : IsUnit (mfsCapacitanceMatrix S_pinv)) (φ q : Fin P → ℝ) :
    ((mfsCapacitanceMatrix S_pinv)⁻¹ *ᵥ q = φ ↔
      (fun k ↦ laplaceExtractCharge (S_pinv *ᵥ capacitanceRhs M φ) k) = q) := by
  have hdet : IsUnit (mfsCapacitanceMatrix S_pinv).det := (Matrix.isUnit_iff_isUnit_det _).mp hC
  rw [show (fun k ↦ laplaceExtractCharge (S_pinv *ᵥ capacitanceRhs M φ) k) =
      mfsCapacitanceMatrix S_pinv *ᵥ φ from
      funext fun k ↦ (mfsCapacitanceMatrix_mulVec_apply _ φ k).symm]
  refine ⟨?_, ?_⟩
  · rintro rfl; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · rintro rfl; rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-! ### Multi-body elastance projectors, completions, and recompleted potential -/

/-- Block-diagonal $PN \times PN$ multi-body elastance projector. -/
def multiElastanceProj (P N : ℕ) : Matrix (Fin P × Fin N) (Fin P × Fin N) ℝ :=
  blockDiagMatrix fun _ ↦ elastanceProj N
/-- Unfolding formula for `multiElastanceProj`. -/
theorem multiElastanceProj_def (P N : ℕ) :
    multiElastanceProj P N = blockDiagMatrix fun _ ↦ elastanceProj N := by rfl
/-- Entrywise characterization of `multiElastanceProj P N`. -/
@[simp, grind =] theorem multiElastanceProj_apply (P N : ℕ) (k k' : Fin P) (i j : Fin N) :
    multiElastanceProj P N (k, i) (k', j) = if k = k' then (N : ℝ)⁻¹ else 0 := by rfl
private lemma one_sub_multiElastanceProj_eq (P N : ℕ) :
    1 - multiElastanceProj P N = blockDiagMatrix fun _ ↦ 1 - elastanceProj N := by
  rw [multiElastanceProj_def, blockDiagMatrix_sub, blockDiagMatrix_one]
/-- Block-diagonal $PM \times PN$ rectangular elastance coupling matrix. -/
def multiElastanceRect (P M N : ℕ) : Matrix (Fin P × Fin M) (Fin P × Fin N) ℝ :=
  blockDiagMatrix fun _ ↦ elastanceRect M N
/-- Unfolding formula for `multiElastanceRect`. -/
theorem multiElastanceRect_def (P M N : ℕ) :
    multiElastanceRect P M N = blockDiagMatrix fun _ ↦ elastanceRect M N := by rfl
/-- Entrywise characterization of `multiElastanceRect P M N`. -/
@[simp, grind =] theorem multiElastanceRect_apply (P M N : ℕ) (k k' : Fin P) (i : Fin M)
    (j : Fin N) :
    multiElastanceRect P M N (k, i) (k', j) = if k = k' then (N : ℝ)⁻¹ else 0 := by rfl
/-- Stacked multi-body constant completion source vector with block entries `(q k / N) 1_N`. -/
def multiElastanceCompletion0 {P : ℕ} (N : ℕ) (q : Fin P → ℝ) : Fin P × Fin N → ℝ :=
  ofBlockSlices fun k ↦ elastanceCompletion0 N (q k)
/-- Unfolding formula for `multiElastanceCompletion0`. -/
theorem multiElastanceCompletion0_def {P : ℕ} (N : ℕ) (q : Fin P → ℝ) :
    multiElastanceCompletion0 N q = ofBlockSlices fun k ↦ elastanceCompletion0 N (q k) := by rfl
/-- Entry `(k, j)` of `multiElastanceCompletion0 N q` equals `q k / (N : ℝ)`. -/
@[simp, grind =] theorem multiElastanceCompletion0_apply {P : ℕ} (N : ℕ) (q : Fin P → ℝ)
    (k : Fin P) (j : Fin N) : multiElastanceCompletion0 N q (k, j) = q k / (N : ℝ) := by rfl

/-- Recompleted per-body elastance proxy strength vector `(I - L) α^(k) + α_0^(k)`. -/
def recompletedElastanceStrength {P N : ℕ} (q : Fin P → ℝ) (α : Fin P × Fin N → ℝ)
    (k : Fin P) : Fin N → ℝ :=
  (1 - elastanceProj N) *ᵥ blockSlice α k + elastanceCompletion0 N (q k)
/-- Unfolding formula for `recompletedElastanceStrength`. -/
theorem recompletedElastanceStrength_def {P N : ℕ} (q : Fin P → ℝ) (α : Fin P × Fin N → ℝ)
    (k : Fin P) : recompletedElastanceStrength q α k =
      (1 - elastanceProj N) *ᵥ blockSlice α k + elastanceCompletion0 N (q k) := by rfl
/-- Entrywise evaluation of `recompletedElastanceStrength q α k j`. -/
@[simp, grind =] theorem recompletedElastanceStrength_apply {P N : ℕ} (q : Fin P → ℝ)
    (α : Fin P × Fin N → ℝ) (k : Fin P) (j : Fin N) : recompletedElastanceStrength q α k j =
      α (k, j) - (∑ l : Fin N, α (k, l)) / (N : ℝ) + q k / (N : ℝ) := by
  simp [recompletedElastanceStrength_def, Matrix.sub_mulVec]
private lemma ofBlockSlices_recompletedElastanceStrength {P N : ℕ} (q : Fin P → ℝ)
    (α : Fin P × Fin N → ℝ) : ofBlockSlices (recompletedElastanceStrength q α) =
      (1 - multiElastanceProj P N) *ᵥ α + multiElastanceCompletion0 N q :=
  blockVec_ext fun k ↦ by
    rw [blockSlice_ofBlockSlices, blockSlice_add, one_sub_multiElastanceProj_eq,
      blockSlice_blockDiagMatrix_mulVec, multiElastanceCompletion0_def, blockSlice_ofBlockSlices,
      recompletedElastanceStrength_def]
/-- For `0 < N`, the entries of `recompletedElastanceStrength q α k` sum to `q k`. -/
theorem sum_recompletedElastanceStrength {P N : ℕ} (hN : 0 < N) (q : Fin P → ℝ)
    (α : Fin P × Fin N → ℝ) (k : Fin P) :
    ∑ j : Fin N, recompletedElastanceStrength q α k j = q k := by
  rw [recompletedElastanceStrength_def]
  exact sum_one_sub_elastanceProj_add_completion0 hN (blockSlice α k) (q k)

/-- Single-body ($P = 1$) recompleted elastance potential. -/
def oneBodyElastancePotential {N : ℕ} (Y : Fin N → Vec3) (q : ℝ) (α : Fin N → ℝ) (x : Vec3) : ℝ :=
  laplaceBodyPotential Y ((1 - elastanceProj N) *ᵥ α) x +
    laplaceBodyPotential Y (elastanceCompletion0 N q) x
/-- Unfolding formula for `oneBodyElastancePotential`. -/
theorem oneBodyElastancePotential_def {N : ℕ} (Y : Fin N → Vec3) (q : ℝ) (α : Fin N → ℝ)
    (x : Vec3) : oneBodyElastancePotential Y q α x =
      laplaceBodyPotential Y ((1 - elastanceProj N) *ᵥ α) x +
        laplaceBodyPotential Y (elastanceCompletion0 N q) x := by rfl
/-- Multi-body recompleted MFS elastance potential. -/
def recompletedElastancePotential {P N : ℕ} (Y : Fin P → Fin N → Vec3) (q : Fin P → ℝ)
    (α : Fin P × Fin N → ℝ) (x : Vec3) : ℝ :=
  laplaceMfsPotential Y (recompletedElastanceStrength q α) x
/-- Function-level unfolding formula for `recompletedElastancePotential`. -/
theorem recompletedElastancePotential_def {P N : ℕ} (Y : Fin P → Fin N → Vec3) (q : Fin P → ℝ)
    (α : Fin P × Fin N → ℝ) : recompletedElastancePotential Y q α =
      laplaceMfsPotential Y (recompletedElastanceStrength q α) := by rfl
/-- Pointwise evaluation of `recompletedElastancePotential`. -/
@[simp, grind =] theorem recompletedElastancePotential_apply {P N : ℕ} (Y : Fin P → Fin N → Vec3)
    (q : Fin P → ℝ) (α : Fin P × Fin N → ℝ) (x : Vec3) :
    recompletedElastancePotential Y q α x =
      laplaceMfsPotential Y (recompletedElastanceStrength q α) x := by rfl
/-- When $P = 1$, `recompletedElastancePotential` reduces to `oneBodyElastancePotential`. -/
theorem recompletedElastancePotential_fin_one {N : ℕ} (Y : Fin 1 → Fin N → Vec3) (q : Fin 1 → ℝ)
    (α : Fin 1 × Fin N → ℝ) (x : Vec3) :
    recompletedElastancePotential Y q α x =
      oneBodyElastancePotential (Y 0) (q 0) (blockSlice α 0) x := by
  rw [recompletedElastancePotential_apply, laplaceMfsPotential_def, Fin.sum_univ_one,
    recompletedElastanceStrength_def, oneBodyElastancePotential_def]
  simp only [laplaceBodyPotential_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]
/-- Extracted surface voltage $\phi^{(k)} = -\frac{1}{N} \sum_{j=1}^N \alpha_j^{(k)}$ on `k`. -/
def elastanceExtractVoltage {P N : ℕ} (α : Fin P × Fin N → ℝ) (k : Fin P) : ℝ :=
  -(∑ j : Fin N, blockSlice α k j) / (N : ℝ)
/-- Unfolding formula for `elastanceExtractVoltage`. -/
theorem elastanceExtractVoltage_def {P N : ℕ} (α : Fin P × Fin N → ℝ) (k : Fin P) :
    elastanceExtractVoltage α k = -(∑ j : Fin N, blockSlice α k j) / (N : ℝ) := by rfl
private lemma neg_multiElastanceRect_mulVec_eq {P M N : ℕ} (α : Fin P × Fin N → ℝ) :
    -(multiElastanceRect P M N *ᵥ α) = capacitanceRhs M (elastanceExtractVoltage α) := by
  ext ⟨k, i⟩; rw [Pi.neg_apply, ← blockSlice_apply (multiElastanceRect P M N *ᵥ α) k i,
    multiElastanceRect_def, blockSlice_blockDiagMatrix_mulVec, ← Pi.neg_apply,
    neg_elastanceRect_mulVec_apply, ← elastanceExtractVoltage_def, capacitanceRhs_apply]

/-! ### Recompleted elastance linear system, main properties, and capacitance equivalence -/

/-- Stacked completion right-hand side vector `u_0 = S α_0` for recompleted elastance. -/
def elastanceRhs0 {P M N : ℕ} (X : Fin P → Fin M → Vec3) (Y : Fin P → Fin N → Vec3)
    (q : Fin P → ℝ) : Fin P × Fin M → ℝ :=
  laplaceMfsMatrix X Y *ᵥ multiElastanceCompletion0 N q
/-- Unfolding formula for `elastanceRhs0`. -/
theorem elastanceRhs0_def {P M N : ℕ} (X : Fin P → Fin M → Vec3) (Y : Fin P → Fin N → Vec3)
    (q : Fin P → ℝ) :
    elastanceRhs0 X Y q = laplaceMfsMatrix X Y *ᵥ multiElastanceCompletion0 N q := by rfl
/-- Block-row formula for `elastanceRhs0` on target body `k`. -/
theorem blockSlice_elastanceRhs0 {P M N : ℕ} (X : Fin P → Fin M → Vec3) (Y : Fin P → Fin N → Vec3)
    (q : Fin P → ℝ) (k : Fin P) : blockSlice (elastanceRhs0 X Y q) k =
      ∑ k' : Fin P, laplaceMfsBlock (X k) (Y k') *ᵥ elastanceCompletion0 N (q k') := by
  rw [elastanceRhs0_def, blockSlice_laplaceMfsMatrix_mulVec, multiElastanceCompletion0_def]
  simp only [blockSlice_ofBlockSlices]

/-- Pairwise block family of the recompleted MFS elastance collocation matrix. -/
def elastanceSystemBlocks {P M N : ℕ} (X : Fin P → Fin M → Vec3) (Y : Fin P → Fin N → Vec3)
    (k k' : Fin P) : Matrix (Fin M) (Fin N) ℝ :=
  if k = k' then laplaceMfsBlock (X k) (Y k) * (1 - elastanceProj N) + elastanceRect M N
  else laplaceMfsBlock (X k) (Y k') * (1 - elastanceProj N)
/-- Unfolding formula for `elastanceSystemBlocks`. -/
theorem elastanceSystemBlocks_def {P M N : ℕ} (X : Fin P → Fin M → Vec3)
    (Y : Fin P → Fin N → Vec3) (k k' : Fin P) : elastanceSystemBlocks X Y k k' =
      if k = k' then laplaceMfsBlock (X k) (Y k) * (1 - elastanceProj N) + elastanceRect M N
      else laplaceMfsBlock (X k) (Y k') * (1 - elastanceProj N) := by rfl
/-- Diagonal block `k = k'` of `elastanceSystemBlocks X Y`. -/
@[simp, grind =] theorem elastanceSystemBlocks_self {P M N : ℕ} (X : Fin P → Fin M → Vec3)
    (Y : Fin P → Fin N → Vec3) (k : Fin P) : elastanceSystemBlocks X Y k k =
      laplaceMfsBlock (X k) (Y k) * (1 - elastanceProj N) + elastanceRect M N := by
  simp [elastanceSystemBlocks_def]
/-- Off-diagonal block `k ≠ k'` of `elastanceSystemBlocks X Y`. -/
theorem elastanceSystemBlocks_of_ne {P M N : ℕ} (X : Fin P → Fin M → Vec3)
    (Y : Fin P → Fin N → Vec3) {k k' : Fin P} (h : k ≠ k') :
    elastanceSystemBlocks X Y k k' = laplaceMfsBlock (X k) (Y k') * (1 - elastanceProj N) := by
  simp [elastanceSystemBlocks_def, h]
/-- Global $PM \times PN$ recompleted MFS elastance collocation matrix. -/
def elastanceSystemMatrix {P M N : ℕ} (X : Fin P → Fin M → Vec3) (Y : Fin P → Fin N → Vec3) :
    Matrix (Fin P × Fin M) (Fin P × Fin N) ℝ :=
  fromBlockMatrix (elastanceSystemBlocks X Y)
/-- Unfolding formula for `elastanceSystemMatrix`. -/
theorem elastanceSystemMatrix_def {P M N : ℕ} (X : Fin P → Fin M → Vec3)
    (Y : Fin P → Fin N → Vec3) :
    elastanceSystemMatrix X Y = fromBlockMatrix (elastanceSystemBlocks X Y) := by rfl
/-- Entry `(k, i)` and `(k', j)` of `elastanceSystemMatrix X Y`. -/
@[simp, grind =] theorem elastanceSystemMatrix_apply {P M N : ℕ} (X : Fin P → Fin M → Vec3)
    (Y : Fin P → Fin N → Vec3) (k k' : Fin P) (i : Fin M) (j : Fin N) :
    elastanceSystemMatrix X Y (k, i) (k', j) =
      if k = k' then
        ((laplaceMfsBlock (X k) (Y k) * (1 - elastanceProj N) : Matrix (Fin M) (Fin N) ℝ) i j) +
          (N : ℝ)⁻¹
      else ((laplaceMfsBlock (X k) (Y k') * (1 - elastanceProj N) :
        Matrix (Fin M) (Fin N) ℝ) i j) := by
  rw [elastanceSystemMatrix_def, fromBlockMatrix_apply, elastanceSystemBlocks_def]
  split_ifs <;> rfl
private lemma elastanceSystemMatrix_eq_add {P M N : ℕ} (X : Fin P → Fin M → Vec3)
    (Y : Fin P → Fin N → Vec3) : elastanceSystemMatrix X Y =
      laplaceMfsMatrix X Y * (1 - multiElastanceProj P N) + multiElastanceRect P M N := by
  rw [laplaceMfsMatrix_def, one_sub_multiElastanceProj_eq, fromBlockMatrix_mul_blockDiagMatrix,
    multiElastanceRect_def]
  ext ⟨k, i⟩ ⟨k', j⟩; by_cases hk : k = k' <;> simp [hk]
/-- Evaluates the `k`-th block row of `elastanceSystemMatrix X Y *ᵥ α`. -/
theorem blockSlice_elastanceSystemMatrix_mulVec {P M N : ℕ} (X : Fin P → Fin M → Vec3)
    (Y : Fin P → Fin N → Vec3) (α : Fin P × Fin N → ℝ) (k : Fin P) :
    blockSlice (elastanceSystemMatrix X Y *ᵥ α) k =
      (laplaceMfsBlock (X k) (Y k) * (1 - elastanceProj N) + elastanceRect M N) *ᵥ
        blockSlice α k +
      ∑ k' ∈ Finset.univ.erase k,
        (laplaceMfsBlock (X k) (Y k') * (1 - elastanceProj N)) *ᵥ blockSlice α k' := by
  rw [elastanceSystemMatrix_def, blockSlice_fromBlockMatrix_mulVec,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k), elastanceSystemBlocks_self]
  exact congr_arg _ (Finset.sum_congr rfl fun k' hk' ↦ by
    rw [elastanceSystemBlocks_of_ne X Y (Finset.ne_of_mem_erase hk').symm])
/-- Equivalence between `elastanceSystemMatrix X Y *ᵥ α = -elastanceRhs0 X Y q` and the coupled
block-row system across `k : Fin P`. -/
theorem elastanceSystemMatrix_mulVec_eq_neg_iff {P M N : ℕ} (X : Fin P → Fin M → Vec3)
    (Y : Fin P → Fin N → Vec3) (q : Fin P → ℝ) (α : Fin P × Fin N → ℝ) :
    elastanceSystemMatrix X Y *ᵥ α = -elastanceRhs0 X Y q ↔ ∀ k : Fin P,
      (laplaceMfsBlock (X k) (Y k) * (1 - elastanceProj N) + elastanceRect M N) *ᵥ
        blockSlice α k +
      ∑ k' ∈ Finset.univ.erase k,
        (laplaceMfsBlock (X k) (Y k') * (1 - elastanceProj N)) *ᵥ blockSlice α k' =
      -blockSlice (elastanceRhs0 X Y q) k :=
  ⟨fun h k ↦ by rw [← blockSlice_elastanceSystemMatrix_mulVec, h, blockSlice_neg],
    fun h ↦ blockVec_ext fun k ↦ by
      rw [blockSlice_elastanceSystemMatrix_mulVec, blockSlice_neg, h k]⟩

/-- **Recompleted MFS elastance formulation.** If `0 < N`, each proxy node satisfies
`Y k j ∈ Ω k`, and `α` solves `elastanceSystemMatrix X Y *ᵥ α = -elastanceRhs0 X Y q`, then
`recompletedElastancePotential` is harmonic in a neighborhood of `multiBodyExt Ω`, decays to `0` at
infinity, equals `elastanceExtractVoltage α k` at `X k i`, and has discrete net charge `q k` on
each body `k`. -/
theorem elastance_formulation {P M N : ℕ} {Ω : Fin P → Set Vec3} {X : Fin P → Fin M → Vec3}
    {Y : Fin P → Fin N → Vec3} (hN : 0 < N) (hY : ∀ k j, Y k j ∈ Ω k) {q : Fin P → ℝ}
    {α : Fin P × Fin N → ℝ} (hsol : elastanceSystemMatrix X Y *ᵥ α = -elastanceRhs0 X Y q) :
    InnerProductSpace.HarmonicOnNhd (recompletedElastancePotential Y q α) (multiBodyExt Ω) ∧
      Filter.Tendsto (recompletedElastancePotential Y q α) (Filter.cocompact Vec3) (nhds 0) ∧
      (∀ k i, recompletedElastancePotential Y q α (X k i) = elastanceExtractVoltage α k) ∧
      (∀ k, ∑ j : Fin N, recompletedElastanceStrength q α k j = q k) := by
  have hcol_vec : laplaceMfsMatrix X Y *ᵥ ofBlockSlices (recompletedElastanceStrength q α) =
      -(multiElastanceRect P M N *ᵥ α) := by
    rw [ofBlockSlices_recompletedElastanceStrength, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      ← elastanceRhs0_def]
    have h0 : (laplaceMfsMatrix X Y * (1 - multiElastanceProj P N)) *ᵥ α +
        multiElastanceRect P M N *ᵥ α + elastanceRhs0 X Y q = 0 := by
      rw [← Matrix.add_mulVec, ← elastanceSystemMatrix_eq_add, hsol, neg_add_cancel]
    exact eq_neg_iff_add_eq_zero.mpr (by rw [← h0]; abel)
  have hslice : blockSlice (ofBlockSlices (recompletedElastanceStrength q α)) =
      recompletedElastanceStrength q α := funext (blockSlice_ofBlockSlices _)
  refine ⟨?_, ?_, fun k i ↦ ?_, fun k ↦ sum_recompletedElastanceStrength hN q α k⟩
  · rw [recompletedElastancePotential_def]
    exact harmonicOnNhd_laplaceMfsPotential hY (recompletedElastanceStrength q α)
  · rw [recompletedElastancePotential_def]
    exact tendsto_laplaceMfsPotential_cocompact Y (recompletedElastanceStrength q α)
  · rw [recompletedElastancePotential_apply, ← hslice, ← laplaceMfsMatrix_mulVec_apply, hcol_vec,
      neg_multiElastanceRect_mulVec_eq, capacitanceRhs_apply]

/-- **Multi-sphere net-charge specialization of recompleted MFS elastance.** On well-separated
open balls `sphereBodies c R` with interior proxy points, any solution `α` (`0 < N`) realizes
continuous spherical surface flux `sphereNetCharge = q k` on every sphere `k`. -/
theorem elastance_formulation_sphereNetCharge {P M N : ℕ} {c : Fin P → Vec3} {R : Fin P → ℝ}
    (hN : 0 < N) (hR : ∀ k, 0 < R k)
    (hsep : Pairwise fun k₁ k₂ ↦ R k₁ + R k₂ < dist (c k₁) (c k₂))
    {X : Fin P → Fin M → Vec3} {Y : Fin P → Fin N → Vec3}
    (hY : ∀ k j, Y k j ∈ Metric.ball (c k) (R k)) {q : Fin P → ℝ} {α : Fin P × Fin N → ℝ}
    (hsol : elastanceSystemMatrix X Y *ᵥ α = -elastanceRhs0 X Y q) :
    IsDisjointBoundedBodies (sphereBodies c R) ∧
      InnerProductSpace.HarmonicOnNhd (recompletedElastancePotential Y q α)
        (multiBodyExt (sphereBodies c R)) ∧
      Filter.Tendsto (recompletedElastancePotential Y q α) (Filter.cocompact Vec3) (nhds 0) ∧
      (∀ k i, recompletedElastancePotential Y q α (X k i) = elastanceExtractVoltage α k) ∧
      (∀ k, sphereNetCharge (c k) (R k) (recompletedElastancePotential Y q α) = q k) := by
  obtain ⟨hharm, hdec, hcol, hchg⟩ := elastance_formulation (Ω := sphereBodies c R) hN hY hsol
  refine ⟨isDisjointBoundedBodies_sphereBodies hR hsep, hharm, hdec, hcol, fun k ↦ ?_⟩
  rw [recompletedElastancePotential_def,
    sphereNetCharge_laplaceMfsPotential hR hsep hY (recompletedElastanceStrength q α) k]
  exact hchg k

/-- **Forward capacitance-from-elastance collocation reduction.** Every solution `α` (`0 < N`)
yields strengths and voltages solving capacitance collocation with extracted charges `q`. -/
theorem capacitance_sol_of_elastance_sol {P M N : ℕ} {X : Fin P → Fin M → Vec3}
    {Y : Fin P → Fin N → Vec3} {q : Fin P → ℝ} {α : Fin P × Fin N → ℝ} (hN : 0 < N)
    (hsol : elastanceSystemMatrix X Y *ᵥ α = -elastanceRhs0 X Y q) :
    let β : Fin P × Fin N → ℝ := ofBlockSlices (recompletedElastanceStrength q α)
    let φ : Fin P → ℝ := elastanceExtractVoltage α
    laplaceMfsMatrix X Y *ᵥ β = capacitanceRhs M φ ∧ ∀ k, laplaceExtractCharge β k = q k := by
  obtain ⟨_, _, hcol, hchg⟩ :=
    elastance_formulation (Ω := fun _ ↦ Set.univ) hN (fun _ _ ↦ Set.mem_univ _) hsol
  have hslice : blockSlice (ofBlockSlices (recompletedElastanceStrength q α)) =
      recompletedElastanceStrength q α := funext (blockSlice_ofBlockSlices _)
  refine ⟨by ext ⟨k, i⟩; rw [laplaceMfsMatrix_mulVec_apply, hslice,
    ← recompletedElastancePotential_apply, hcol k i, capacitanceRhs_apply],
    fun k ↦ by rw [laplaceExtractCharge_def, blockSlice_ofBlockSlices]; exact hchg k⟩

/-- **Converse elastance-from-capacitance collocation reconstruction.** Any capacitance solution
`(β, φ)` with charges `q` (`0 < N`) reconstructs a solution `α` to the recompleted system. -/
theorem elastance_sol_of_capacitance_sol {P M N : ℕ} {X : Fin P → Fin M → Vec3}
    {Y : Fin P → Fin N → Vec3} {q φ : Fin P → ℝ} {β : Fin P × Fin N → ℝ} (hN : 0 < N)
    (hcap : laplaceMfsMatrix X Y *ᵥ β = capacitanceRhs M φ)
    (hchg : ∀ k : Fin P, laplaceExtractCharge β k = q k) :
    let α : Fin P × Fin N → ℝ :=
      ofBlockSlices fun k ↦ (1 - elastanceProj N) *ᵥ blockSlice β k - φ k • onesVec N
    elastanceSystemMatrix X Y *ᵥ α = -elastanceRhs0 X Y q ∧
      recompletedElastanceStrength q α = blockSlice β ∧ elastanceExtractVoltage α = φ := by
  intro α; have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hproj_α : ∀ k, (1 - elastanceProj N) *ᵥ blockSlice α k =
      (1 - elastanceProj N) *ᵥ blockSlice β k := fun k ↦ by
    rw [blockSlice_ofBlockSlices, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      one_sub_elastanceProj_mul_self hN, Matrix.mulVec_smul,
      one_sub_elastanceProj_mulVec_onesVec hN, smul_zero, sub_zero]
  have hrec : recompletedElastanceStrength q α = blockSlice β := by
    ext k j; have hsum_k : ∑ l : Fin N, β (k, l) = q k := by
      simpa [laplaceExtractCharge_def] using hchg k
    rw [recompletedElastanceStrength_def, hproj_α k]; simp [Matrix.sub_mulVec, hsum_k]
  have hvolt : elastanceExtractVoltage α = φ := by
    ext k; rw [elastanceExtractVoltage_def, blockSlice_ofBlockSlices]
    simp only [Pi.sub_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one,
      Finset.sum_sub_distrib, sum_one_sub_elastanceProj_mulVec hN (blockSlice β k), zero_sub,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, neg_neg]
    exact mul_div_cancel_left₀ (φ k) hN0
  refine ⟨?_, hrec, hvolt⟩
  have hsplit : (1 - multiElastanceProj P N) *ᵥ α = β - multiElastanceCompletion0 N q := by
    have hof := ofBlockSlices_recompletedElastanceStrength q α
    rw [hrec, ofBlockSlices_blockSlice] at hof; exact eq_sub_of_add_eq hof.symm
  have hrect : multiElastanceRect P M N *ᵥ α = -capacitanceRhs M φ := by
    rw [← neg_eq_iff_eq_neg, neg_multiElastanceRect_mulVec_eq, hvolt]
  rw [elastanceSystemMatrix_eq_add, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hsplit,
    Matrix.mulVec_sub, hcap, ← elastanceRhs0_def, hrect]; abel

/-- **Exact ones-matrix nullspace removal characterization.** For `0 < N`, the one-body
recompleted operator `(S * (1 - elastanceProj N) + elastanceRect M N).mulVec` is injective if and
only if `S` is injective on zero-sum vectors and `onesVec M` is outside their image. -/
theorem mulVec_oneBodyElastanceBlock_injective_iff {M N : ℕ} (hN : 0 < N)
    (S : Matrix (Fin M) (Fin N) ℝ) :
    Function.Injective (S * (1 - elastanceProj N) + elastanceRect M N).mulVec ↔
      (∀ β : Fin N → ℝ, ∑ j : Fin N, β j = 0 → S *ᵥ β = 0 → β = 0) ∧
        (∀ β : Fin N → ℝ, ∑ j : Fin N, β j = 0 → S *ᵥ β ≠ onesVec M) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let A := S * (1 - elastanceProj N) + elastanceRect M N
  refine ⟨fun hinj ↦ ⟨fun β hsum hS0 ↦ ?_, fun β hsum hS1 ↦ ?_⟩, ?_⟩
  · have hβ_fix : (1 - elastanceProj N) *ᵥ β = β :=
      (one_sub_elastanceProj_mulVec_eq_self_iff hN β).mpr hsum
    have hrect0 : elastanceRect M N *ᵥ β = 0 := by ext i; simp [hsum]
    exact hinj (by rw [Matrix.mulVec_zero, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hβ_fix,
      hS0, hrect0, add_zero])
  · let α : Fin N → ℝ := β - onesVec N
    have hα_proj : (1 - elastanceProj N) *ᵥ α = β := by
      rw [Matrix.mulVec_sub, (one_sub_elastanceProj_mulVec_eq_self_iff hN β).mpr hsum,
        one_sub_elastanceProj_mulVec_onesVec hN, sub_zero]
    have hα_rect : elastanceRect M N *ᵥ α = -onesVec M := by
      ext i; simp only [α, elastanceRect_mulVec_apply, Pi.sub_apply, Finset.sum_sub_distrib,
        hsum, zero_sub, Pi.neg_apply, onesVec_apply, neg_div, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, div_self hN0]
    have hα0 : β = onesVec N := sub_eq_zero.mp (hinj (by rw [Matrix.mulVec_zero,
      Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hα_proj, hS1, hα_rect, add_neg_cancel]))
    rw [hα0, sum_onesVec] at hsum; exact hN0 hsum
  · rintro ⟨hker, hrange⟩ α₁ α₂ h12
    let α : Fin N → ℝ := α₁ - α₂; let β : Fin N → ℝ := (1 - elastanceProj N) *ᵥ α
    let c : ℝ := (∑ j : Fin N, α j) / (N : ℝ)
    have hAα : A *ᵥ α = 0 := by dsimp only [α]; rw [Matrix.mulVec_sub, h12, sub_self]
    have hβ_sum : ∑ j : Fin N, β j = 0 := sum_one_sub_elastanceProj_mulVec hN α
    have hrect_c : elastanceRect M N *ᵥ α = c • onesVec M := by ext i; simp [c]
    have hSβ : S *ᵥ β = (-c) • onesVec M := by
      dsimp only [A] at hAα; rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hrect_c] at hAα
      simpa [β, neg_smul] using eq_neg_of_add_eq_zero_left hAα
    by_cases hc : c = 0
    · have hβ0 : β = 0 := hker β hβ_sum (by simpa [hc] using hSβ)
      have hα_decomp : α = β + c • onesVec N := by ext j; simp [β, c, Matrix.sub_mulVec]
      rw [hβ0, hc, zero_smul, add_zero] at hα_decomp; exact sub_eq_zero.mp hα_decomp
    · have hc_neg : -c ≠ 0 := neg_ne_zero.mpr hc; let β' : Fin N → ℝ := (-c)⁻¹ • β
      have hβ'_sum : ∑ j : Fin N, β' j = 0 := by
        simp only [β', Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hβ_sum, mul_zero]
      exact False.elim (hrange β' hβ'_sum (by
        rw [Matrix.mulVec_smul, hSβ, inv_smul_smul₀ hc_neg]))

/-! ### One-body preconditioning specialization and two-sphere non-vacuity witness -/

/-- Congruent particles related by `R ∈ O(3)` and shift `c` share identical recompleted diagonal
blocks and `relTruncSvdPinv` preconditioners. -/
theorem elastanceSystemBlocks_self_orth {P M N : ℕ} {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (X0 : Fin M → Vec3) (Y0 : Fin N → Vec3)
    (X : Fin P → Fin M → Vec3) (Y : Fin P → Fin N → Vec3) (k : Fin P) (c : Vec3)
    (hX : ∀ i : Fin M, X k i = c + WithLp.toLp 2 (R *ᵥ (X0 i).ofLp))
    (hY : ∀ j : Fin N, Y k j = c + WithLp.toLp 2 (R *ᵥ (Y0 j).ofLp)) (ε : ℝ) :
    relTruncSvdPinv (elastanceSystemBlocks X Y k k) ε =
      relTruncSvdPinv (laplaceMfsBlock X0 Y0 * (1 - elastanceProj N) + elastanceRect M N) ε := by
  rw [elastanceSystemBlocks_self, laplaceMfsBlock_orth hR X0 (X k) Y0 (Y k) c hX hY]

/-- Global $PM \times PM$ square matrix of the right-preconditioned recompleted MFS elastance
system. -/
def elastancePrecondMatrix {P M N : ℕ} (X : Fin P → Fin M → Vec3) (Y : Fin P → Fin N → Vec3)
    (ε : ℝ) : Matrix (Fin P × Fin M) (Fin P × Fin M) ℝ :=
  recompletedPrecondMatrix (fun k k' ↦ laplaceMfsBlock (X k) (Y k')) (fun _ ↦ elastanceProj N)
    (fun k ↦ relTruncSvdPinv (elastanceSystemBlocks X Y k k) ε)
/-- Unfolding formula for `elastancePrecondMatrix`. -/
theorem elastancePrecondMatrix_def {P M N : ℕ} (X : Fin P → Fin M → Vec3)
    (Y : Fin P → Fin N → Vec3) (ε : ℝ) : elastancePrecondMatrix X Y ε =
      recompletedPrecondMatrix (fun k k' ↦ laplaceMfsBlock (X k) (Y k')) (fun _ ↦ elastanceProj N)
        (fun k ↦ relTruncSvdPinv (elastanceSystemBlocks X Y k k) ε) := by rfl
/-- Four-stage fast matrix-vector product for the right-preconditioned MFS elastance system. -/
def elastancePrecondMatvec {P M N : ℕ} (X : Fin P → Fin M → Vec3) (Y : Fin P → Fin N → Vec3)
    (ε : ℝ) (γ : Fin P × Fin M → ℝ) : Fin P × Fin M → ℝ :=
  recompletedPrecondMatvec (fun k k' ↦ laplaceMfsBlock (X k) (Y k')) (fun _ ↦ elastanceProj N)
    (fun k ↦ relTruncSvdPinv (elastanceSystemBlocks X Y k k) ε) γ
/-- Unfolding formula for `elastancePrecondMatvec`. -/
theorem elastancePrecondMatvec_def {P M N : ℕ} (X : Fin P → Fin M → Vec3)
    (Y : Fin P → Fin N → Vec3) (ε : ℝ) (γ : Fin P × Fin M → ℝ) : elastancePrecondMatvec X Y ε γ =
      recompletedPrecondMatvec (fun k k' ↦ laplaceMfsBlock (X k) (Y k')) (fun _ ↦ elastanceProj N)
        (fun k ↦ relTruncSvdPinv (elastanceSystemBlocks X Y k k) ε) γ := by rfl
/-- **Exact four-stage `matvec` equivalence** for `elastancePrecondMatrix`. -/
theorem elastancePrecondMatvec_eq_mulVec {P M N : ℕ} (X : Fin P → Fin M → Vec3)
    (Y : Fin P → Fin N → Vec3) (ε : ℝ) (γ : Fin P × Fin M → ℝ) :
    elastancePrecondMatvec X Y ε γ = elastancePrecondMatrix X Y ε *ᵥ γ := by
  rw [elastancePrecondMatvec_def, elastancePrecondMatrix_def]
  exact recompletedPrecondMatvec_eq_mulVec _ _ _ γ
/-- Forward preconditioned elastance reconstruction of a global solution `α` from `γ`. -/
theorem elastancePrecond_sol_forward {P M N : ℕ} (X : Fin P → Fin M → Vec3)
    (Y : Fin P → Fin N → Vec3) (ε : ℝ) {q : Fin P → ℝ} {γ : Fin P × Fin M → ℝ}
    (hγ : ∀ k : Fin P, elastanceSystemBlocks X Y k k *ᵥ
      (relTruncSvdPinv (elastanceSystemBlocks X Y k k) ε *ᵥ blockSlice γ k) = blockSlice γ k)
    (hsol : elastancePrecondMatrix X Y ε *ᵥ γ = -elastanceRhs0 X Y q) :
    elastanceSystemMatrix X Y *ᵥ (ofBlockSlices fun k ↦
      relTruncSvdPinv (elastanceSystemBlocks X Y k k) ε *ᵥ blockSlice γ k) =
      -elastanceRhs0 X Y q := by
  rw [elastanceSystemMatrix_mulVec_eq_neg_iff]
  have hγ' : ∀ k, recompletedDiagBlock (laplaceMfsBlock (X k) (Y k)) (elastanceProj N)
      (elastanceRect M N) *ᵥ (relTruncSvdPinv (elastanceSystemBlocks X Y k k) ε *ᵥ
        blockSlice γ k) = blockSlice γ k := fun k ↦ by
    rw [recompletedDiagBlock_def, ← elastanceSystemBlocks_self]; exact hγ k
  have hfwd := recompletedPrecond_sol_forward (fun k k' ↦ laplaceMfsBlock (X k) (Y k'))
    (fun _ ↦ elastanceProj N) (fun _ ↦ elastanceRect M N)
    (fun k ↦ relTruncSvdPinv (elastanceSystemBlocks X Y k k) ε) hγ'
    (by rwa [← elastancePrecondMatrix_def])
  intro k; simpa only [recompletedDiagBlock_def] using hfwd k
/-- **Exact solution correspondence** for `elastancePrecondMatrix`. -/
theorem elastancePrecond_sol_iff {P M N : ℕ} (X : Fin P → Fin M → Vec3)
    (Y : Fin P → Fin N → Vec3) (ε : ℝ)
    (hleft : ∀ k, relTruncSvdPinv (elastanceSystemBlocks X Y k k) ε *
      elastanceSystemBlocks X Y k k = 1) (q : Fin P → ℝ) :
    (∃ α : Fin P × Fin N → ℝ, elastanceSystemMatrix X Y *ᵥ α = -elastanceRhs0 X Y q) ↔
      ∃ γ : Fin P × Fin M → ℝ, (∀ k : Fin P, elastanceSystemBlocks X Y k k *ᵥ
        (relTruncSvdPinv (elastanceSystemBlocks X Y k k) ε *ᵥ blockSlice γ k) = blockSlice γ k) ∧
        elastancePrecondMatrix X Y ε *ᵥ γ = -elastanceRhs0 X Y q := by
  simp_rw [elastanceSystemMatrix_mulVec_eq_neg_iff, ← recompletedDiagBlock_def,
    elastancePrecondMatrix_def]
  have hleft' : ∀ k, relTruncSvdPinv (elastanceSystemBlocks X Y k k) ε *
      recompletedDiagBlock (laplaceMfsBlock (X k) (Y k)) (elastanceProj N) (elastanceRect M N) =
      1 := fun k ↦ by rw [recompletedDiagBlock_def, ← elastanceSystemBlocks_self]; exact hleft k
  have hiff := recompletedPrecond_sol_iff (fun k k' ↦ laplaceMfsBlock (X k) (Y k'))
    (fun _ ↦ elastanceProj N) (fun _ ↦ elastanceRect M N)
    (fun k ↦ relTruncSvdPinv (elastanceSystemBlocks X Y k k) ε) hleft' (elastanceRhs0 X Y q)
  refine hiff.trans (exists_congr fun γ ↦ and_congr_left fun _ ↦ forall_congr' fun k ↦ ?_)
  rw [recompletedDiagBlock_def, ← elastanceSystemBlocks_self]

private def twoSphereCenters : Fin 2 → Vec3 := ![0, WithLp.toLp 2 ![4, 0, 0]]
private def twoSphereRadii : Fin 2 → ℝ := ![1, 1]
private def twoSphereTargets : Fin 2 → Fin 1 → Vec3 :=
  ![fun _ ↦ WithLp.toLp 2 ![1, 0, 0], fun _ ↦ WithLp.toLp 2 ![5, 0, 0]]
private def twoSphereProxies : Fin 2 → Fin 2 → Vec3 :=
  ![![WithLp.toLp 2 ![0, 1 / 2, 0], WithLp.toLp 2 ![0, -(1 / 2), 0]],
    ![WithLp.toLp 2 ![4, 1 / 2, 0], WithLp.toLp 2 ![4, -(1 / 2), 0]]]
private lemma twoSphere_norm_sq_eq {x y : Vec3} {r : ℝ} (hr : 0 ≤ r)
    (hsq : ∑ i : Fin 3, (x.ofLp i - y.ofLp i) ^ 2 = r ^ 2) : ‖x - y‖ = r := by
  refine (sq_eq_sq₀ (norm_nonneg _) hr).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq]; simpa using hsq
private lemma twoSphere_kernel_symm (k k' : Fin 2) :
    laplaceKernel3D (twoSphereTargets k 0) (twoSphereProxies k' 0) =
      laplaceKernel3D (twoSphereTargets k 0) (twoSphereProxies k' 1) := by
  have hnorm : ‖twoSphereTargets k 0 - twoSphereProxies k' 0‖ =
      ‖twoSphereTargets k 0 - twoSphereProxies k' 1‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    fin_cases k <;> fin_cases k' <;> simp [twoSphereTargets, twoSphereProxies, Fin.sum_univ_three]
  rw [laplaceKernel3D_def, laplaceKernel3D_def, TauCeti.newtonianKernel_three,
    TauCeti.newtonianKernel_three, hnorm]
private lemma twoSphere_block_mul_one_sub_eq_zero (k k' : Fin 2) :
    laplaceMfsBlock (twoSphereTargets k) (twoSphereProxies k') * (1 - elastanceProj 2) = 0 := by
  ext i j; fin_cases i; have hsymm := twoSphere_kernel_symm k k'
  fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply, hsymm] <;> ring

/-- **Intended-domain $P = 2$ disjoint unit-sphere non-vacuity witness.** On two disjoint unit
balls $B(0, 1)$ and $B((4, 0, 0), 1)$ with $N = 2$ distinct interior proxy points per sphere,
$M = 1$ boundary collocation node per sphere, and nonzero prescribed charges $q = (2, 1)$, an
explicit closed-form solution `α` solves `elastanceSystemMatrix X Y *ᵥ α = -elastanceRhs0 X Y q`
with positive voltages and continuous surface charges `sphereNetCharge = 2` and `1`. -/
theorem elastance_twoSphere_witness :
    ∃ (c : Fin 2 → Vec3) (R : Fin 2 → ℝ) (X : Fin 2 → Fin 1 → Vec3)
      (Y : Fin 2 → Fin 2 → Vec3) (q : Fin 2 → ℝ) (α : Fin 2 × Fin 2 → ℝ),
      IsDisjointBoundedBodies (sphereBodies c R) ∧ (∀ k, Function.Injective (Y k)) ∧
      (∀ k j, Y k j ∈ sphereBodies c R k) ∧ (∀ k i, X k i ∈ frontier (sphereBodies c R k)) ∧
      q 0 = 2 ∧ q 1 = 1 ∧ elastanceSystemMatrix X Y *ᵥ α = -elastanceRhs0 X Y q ∧
      InnerProductSpace.HarmonicOnNhd (recompletedElastancePotential Y q α)
        (multiBodyExt (sphereBodies c R)) ∧
      Filter.Tendsto (recompletedElastancePotential Y q α) (Filter.cocompact Vec3) (nhds 0) ∧
      (∀ k i, recompletedElastancePotential Y q α (X k i) = elastanceExtractVoltage α k) ∧
      (∀ k, 0 < elastanceExtractVoltage α k) ∧
      (∀ k, sphereNetCharge (c k) (R k) (recompletedElastancePotential Y q α) = q k) := by
  let c := twoSphereCenters; let R := twoSphereRadii
  let X := twoSphereTargets; let Y := twoSphereProxies
  let q : Fin 2 → ℝ := ![2, 1]
  let α : Fin 2 × Fin 2 → ℝ := fun (k, _) ↦ -elastanceRhs0 X Y q (k, 0)
  have hR : ∀ k : Fin 2, 0 < R k := fun k ↦ by fin_cases k <;> norm_num [R, twoSphereRadii]
  have hsep : Pairwise fun k₁ k₂ ↦ R k₁ + R k₂ < dist (c k₁) (c k₂) := by
    intro k₁ k₂ hk
    have hd : dist (c k₁) (c k₂) = 4 := by
      rw [dist_eq_norm]; refine twoSphere_norm_sq_eq (by norm_num) ?_
      fin_cases k₁ <;> fin_cases k₂ <;> first | exact absurd rfl hk |
        simp [c, twoSphereCenters, Fin.sum_univ_three]
    rw [hd]; fin_cases k₁ <;> fin_cases k₂ <;> norm_num [R, twoSphereRadii]
  have hY_inj : ∀ k : Fin 2, Function.Injective (Y k) := by
    intro k j₁ j₂ hj; by_contra hne
    have h1 := congr_arg (fun v : Vec3 ↦ v.ofLp 1) hj
    fin_cases k <;> fin_cases j₁ <;> fin_cases j₂ <;>
      first | exact hne rfl | (simp [Y, twoSphereProxies] at h1; norm_num at h1)
  have hY_ball : ∀ k j, Y k j ∈ Metric.ball (c k) (R k) := by
    intro k j; rw [Metric.mem_ball, dist_eq_norm]
    have hnorm : ‖Y k j - c k‖ = 1 / 2 := twoSphere_norm_sq_eq (by norm_num) (by
      fin_cases k <;> fin_cases j <;>
        simp [Y, c, twoSphereProxies, twoSphereCenters, Fin.sum_univ_three])
    rw [hnorm]; fin_cases k <;> norm_num [R, twoSphereRadii]
  have hX_front : ∀ k i, X k i ∈ frontier (sphereBodies c R k) := by
    intro k i; fin_cases i
    rw [sphereBodies_def, frontier_ball (c k) (hR k).ne', Metric.mem_sphere, dist_eq_norm]
    refine twoSphere_norm_sq_eq (by fin_cases k <;> norm_num [R, twoSphereRadii]) ?_
    fin_cases k <;>
      simp [X, c, R, twoSphereTargets, twoSphereCenters, twoSphereRadii, Fin.sum_univ_three]
    norm_num
  have hsol : elastanceSystemMatrix X Y *ᵥ α = -elastanceRhs0 X Y q := by
    rw [elastanceSystemMatrix_mulVec_eq_neg_iff]; intro k; ext i; rw [Fin.eq_zero i]
    simp only [X, Y, twoSphere_block_mul_one_sub_eq_zero, zero_add, Matrix.zero_mulVec,
      Finset.sum_const_zero, add_zero, elastanceRect_mulVec_apply, blockSlice_apply,
      Fin.sum_univ_two, α, Pi.neg_apply]; ring
  have hpos_rhs : ∀ k : Fin 2, 0 < elastanceRhs0 X Y q (k, 0) := by
    intro k; rw [elastanceRhs0_def]; simp only [Matrix.mulVec, dotProduct, laplaceMfsMatrix_apply,
      multiElastanceCompletion0_apply, Fintype.sum_prod_type]
    refine Finset.sum_pos (fun k' _ ↦ Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty)
      Finset.univ_nonempty
    have hne : X k 0 ≠ Y k' j := fun hxy ↦ by
      have hxs : X k 0 ∈ Metric.sphere (c k) (R k) := by
        have hf := hX_front k 0; rwa [sphereBodies_def, frontier_ball (c k) (hR k).ne'] at hf
      rw [hxy] at hxs; rcases eq_or_ne k k' with rfl | hkk'
      · exact (Metric.mem_ball.mp (hY_ball k j)).ne (Metric.mem_sphere.mp hxs)
      · exact (lt_dist_of_mem_other_sphereBody hsep hkk' (hY_ball k' j)).ne'
          (Metric.mem_sphere.mp hxs)
    have hG : 0 < laplaceKernel3D (X k 0) (Y k' j) := by
      rw [laplaceKernel3D_eq_inv_four_pi_norm hne]
      have hnorm : 0 < ‖X k 0 - Y k' j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      positivity
    exact mul_pos hG (by fin_cases k' <;> norm_num [q])
  have hvolt_pos : ∀ k : Fin 2, 0 < elastanceExtractVoltage α k := fun k ↦ by
    rw [elastanceExtractVoltage_def]; simp only [blockSlice_apply, Fin.sum_univ_two, α]
    linarith [hpos_rhs k]
  obtain ⟨hdisj, hharm, hdec, hcol, hchg⟩ :=
    elastance_formulation_sphereNetCharge Nat.zero_lt_two hR hsep hY_ball hsol
  exact ⟨c, R, X, Y, q, α, hdisj, hY_inj, hY_ball, hX_front, rfl, rfl, hsol, hharm, hdec, hcol,
    hvolt_pos, hchg⟩

end Papers.arxiv_2409_04215
