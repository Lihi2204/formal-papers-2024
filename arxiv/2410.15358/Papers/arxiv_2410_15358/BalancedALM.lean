module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiageng Wu, Bo Jiang, Xinxin Li, Ya-Feng
   Liu, Jianhua Yuan, "A New Adaptive Balanced Augmented Lagrangian Method with Application to
   ISAC Beamforming Design", arXiv:2410.15358 (v1), https://arxiv.org/abs/2410.15358. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.EReal.Operations

/-!
# Balanced Augmented Lagrangian Method and Lifted Monotone Inclusion

This module formalizes the linear-equality constrained convex optimization model,
the classical Augmented Lagrangian (AL) method, the Balanced Augmented Lagrangian (BAL)
method, and its lifted Douglas-Rachford / maximal monotone operator reformulation from
Sections I, II-A, and II-B of Wu et al. (`arXiv:2410.15358v1`), built on canonical
`Optimization.erealSubdifferential`, `Optimization.erealIndicator`, `TauCeti.moreauYosidaResolvent`,
and `TauCeti.proximalMap` carriers under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_15358.matVec` and `Papers.arxiv_2410_15358.matAdjVec`:
  Complex matrix-vector multiplication $\mathbf{D}\mathbf{u}$ and conjugate-transpose action
  $\mathbf{D}^\dagger\boldsymbol{\lambda}$ on `EuclideanSpace ℂ (Fin n)` and
  `EuclideanSpace ℂ (Fin m)`, together with complex and real inner-product adjointness.
* `Papers.arxiv_2410_15358.balNormalMat` and `Papers.arxiv_2410_15358.balNormalSolve`:
  The regularized normal matrix $\mathbf{D}\mathbf{D}^\dagger + \theta^2 \mathbf{I}$, proofs of
  its Hermitian symmetry, strict positive definiteness, coercivity, and invertibility for
  $\theta \neq 0$, and the unique solution operator for the dual update system.
* `Papers.arxiv_2410_15358.linearEqFeasibleSet`,
  `Papers.arxiv_2410_15358.IsLinearEqOptimal`,
  `Papers.arxiv_2410_15358.erealSubdifferential_monotonicity`,
  `Papers.arxiv_2410_15358.IsKKTPair`,
  `Papers.arxiv_2410_15358.proximalObjective`, and
  `Papers.arxiv_2410_15358.IsProxPoint`:
  Feasible set, primal optimality, KKT optimality conditions via
  `Optimization.erealSubdifferential`, and proximal operator relation for extended-real objectives
  $f : \mathbb{C}^n \to \mathbb{R} \cup \{\pm\infty\}$, including equivalence with
  `TauCeti.moreauYosidaResolvent` (`isProxPoint_iff_mem_moreauYosidaResolvent`), equivalence with
  global minimization of `proximalObjective` (`isProxPoint_iff_isMin_proximalObjective`),
  existence and uniqueness via `TauCeti.proximalMap` (`existsUnique_isProxPoint`,
  `isProxPoint_proximalMap`, `isProxPoint_iff_eq_proximalMap`), and firm nonexpansiveness.
* `Papers.arxiv_2410_15358.augLagrangian`,
  `Papers.arxiv_2410_15358.IsAugLagSaddle`,
  `Papers.arxiv_2410_15358.IsALMUpdate`, and
  `Papers.arxiv_2410_15358.IsBALStep`:
  Classical Augmented Lagrangian $\mathcal{L}_\beta(\mathbf{u};\boldsymbol{\lambda})$,
  saddle-point equivalence with KKT pairs and primal optimality, classical AL iteration, BAL
  iteration, dual linear system equivalence, and fixed-point characterization via KKT conditions.
* `Papers.arxiv_2410_15358.liftedFeasibleSet`,
  `Papers.arxiv_2410_15358.liftedH`,
  `Papers.arxiv_2410_15358.liftedG`,
  `Papers.arxiv_2410_15358.liftedAffineProj`, and
  `Papers.arxiv_2410_15358.InLiftedSubdiff`:
  Lifted problem reformulation
  $\mathbf{D}\mathbf{u} + \theta\mathbf{v} = \mathbf{b}, \mathbf{v} = \mathbf{0}$,
  splitting functions $h(\mathbf{u},\mathbf{v})$ and $g(\mathbf{u},\mathbf{v})$ built with
  `Optimization.erealIndicator`, closed-form nearest-point orthogonal projection onto the lifted
  affine subspace, and equivalence of the zero-sum subdifferential inclusion
  $\mathbf{0} \in (\partial h + \partial g)(\mathbf{u}^*, \mathbf{0})$ with the KKT conditions.

## Source correspondence

* Problem (1) (`\eqref{eq:gmodel}`) and proximal operator definition in Section I:
  `linearEqFeasibleSet`, `IsLinearEqOptimal`, `IsProxPoint`,
  `isProxPoint_iff_mem_moreauYosidaResolvent`, `isProxPoint_iff_isMin_proximalObjective`,
  `existsUnique_isProxPoint`, `isProxPoint_proximalMap`, `isProxPoint_minimizes`,
  `eq_of_isProxPoint`.
* Classical Augmented Lagrangian and iteration (2) (`\eqref{alg:ALM}`) in Section I:
  `augLagrangian`, `IsAugLagSaddle`, `IsALMUpdate`, `IsKKTPair.isAugLagSaddle`,
  `IsAugLagSaddle.isLinearEqOptimal`.
* Balanced Augmented Lagrangian iteration (3) (`\eqref{alg:BALM-p}`) and dual linear equation (4)
  (`\eqref{dualupdate}`) in Section II-A:
  `balNormalMat`, `posDef_balNormalMat`, `isUnit_balNormalMat`, `balNormalSolve`,
  `matVec_balNormalMat_eq_iff`, `IsBALStep`, `isBALStep_dual_eq_iff`,
  `isBALStep_fixedPoint_iff_isKKTPair`.
* Lifted reformulations (5)–(7) (`\eqref{prob:lift1}`, `\eqref{eq:gmodel:lift}`,
  `\eqref{prob:maxAB}`) in Section II-B:
  `liftedFeasibleSet`, `IsLiftedOptimal`, `isLinearEqOptimal_iff_isLiftedOptimal`,
  `liftedH`, `liftedG`, `liftedAffineProj`, `InLiftedSubdiff`,
  `zero_in_liftedSubdiff_sum_iff_exists_isKKTPair`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_15358

open Matrix Complex
open scoped Matrix ComplexOrder InnerProductSpace RealInnerProductSpace

variable {m n : ℕ}

/-! ### Section 1: Complex Euclidean Adjoint Pairing and BAL Regularized Normal Matrix -/

/-- Matrix-vector action $\mathbf{D}\mathbf{u}$ on `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def matVec (D : Matrix (Fin m) (Fin n) ℂ)
    (u : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 (D *ᵥ u.ofLp)

/-- Conjugate-transpose matrix-vector action $\mathbf{D}^\dagger\boldsymbol{\lambda}$ on
`EuclideanSpace ℂ (Fin m)`. -/
noncomputable def matAdjVec (D : Matrix (Fin m) (Fin n) ℂ)
    (lam : EuclideanSpace ℂ (Fin m)) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (Dᴴ *ᵥ lam.ofLp)

theorem matVec_def (D : Matrix (Fin m) (Fin n) ℂ) (u : EuclideanSpace ℂ (Fin n)) :
    matVec D u = WithLp.toLp 2 (D *ᵥ u.ofLp) := rfl

theorem matAdjVec_def (D : Matrix (Fin m) (Fin n) ℂ) (lam : EuclideanSpace ℂ (Fin m)) :
    matAdjVec D lam = WithLp.toLp 2 (Dᴴ *ᵥ lam.ofLp) := rfl

@[simp, grind =] theorem matVec_ofLp (D : Matrix (Fin m) (Fin n) ℂ)
    (u : EuclideanSpace ℂ (Fin n)) : (matVec D u).ofLp = D *ᵥ u.ofLp := rfl

@[simp, grind =] theorem matAdjVec_ofLp (D : Matrix (Fin m) (Fin n) ℂ)
    (lam : EuclideanSpace ℂ (Fin m)) : (matAdjVec D lam).ofLp = Dᴴ *ᵥ lam.ofLp := rfl

@[simp, grind =] theorem matVec_apply (D : Matrix (Fin m) (Fin n) ℂ)
    (u : EuclideanSpace ℂ (Fin n)) (i : Fin m) : (matVec D u).ofLp i = (D *ᵥ u.ofLp) i := rfl

@[simp, grind =] theorem matAdjVec_apply (D : Matrix (Fin m) (Fin n) ℂ)
    (lam : EuclideanSpace ℂ (Fin m)) (j : Fin n) :
    (matAdjVec D lam).ofLp j = (Dᴴ *ᵥ lam.ofLp) j := rfl

theorem matAdjVec_eq_matVec_conjTranspose (D : Matrix (Fin m) (Fin n) ℂ)
    (lam : EuclideanSpace ℂ (Fin m)) : matAdjVec D lam = matVec Dᴴ lam := rfl

@[simp] theorem matVec_zero (D : Matrix (Fin m) (Fin n) ℂ) : matVec D 0 = 0 := by
  ext i; simp [matVec]

@[simp] theorem matVec_add (D : Matrix (Fin m) (Fin n) ℂ) (u₁ u₂ : EuclideanSpace ℂ (Fin n)) :
    matVec D (u₁ + u₂) = matVec D u₁ + matVec D u₂ := by ext i; simp [matVec, mulVec_add]

@[simp] theorem matVec_neg (D : Matrix (Fin m) (Fin n) ℂ) (u : EuclideanSpace ℂ (Fin n)) :
    matVec D (-u) = -matVec D u := by ext i; simp [matVec, mulVec_neg]

@[simp] theorem matVec_sub (D : Matrix (Fin m) (Fin n) ℂ) (u₁ u₂ : EuclideanSpace ℂ (Fin n)) :
    matVec D (u₁ - u₂) = matVec D u₁ - matVec D u₂ := by ext i; simp [matVec, mulVec_sub]

@[simp] theorem matVec_smul_complex (D : Matrix (Fin m) (Fin n) ℂ) (c : ℂ)
    (u : EuclideanSpace ℂ (Fin n)) : matVec D (c • u) = c • matVec D u := by
  ext i; simp [matVec, mulVec_smul]

@[simp] theorem matVec_smul (D : Matrix (Fin m) (Fin n) ℂ) (c : ℝ)
    (u : EuclideanSpace ℂ (Fin n)) : matVec D (c • u) = c • matVec D u := by
  change matVec D ((c : ℂ) • u) = (c : ℂ) • matVec D u; exact matVec_smul_complex D (c : ℂ) u

@[simp] theorem matAdjVec_zero (D : Matrix (Fin m) (Fin n) ℂ) : matAdjVec D 0 = 0 :=
  matVec_zero Dᴴ

@[simp] theorem matAdjVec_add (D : Matrix (Fin m) (Fin n) ℂ)
    (lam₁ lam₂ : EuclideanSpace ℂ (Fin m)) :
    matAdjVec D (lam₁ + lam₂) = matAdjVec D lam₁ + matAdjVec D lam₂ := matVec_add Dᴴ lam₁ lam₂

@[simp] theorem matAdjVec_neg (D : Matrix (Fin m) (Fin n) ℂ) (lam : EuclideanSpace ℂ (Fin m)) :
    matAdjVec D (-lam) = -matAdjVec D lam := matVec_neg Dᴴ lam

@[simp] theorem matAdjVec_sub (D : Matrix (Fin m) (Fin n) ℂ)
    (lam₁ lam₂ : EuclideanSpace ℂ (Fin m)) :
    matAdjVec D (lam₁ - lam₂) = matAdjVec D lam₁ - matAdjVec D lam₂ := matVec_sub Dᴴ lam₁ lam₂

@[simp] theorem matAdjVec_smul_complex (D : Matrix (Fin m) (Fin n) ℂ) (c : ℂ)
    (lam : EuclideanSpace ℂ (Fin m)) : matAdjVec D (c • lam) = c • matAdjVec D lam :=
  matVec_smul_complex Dᴴ c lam

@[simp] theorem matAdjVec_smul (D : Matrix (Fin m) (Fin n) ℂ) (c : ℝ)
    (lam : EuclideanSpace ℂ (Fin m)) : matAdjVec D (c • lam) = c • matAdjVec D lam :=
  matVec_smul Dᴴ c lam

@[simp] theorem matVec_one (u : EuclideanSpace ℂ (Fin m)) :
    matVec (1 : Matrix (Fin m) (Fin m) ℂ) u = u := by ext i; simp [matVec]

@[simp] theorem matVec_mul {k : ℕ} (A : Matrix (Fin k) (Fin m) ℂ) (B : Matrix (Fin m) (Fin n) ℂ)
    (u : EuclideanSpace ℂ (Fin n)) : matVec (A * B) u = matVec A (matVec B u) := by
  ext i; simp [matVec, mulVec_mulVec]

@[simp] theorem matVec_add_mat (A B : Matrix (Fin m) (Fin n) ℂ) (u : EuclideanSpace ℂ (Fin n)) :
    matVec (A + B) u = matVec A u + matVec B u := by ext i; simp [matVec, add_mulVec]

@[simp] theorem matVec_smul_mat (c : ℂ) (A : Matrix (Fin m) (Fin n) ℂ)
    (u : EuclideanSpace ℂ (Fin n)) : matVec (c • A) u = c • matVec A u := by
  ext i; simp [matVec, smul_mulVec]

/-- Complex inner-product adjoint identity
$\langle \mathbf{D}\mathbf{u}, \boldsymbol{\lambda}\rangle_{\mathbb{C}} =
\langle \mathbf{u}, \mathbf{D}^\dagger\boldsymbol{\lambda}\rangle_{\mathbb{C}}$. -/
theorem inner_matVec_complex (D : Matrix (Fin m) (Fin n) ℂ)
    (u : EuclideanSpace ℂ (Fin n)) (lam : EuclideanSpace ℂ (Fin m)) :
    ⟪matVec D u, lam⟫_ℂ = ⟪u, matAdjVec D lam⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [matVec_ofLp, matAdjVec_ofLp, star_mulVec]
  rw [dotProduct_comm, ← dotProduct_mulVec, dotProduct_comm]

private theorem real_inner_eq_re_complex_inner {ι : Type*} [Fintype ι]
    (x y : EuclideanSpace ℂ ι) : ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  simp [PiLp.inner_apply, Complex.inner]

/-- Real inner-product adjoint identity
$\langle \mathbf{D}\mathbf{u}, \boldsymbol{\lambda}\rangle_{\mathbb{R}} =
\langle \mathbf{u}, \mathbf{D}^\dagger\boldsymbol{\lambda}\rangle_{\mathbb{R}}$. -/
theorem inner_matVec_real (D : Matrix (Fin m) (Fin n) ℂ)
    (u : EuclideanSpace ℂ (Fin n)) (lam : EuclideanSpace ℂ (Fin m)) :
    ⟪matVec D u, lam⟫_ℝ = ⟪u, matAdjVec D lam⟫_ℝ := by
  rw [real_inner_eq_re_complex_inner, real_inner_eq_re_complex_inner, inner_matVec_complex]

/-- Symmetric real inner-product adjoint identity
$\langle \boldsymbol{\lambda}, \mathbf{D}\mathbf{u}\rangle_{\mathbb{R}} =
\langle \mathbf{D}^\dagger\boldsymbol{\lambda}, \mathbf{u}\rangle_{\mathbb{R}}$. -/
theorem inner_matVec_real_right (D : Matrix (Fin m) (Fin n) ℂ)
    (lam : EuclideanSpace ℂ (Fin m)) (u : EuclideanSpace ℂ (Fin n)) :
    ⟪lam, matVec D u⟫_ℝ = ⟪matAdjVec D lam, u⟫_ℝ := by
  rw [real_inner_comm, inner_matVec_real, real_inner_comm]

/-- The BAL regularized normal matrix
$\mathbf{D}\mathbf{D}^\dagger + \theta^2 \mathbf{I}_m \in \mathbb{C}^{m\times m}$. -/
noncomputable def balNormalMat (D : Matrix (Fin m) (Fin n) ℂ) (θ : ℝ) :
    Matrix (Fin m) (Fin m) ℂ :=
  D * Dᴴ + ((θ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)

theorem balNormalMat_def (D : Matrix (Fin m) (Fin n) ℂ) (θ : ℝ) :
    balNormalMat D θ = D * Dᴴ + ((θ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := rfl

@[simp, grind =] theorem balNormalMat_apply (D : Matrix (Fin m) (Fin n) ℂ) (θ : ℝ) (i j : Fin m) :
    balNormalMat D θ i j =
      (D * Dᴴ) i j + ((θ ^ 2 : ℝ) : ℂ) * (1 : Matrix (Fin m) (Fin m) ℂ) i j := by
  simp [balNormalMat]

/-- Action of the BAL regularized normal matrix on a dual vector $\boldsymbol{\lambda}$. -/
theorem matVec_balNormalMat (D : Matrix (Fin m) (Fin n) ℂ) (θ : ℝ)
    (lam : EuclideanSpace ℂ (Fin m)) :
    matVec (balNormalMat D θ) lam = matVec D (matAdjVec D lam) + (θ ^ 2 : ℝ) • lam := by
  change matVec (D * Dᴴ + ((θ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) lam =
    matVec D (matVec Dᴴ lam) + ((θ ^ 2 : ℝ) : ℂ) • lam
  rw [matVec_add_mat, matVec_mul, matVec_smul_mat, matVec_one]

/-- The BAL regularized normal matrix $\mathbf{D}\mathbf{D}^\dagger + \theta^2 \mathbf{I}$ is
Hermitian for every $\theta \in \mathbb{R}$. -/
theorem isHermitian_balNormalMat (D : Matrix (Fin m) (Fin n) ℂ) (θ : ℝ) :
    (balNormalMat D θ).IsHermitian := by
  unfold balNormalMat
  refine (isHermitian_mul_conjTranspose_self D).add ?_
  have hθ : (0 : ℂ) ≤ ((θ ^ 2 : ℝ) : ℂ) := by exact_mod_cast sq_nonneg θ
  exact IsSelfAdjoint.smul (.of_nonneg hθ) isHermitian_one

/-- The BAL regularized normal matrix $\mathbf{D}\mathbf{D}^\dagger + \theta^2 \mathbf{I}$ is
positive semidefinite for every $\theta \in \mathbb{R}$. -/
theorem posSemidef_balNormalMat (D : Matrix (Fin m) (Fin n) ℂ) (θ : ℝ) :
    (balNormalMat D θ).PosSemidef := by
  unfold balNormalMat
  have hθ : (0 : ℂ) ≤ ((θ ^ 2 : ℝ) : ℂ) := by exact_mod_cast sq_nonneg θ
  exact (posSemidef_self_mul_conjTranspose D).add (PosSemidef.one.smul hθ)

/-- For $\theta \neq 0$, the BAL regularized normal matrix
$\mathbf{D}\mathbf{D}^\dagger + \theta^2 \mathbf{I}$ is strictly positive definite. -/
theorem posDef_balNormalMat (D : Matrix (Fin m) (Fin n) ℂ) {θ : ℝ} (hθ : θ ≠ 0) :
    (balNormalMat D θ).PosDef := by
  unfold balNormalMat
  have hθ_pos : (0 : ℂ) < ((θ ^ 2 : ℝ) : ℂ) := by exact_mod_cast sq_pos_of_ne_zero hθ
  exact PosDef.posSemidef_add (posSemidef_self_mul_conjTranspose D) (PosDef.one.smul hθ_pos)

/-- Exact real quadratic form identity for the BAL regularized normal operator:
$\langle \boldsymbol{\lambda}, (\mathbf{D}\mathbf{D}^\dagger + \theta^2\mathbf{I})
\boldsymbol{\lambda}\rangle_{\mathbb{R}} =
\|\mathbf{D}^\dagger\boldsymbol{\lambda}\|^2 + \theta^2\|\boldsymbol{\lambda}\|^2$. -/
theorem inner_balNormalMat_self_real (D : Matrix (Fin m) (Fin n) ℂ) (θ : ℝ)
    (lam : EuclideanSpace ℂ (Fin m)) :
    ⟪lam, matVec (balNormalMat D θ) lam⟫_ℝ = ‖matAdjVec D lam‖ ^ 2 + θ ^ 2 * ‖lam‖ ^ 2 := by
  rw [matVec_balNormalMat, inner_add_right, inner_matVec_real_right, inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Coercivity of the BAL regularized normal operator:
$\theta^2 \|\boldsymbol{\lambda}\|^2 \le
\langle \boldsymbol{\lambda}, (\mathbf{D}\mathbf{D}^\dagger + \theta^2\mathbf{I})
\boldsymbol{\lambda}\rangle_{\mathbb{R}}$. -/
theorem coercive_balNormalMat (D : Matrix (Fin m) (Fin n) ℂ) (θ : ℝ)
    (lam : EuclideanSpace ℂ (Fin m)) :
    θ ^ 2 * ‖lam‖ ^ 2 ≤ ⟪lam, matVec (balNormalMat D θ) lam⟫_ℝ := by
  rw [inner_balNormalMat_self_real]; linarith [sq_nonneg ‖matAdjVec D lam‖]

/-- For $\theta \neq 0$, the BAL regularized normal matrix is invertible as a matrix unit. -/
theorem isUnit_balNormalMat (D : Matrix (Fin m) (Fin n) ℂ) {θ : ℝ} (hθ : θ ≠ 0) :
    IsUnit (balNormalMat D θ) := (posDef_balNormalMat D hθ).isUnit

/-- For $\theta \neq 0$, the determinant of the BAL regularized normal matrix is a unit. -/
theorem isUnit_det_balNormalMat (D : Matrix (Fin m) (Fin n) ℂ) {θ : ℝ} (hθ : θ ≠ 0) :
    IsUnit (balNormalMat D θ).det := (isUnit_iff_isUnit_det _).mp (isUnit_balNormalMat D hθ)

/-- Right inverse identity $(\mathbf{D}\mathbf{D}^\dagger + \theta^2\mathbf{I})
(\mathbf{D}\mathbf{D}^\dagger + \theta^2\mathbf{I})^{-1} = \mathbf{I}$ for $\theta \neq 0$. -/
theorem balNormalMat_mul_inv (D : Matrix (Fin m) (Fin n) ℂ) {θ : ℝ} (hθ : θ ≠ 0) :
    balNormalMat D θ * (balNormalMat D θ)⁻¹ = 1 :=
  mul_nonsing_inv _ (isUnit_det_balNormalMat D hθ)

/-- Left inverse identity $(\mathbf{D}\mathbf{D}^\dagger + \theta^2\mathbf{I})^{-1}
(\mathbf{D}\mathbf{D}^\dagger + \theta^2\mathbf{I}) = \mathbf{I}$ for $\theta \neq 0$. -/
theorem inv_mul_balNormalMat (D : Matrix (Fin m) (Fin n) ℂ) {θ : ℝ} (hθ : θ ≠ 0) :
    (balNormalMat D θ)⁻¹ * balNormalMat D θ = 1 :=
  nonsing_inv_mul _ (isUnit_det_balNormalMat D hθ)

/-- Solution operator $(\mathbf{D}\mathbf{D}^\dagger + \theta^2\mathbf{I})^{-1}\mathbf{p}$ for the
BAL dual linear system. -/
noncomputable def balNormalSolve (D : Matrix (Fin m) (Fin n) ℂ) (θ : ℝ)
    (p : EuclideanSpace ℂ (Fin m)) : EuclideanSpace ℂ (Fin m) :=
  matVec (balNormalMat D θ)⁻¹ p

theorem balNormalSolve_def (D : Matrix (Fin m) (Fin n) ℂ) (θ : ℝ)
    (p : EuclideanSpace ℂ (Fin m)) : balNormalSolve D θ p = matVec (balNormalMat D θ)⁻¹ p := rfl

@[simp] theorem balNormalSolve_zero (D : Matrix (Fin m) (Fin n) ℂ) (θ : ℝ) :
    balNormalSolve D θ 0 = 0 := matVec_zero _

@[simp] theorem balNormalSolve_add (D : Matrix (Fin m) (Fin n) ℂ) (θ : ℝ)
    (p₁ p₂ : EuclideanSpace ℂ (Fin m)) :
    balNormalSolve D θ (p₁ + p₂) = balNormalSolve D θ p₁ + balNormalSolve D θ p₂ :=
  matVec_add _ p₁ p₂

@[simp] theorem balNormalSolve_sub (D : Matrix (Fin m) (Fin n) ℂ) (θ : ℝ)
    (p₁ p₂ : EuclideanSpace ℂ (Fin m)) :
    balNormalSolve D θ (p₁ - p₂) = balNormalSolve D θ p₁ - balNormalSolve D θ p₂ :=
  matVec_sub _ p₁ p₂

@[simp] theorem balNormalSolve_smul (D : Matrix (Fin m) (Fin n) ℂ) (θ : ℝ) (c : ℝ)
    (p : EuclideanSpace ℂ (Fin m)) : balNormalSolve D θ (c • p) = c • balNormalSolve D θ p :=
  matVec_smul _ c p

@[simp] theorem matVec_balNormalMat_balNormalSolve (D : Matrix (Fin m) (Fin n) ℂ) {θ : ℝ}
    (hθ : θ ≠ 0) (p : EuclideanSpace ℂ (Fin m)) :
    matVec (balNormalMat D θ) (balNormalSolve D θ p) = p := by
  rw [balNormalSolve, ← matVec_mul, balNormalMat_mul_inv D hθ, matVec_one]

@[simp] theorem balNormalSolve_matVec_balNormalMat (D : Matrix (Fin m) (Fin n) ℂ) {θ : ℝ}
    (hθ : θ ≠ 0) (d : EuclideanSpace ℂ (Fin m)) :
    balNormalSolve D θ (matVec (balNormalMat D θ) d) = d := by
  rw [balNormalSolve, ← matVec_mul, inv_mul_balNormalMat D hθ, matVec_one]

/-- Unique solvability equivalence for the BAL dual linear system: for $\theta \neq 0$,
$(\mathbf{D}\mathbf{D}^\dagger + \theta^2\mathbf{I})\mathbf{d} = \mathbf{p}$ if and only if
$\mathbf{d} = (\mathbf{D}\mathbf{D}^\dagger + \theta^2\mathbf{I})^{-1}\mathbf{p}$. -/
theorem matVec_balNormalMat_eq_iff (D : Matrix (Fin m) (Fin n) ℂ) {θ : ℝ} (hθ : θ ≠ 0)
    (d p : EuclideanSpace ℂ (Fin m)) :
    matVec (balNormalMat D θ) d = p ↔ d = balNormalSolve D θ p := by
  refine ⟨fun h ↦ by rw [← h, balNormalSolve_matVec_balNormalMat D hθ], ?_⟩
  rintro rfl; exact matVec_balNormalMat_balNormalSolve D hθ p

/-! ### Section 2: Linear-Equality Constrained Convex Program, Proximal Mapping, and KKT -/

/-- Feasible set $\{\mathbf{u} \in \mathbb{C}^n \mid \mathbf{D}\mathbf{u} = \mathbf{b}\}$ of the
linear-equality constrained convex program. -/
def linearEqFeasibleSet (D : Matrix (Fin m) (Fin n) ℂ) (b : EuclideanSpace ℂ (Fin m)) :
    Set (EuclideanSpace ℂ (Fin n)) := {u | matVec D u = b}

theorem linearEqFeasibleSet_def (D : Matrix (Fin m) (Fin n) ℂ) (b : EuclideanSpace ℂ (Fin m)) :
    linearEqFeasibleSet D b = {u | matVec D u = b} := rfl

@[simp, grind =] theorem mem_linearEqFeasibleSet_iff (D : Matrix (Fin m) (Fin n) ℂ)
    (b : EuclideanSpace ℂ (Fin m)) (u : EuclideanSpace ℂ (Fin n)) :
    u ∈ linearEqFeasibleSet D b ↔ matVec D u = b := Iff.rfl

/-- Primal optimality predicate for the linear-equality constrained problem
$\min_{\mathbf{u} \in \mathbb{C}^n} f(\mathbf{u})$ s.t. $\mathbf{D}\mathbf{u} = \mathbf{b}$. -/
def IsLinearEqOptimal (f : EuclideanSpace ℂ (Fin n) → EReal)
    (D : Matrix (Fin m) (Fin n) ℂ) (b : EuclideanSpace ℂ (Fin m))
    (uStar : EuclideanSpace ℂ (Fin n)) : Prop :=
  matVec D uStar = b ∧ f uStar ≠ ⊥ ∧ f uStar ≠ ⊤ ∧ ∀ u, matVec D u = b → f uStar ≤ f u

theorem isLinearEqOptimal_def (f : EuclideanSpace ℂ (Fin n) → EReal)
    (D : Matrix (Fin m) (Fin n) ℂ) (b : EuclideanSpace ℂ (Fin m))
    (uStar : EuclideanSpace ℂ (Fin n)) :
    IsLinearEqOptimal f D b uStar ↔
      matVec D uStar = b ∧ f uStar ≠ ⊥ ∧ f uStar ≠ ⊤ ∧ ∀ u, matVec D u = b → f uStar ≤ f u :=
  Iff.rfl

theorem IsLinearEqOptimal.feasible {f : EuclideanSpace ℂ (Fin n) → EReal}
    {D : Matrix (Fin m) (Fin n) ℂ} {b : EuclideanSpace ℂ (Fin m)}
    {uStar : EuclideanSpace ℂ (Fin n)} (h : IsLinearEqOptimal f D b uStar) :
    matVec D uStar = b := h.1

theorem IsLinearEqOptimal.mem_feasibleSet {f : EuclideanSpace ℂ (Fin n) → EReal}
    {D : Matrix (Fin m) (Fin n) ℂ} {b : EuclideanSpace ℂ (Fin m)}
    {uStar : EuclideanSpace ℂ (Fin n)} (h : IsLinearEqOptimal f D b uStar) :
    uStar ∈ linearEqFeasibleSet D b := h.1

theorem IsLinearEqOptimal.ne_bot {f : EuclideanSpace ℂ (Fin n) → EReal}
    {D : Matrix (Fin m) (Fin n) ℂ} {b : EuclideanSpace ℂ (Fin m)}
    {uStar : EuclideanSpace ℂ (Fin n)} (h : IsLinearEqOptimal f D b uStar) : f uStar ≠ ⊥ := h.2.1

theorem IsLinearEqOptimal.ne_top {f : EuclideanSpace ℂ (Fin n) → EReal}
    {D : Matrix (Fin m) (Fin n) ℂ} {b : EuclideanSpace ℂ (Fin m)}
    {uStar : EuclideanSpace ℂ (Fin n)} (h : IsLinearEqOptimal f D b uStar) : f uStar ≠ ⊤ := h.2.2.1

theorem IsLinearEqOptimal.le_of_feasible {f : EuclideanSpace ℂ (Fin n) → EReal}
    {D : Matrix (Fin m) (Fin n) ℂ} {b : EuclideanSpace ℂ (Fin m)}
    {uStar u : EuclideanSpace ℂ (Fin n)} (h : IsLinearEqOptimal f D b uStar)
    (hu : matVec D u = b) : f uStar ≤ f u := h.2.2.2 u hu

private theorem erealSubdiff_apply_ne_bot {f : EuclideanSpace ℂ (Fin n) → EReal}
    {u g : EuclideanSpace ℂ (Fin n)} (h : g ∈ Optimization.erealSubdifferential f u)
    (w : EuclideanSpace ℂ (Fin n)) : f w ≠ ⊥ := by
  rw [Optimization.erealSubdifferential_def] at h
  exact TauCeti.apply_ne_bot_of_mem_subdifferential _ h w

private theorem erealSubdiff_toReal_add_le {f : EuclideanSpace ℂ (Fin n) → EReal}
    {u g w : EuclideanSpace ℂ (Fin n)} (h : g ∈ Optimization.erealSubdifferential f u)
    (hw_top : f w ≠ ⊤) : (f u).toReal + ⟪g, w - u⟫_ℝ ≤ (f w).toReal := by
  rw [Optimization.erealSubdifferential_def] at h
  have hle := TauCeti.toReal_add_le_toReal_of_mem_subdifferential _ h hw_top
  simp only [innerₗ_apply_apply] at hle; rwa [real_inner_comm] at hle

/-- Fundamental monotonicity of `Optimization.erealSubdifferential`:
if $\mathbf{g}_1 \in \partial f(\mathbf{u}_1)$ and $\mathbf{g}_2 \in \partial f(\mathbf{u}_2)$,
then
$0 \le \langle \mathbf{g}_1 - \mathbf{g}_2, \mathbf{u}_1 - \mathbf{u}_2\rangle_{\mathbb{R}}$. -/
theorem erealSubdifferential_monotonicity {f : EuclideanSpace ℂ (Fin n) → EReal}
    {u₁ u₂ g₁ g₂ : EuclideanSpace ℂ (Fin n)}
    (h₁ : g₁ ∈ Optimization.erealSubdifferential f u₁)
    (h₂ : g₂ ∈ Optimization.erealSubdifferential f u₂) :
    0 ≤ ⟪g₁ - g₂, u₁ - u₂⟫_ℝ := by
  rw [Optimization.erealSubdifferential_def] at h₁ h₂
  have h := TauCeti.apply_le_apply_of_mem_subdifferential _ h₂ h₁
  simp only [innerₗ_apply_apply] at h
  rw [inner_sub_left, real_inner_comm (u₁ - u₂) g₁, real_inner_comm (u₁ - u₂) g₂]; linarith

/-- KKT optimality pair $(\mathbf{u}^*, \boldsymbol{\lambda}^*)$ for
$\min_{\mathbf{u}} f(\mathbf{u})$ s.t. $\mathbf{D}\mathbf{u} = \mathbf{b}$:
$\mathbf{D}\mathbf{u}^* = \mathbf{b}$ and
$-\mathbf{D}^\dagger\boldsymbol{\lambda}^* \in \partial f(\mathbf{u}^*)$. -/
def IsKKTPair (f : EuclideanSpace ℂ (Fin n) → EReal)
    (D : Matrix (Fin m) (Fin n) ℂ) (b : EuclideanSpace ℂ (Fin m))
    (uStar : EuclideanSpace ℂ (Fin n)) (lamStar : EuclideanSpace ℂ (Fin m)) : Prop :=
  matVec D uStar = b ∧ (-matAdjVec D lamStar) ∈ Optimization.erealSubdifferential f uStar

theorem isKKTPair_def (f : EuclideanSpace ℂ (Fin n) → EReal)
    (D : Matrix (Fin m) (Fin n) ℂ) (b : EuclideanSpace ℂ (Fin m))
    (uStar : EuclideanSpace ℂ (Fin n)) (lamStar : EuclideanSpace ℂ (Fin m)) :
    IsKKTPair f D b uStar lamStar ↔
      matVec D uStar = b ∧ (-matAdjVec D lamStar) ∈ Optimization.erealSubdifferential f uStar :=
  Iff.rfl

theorem IsKKTPair.feasible {f : EuclideanSpace ℂ (Fin n) → EReal}
    {D : Matrix (Fin m) (Fin n) ℂ} {b : EuclideanSpace ℂ (Fin m)}
    {uStar : EuclideanSpace ℂ (Fin n)} {lamStar : EuclideanSpace ℂ (Fin m)}
    (h : IsKKTPair f D b uStar lamStar) : matVec D uStar = b := h.1

theorem IsKKTPair.subdiff {f : EuclideanSpace ℂ (Fin n) → EReal}
    {D : Matrix (Fin m) (Fin n) ℂ} {b : EuclideanSpace ℂ (Fin m)}
    {uStar : EuclideanSpace ℂ (Fin n)} {lamStar : EuclideanSpace ℂ (Fin m)}
    (h : IsKKTPair f D b uStar lamStar) :
    (-matAdjVec D lamStar) ∈ Optimization.erealSubdifferential f uStar := h.2

/-- Every KKT pair $(\mathbf{u}^*, \boldsymbol{\lambda}^*)$ yields an optimal solution
$\mathbf{u}^*$ to the linear-equality constrained convex program. -/
theorem IsKKTPair.isLinearEqOptimal {f : EuclideanSpace ℂ (Fin n) → EReal}
    {D : Matrix (Fin m) (Fin n) ℂ} {b : EuclideanSpace ℂ (Fin m)}
    {uStar : EuclideanSpace ℂ (Fin n)} {lamStar : EuclideanSpace ℂ (Fin m)}
    (h : IsKKTPair f D b uStar lamStar) : IsLinearEqOptimal f D b uStar := by
  rcases Optimization.mem_erealSubdifferential_iff.mp h.2 with ⟨hbot, htop, hle⟩
  refine ⟨h.1, hbot, htop, fun u hu ↦ ?_⟩
  have hinner : ⟪-matAdjVec D lamStar, u - uStar⟫_ℝ = 0 := by
    rw [inner_neg_left, ← inner_matVec_real_right, matVec_sub, hu, h.1, sub_self,
      inner_zero_right, neg_zero]
  simpa [hinner] using hle u

/-- Proximal objective
$\mathbf{w} \mapsto f(\mathbf{w}) + \frac{1}{2\tau}\|\mathbf{w} - \mathbf{v}\|^2$
associated with $\mathrm{prox}_{\tau f}(\mathbf{v})$. -/
noncomputable def proximalObjective (f : EuclideanSpace ℂ (Fin n) → EReal)
    (τ : ℝ) (v w : EuclideanSpace ℂ (Fin n)) : EReal :=
  f w + (((1 / (2 * τ)) * ‖w - v‖ ^ 2 : ℝ) : EReal)

theorem proximalObjective_def (f : EuclideanSpace ℂ (Fin n) → EReal)
    (τ : ℝ) (v w : EuclideanSpace ℂ (Fin n)) :
    proximalObjective f τ v w = f w + (((1 / (2 * τ)) * ‖w - v‖ ^ 2 : ℝ) : EReal) := rfl

/-- Proximal point relation $\mathbf{u} = \mathrm{prox}_{\tau f}(\mathbf{v})$ defined via
first-order subdifferential optimality
$\tau^{-1}(\mathbf{v} - \mathbf{u}) \in \partial f(\mathbf{u})$. -/
def IsProxPoint (f : EuclideanSpace ℂ (Fin n) → EReal)
    (τ : ℝ) (v u : EuclideanSpace ℂ (Fin n)) : Prop :=
  ((τ⁻¹ : ℝ) • (v - u)) ∈ Optimization.erealSubdifferential f u

theorem isProxPoint_def (f : EuclideanSpace ℂ (Fin n) → EReal)
    (τ : ℝ) (v u : EuclideanSpace ℂ (Fin n)) :
    IsProxPoint f τ v u ↔ ((τ⁻¹ : ℝ) • (v - u)) ∈ Optimization.erealSubdifferential f u := Iff.rfl

/-- Equivalence between `IsProxPoint` and membership in the canonical Moreau-Yosida resolvent
`TauCeti.moreauYosidaResolvent` for any proper convex $f$ and $\tau > 0$. -/
theorem isProxPoint_iff_mem_moreauYosidaResolvent {f : EuclideanSpace ℂ (Fin n) → EReal}
    (hf : TauCeti.IsProper f)
    (hconv : Convex ℝ {p : EuclideanSpace ℂ (Fin n) × ℝ | f p.1 ≤ p.2})
    {τ : ℝ} (hτ : 0 < τ) (v u : EuclideanSpace ℂ (Fin n)) :
    IsProxPoint f τ v u ↔ u ∈ TauCeti.moreauYosidaResolvent f (⟨τ, hτ.le⟩ : NNReal) v := by
  have hτNN : (0 : NNReal) < ⟨τ, hτ.le⟩ := hτ
  rw [TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hf hconv hτNN,
    isProxPoint_def, Optimization.erealSubdifferential_def]
  rfl

/-- Equivalence between `IsProxPoint` and the paper's variational `argmin` definition
$\mathbf{u} \in \arg\min_{\mathbf{w} \in \mathbb{C}^n}
\{f(\mathbf{w}) + \frac{1}{2\tau}\|\mathbf{w} - \mathbf{v}\|^2\}$
for any proper convex $f$ and $\tau > 0$. -/
theorem isProxPoint_iff_isMin_proximalObjective {f : EuclideanSpace ℂ (Fin n) → EReal}
    (hf : TauCeti.IsProper f)
    (hconv : Convex ℝ {p : EuclideanSpace ℂ (Fin n) × ℝ | f p.1 ≤ p.2})
    {τ : ℝ} (hτ : 0 < τ) (v u : EuclideanSpace ℂ (Fin n)) :
    IsProxPoint f τ v u ↔ ∀ w, proximalObjective f τ v u ≤ proximalObjective f τ v w := by
  let τNN : NNReal := ⟨τ, hτ.le⟩
  have hτNN : (0 : NNReal) < τNN := hτ
  have hobj : ∀ w : EuclideanSpace ℂ (Fin n),
      f w + ((edist v w ^ 2 / (2 * (τNN : ENNReal)) : ENNReal) : EReal) =
        proximalObjective f τ v w := by
    intro w
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτNN v w, proximalObjective_def,
      dist_eq_norm, norm_sub_rev]
    congr 2
    change ‖w - v‖ ^ 2 / (2 * τ) = (1 / (2 * τ)) * ‖w - v‖ ^ 2
    ring
  rw [isProxPoint_iff_mem_moreauYosidaResolvent hf hconv hτ v u]
  change u ∈ TauCeti.moreauYosidaResolvent f τNN v ↔ _
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn]
  simp only [isMinOn_univ_iff, hobj]

/-- Existence and uniqueness of the proximal point $\mathrm{prox}_{\tau f}(\mathbf{v})$ for any
proper closed convex function $f : \mathbb{C}^n \to \mathbb{R} \cup \{\pm\infty\}$ and
$\tau > 0$. -/
theorem existsUnique_isProxPoint {f : EuclideanSpace ℂ (Fin n) → EReal}
    (hf : TauCeti.IsProper f)
    (hconv : Convex ℝ {p : EuclideanSpace ℂ (Fin n) × ℝ | f p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous f) {τ : ℝ} (hτ : 0 < τ)
    (v : EuclideanSpace ℂ (Fin n)) :
    ∃! u : EuclideanSpace ℂ (Fin n), IsProxPoint f τ v u := by
  have hτNN : (0 : NNReal) < ⟨τ, hτ.le⟩ := hτ
  simpa only [isProxPoint_iff_mem_moreauYosidaResolvent hf hconv hτ v] using
    TauCeti.existsUnique_mem_moreauYosidaResolvent hf hconv hlsc hτNN v

/-- For any proper closed convex $f$ and $\tau > 0$, `TauCeti.proximalMap` satisfies
`IsProxPoint`. -/
theorem isProxPoint_proximalMap {f : EuclideanSpace ℂ (Fin n) → EReal}
    (hf : TauCeti.IsProper f)
    (hconv : Convex ℝ {p : EuclideanSpace ℂ (Fin n) × ℝ | f p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous f) {τ : ℝ} (hτ : 0 < τ)
    (v : EuclideanSpace ℂ (Fin n)) :
    IsProxPoint f τ v (TauCeti.proximalMap f (⟨τ, hτ.le⟩ : NNReal) v) := by
  have hτNN : (0 : NNReal) < ⟨τ, hτ.le⟩ := hτ
  exact (isProxPoint_iff_mem_moreauYosidaResolvent hf hconv hτ v _).mpr
    (TauCeti.proximalMap_mem_moreauYosidaResolvent hf hconv hlsc hτNN v)

/-- Characterization of `IsProxPoint` as equality with the canonical `TauCeti.proximalMap`
for any proper closed convex $f$ and $\tau > 0$. -/
theorem isProxPoint_iff_eq_proximalMap {f : EuclideanSpace ℂ (Fin n) → EReal}
    (hf : TauCeti.IsProper f)
    (hconv : Convex ℝ {p : EuclideanSpace ℂ (Fin n) × ℝ | f p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous f) {τ : ℝ} (hτ : 0 < τ)
    (v u : EuclideanSpace ℂ (Fin n)) :
    IsProxPoint f τ v u ↔ u = TauCeti.proximalMap f (⟨τ, hτ.le⟩ : NNReal) v := by
  have hτNN : (0 : NNReal) < ⟨τ, hτ.le⟩ := hτ
  rw [isProxPoint_iff_mem_moreauYosidaResolvent hf hconv hτ v u]
  exact (TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hf hconv hlsc hτNN).symm

private theorem norm_sub_sq_three_point (v u w : EuclideanSpace ℂ (Fin n)) :
    ‖u - v‖ ^ 2 + ‖w - u‖ ^ 2 = ‖w - v‖ ^ 2 + 2 * ⟪v - u, w - u⟫_ℝ := by
  have hwv : w - v = (w - u) - (v - u) := by abel
  have huv : ‖v - u‖ = ‖u - v‖ := norm_sub_rev v u
  rw [hwv, norm_sub_sq_real (w - u) (v - u), huv, real_inner_comm (w - u) (v - u)]
  ring

private theorem scaled_norm_sub_sq_three_point {τ : ℝ} (hτ : τ ≠ 0)
    (v u w : EuclideanSpace ℂ (Fin n)) :
    (1 / (2 * τ)) * ‖u - v‖ ^ 2 + (1 / (2 * τ)) * ‖w - u‖ ^ 2 =
      (1 / (2 * τ)) * ‖w - v‖ ^ 2 + ⟪(τ⁻¹ : ℝ) • (v - u), w - u⟫_ℝ := by
  rw [real_inner_smul_left]
  have h3 := norm_sub_sq_three_point v u w
  calc
    (1 / (2 * τ)) * ‖u - v‖ ^ 2 + (1 / (2 * τ)) * ‖w - u‖ ^ 2
      = (1 / (2 * τ)) * (‖u - v‖ ^ 2 + ‖w - u‖ ^ 2) := by ring
    _ = (1 / (2 * τ)) * (‖w - v‖ ^ 2 + 2 * ⟪v - u, w - u⟫_ℝ) := by rw [h3]
    _ = (1 / (2 * τ)) * ‖w - v‖ ^ 2 + τ⁻¹ * ⟪v - u, w - u⟫_ℝ := by field_simp [hτ]

/-- Strong quadratic descent inequality for a proximal point
$\mathbf{u} = \mathrm{prox}_{\tau f}(\mathbf{v})$:
$f(\mathbf{u}) + \frac{1}{2\tau}\|\mathbf{u} - \mathbf{v}\|^2 +
\frac{1}{2\tau}\|\mathbf{w} - \mathbf{u}\|^2
\le f(\mathbf{w}) + \frac{1}{2\tau}\|\mathbf{w} - \mathbf{v}\|^2$. -/
theorem IsProxPoint.proximalObjective_add_quad_le {f : EuclideanSpace ℂ (Fin n) → EReal}
    {τ : ℝ} {v u : EuclideanSpace ℂ (Fin n)} (h : IsProxPoint f τ v u) (hτ : τ ≠ 0)
    (w : EuclideanSpace ℂ (Fin n)) :
    proximalObjective f τ v u + (((1 / (2 * τ)) * ‖w - u‖ ^ 2 : ℝ) : EReal) ≤
      proximalObjective f τ v w := by
  unfold proximalObjective
  rcases Optimization.mem_erealSubdifferential_iff.mp h with ⟨hbot, htop, _⟩
  rcases eq_or_ne (f w) ⊤ with hw_top | hw_top
  · rw [hw_top, EReal.top_add_coe]; exact le_top
  have hw_bot : f w ≠ ⊥ := erealSubdiff_apply_ne_bot h w
  have hreal_ineq := erealSubdiff_toReal_add_le h hw_top
  rw [← EReal.coe_toReal htop hbot, ← EReal.coe_toReal hw_top hw_bot,
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith [scaled_norm_sub_sq_three_point hτ v u w]

/-- Every proximal point $\mathbf{u}$ satisfying `IsProxPoint f τ v u` for $\tau > 0$ globally
minimizes the proximal objective
$f(\mathbf{w}) + \frac{1}{2\tau}\|\mathbf{w} - \mathbf{v}\|^2$. -/
theorem isProxPoint_minimizes {f : EuclideanSpace ℂ (Fin n) → EReal}
    {τ : ℝ} {v u : EuclideanSpace ℂ (Fin n)} (h : IsProxPoint f τ v u) (hτ : 0 < τ)
    (w : EuclideanSpace ℂ (Fin n)) :
    f u + (((1 / (2 * τ)) * ‖u - v‖ ^ 2 : ℝ) : EReal) ≤
      f w + (((1 / (2 * τ)) * ‖w - v‖ ^ 2 : ℝ) : EReal) := by
  have hquad := h.proximalObjective_add_quad_le hτ.ne' w
  have hnonneg : (0 : EReal) ≤ (((1 / (2 * τ)) * ‖w - u‖ ^ 2 : ℝ) : EReal) := by
    exact_mod_cast mul_nonneg (by positivity) (sq_nonneg ‖w - u‖)
  calc
    f u + (((1 / (2 * τ)) * ‖u - v‖ ^ 2 : ℝ) : EReal)
      = proximalObjective f τ v u + 0 := by simp [proximalObjective]
    _ ≤ proximalObjective f τ v u + (((1 / (2 * τ)) * ‖w - u‖ ^ 2 : ℝ) : EReal) :=
        add_le_add_right hnonneg _
    _ ≤ proximalObjective f τ v w := hquad

theorem IsProxPoint.minimizes {f : EuclideanSpace ℂ (Fin n) → EReal}
    {τ : ℝ} {v u : EuclideanSpace ℂ (Fin n)} (h : IsProxPoint f τ v u) (hτ : 0 < τ)
    (w : EuclideanSpace ℂ (Fin n)) :
    f u + (((1 / (2 * τ)) * ‖u - v‖ ^ 2 : ℝ) : EReal) ≤
      f w + (((1 / (2 * τ)) * ‖w - v‖ ^ 2 : ℝ) : EReal) :=
  isProxPoint_minimizes h hτ w

/-- Firm nonexpansiveness of the proximal mapping: if
$\mathbf{u}_1 = \mathrm{prox}_{\tau f}(\mathbf{v}_1)$ and
$\mathbf{u}_2 = \mathrm{prox}_{\tau f}(\mathbf{v}_2)$ with $\tau > 0$, then
$\|\mathbf{u}_1 - \mathbf{u}_2\|^2 \le
\langle \mathbf{v}_1 - \mathbf{v}_2, \mathbf{u}_1 - \mathbf{u}_2\rangle_{\mathbb{R}}$. -/
theorem IsProxPoint.firmly_nonexpansive {f : EuclideanSpace ℂ (Fin n) → EReal}
    {τ : ℝ} {v₁ v₂ u₁ u₂ : EuclideanSpace ℂ (Fin n)}
    (h₁ : IsProxPoint f τ v₁ u₁) (h₂ : IsProxPoint f τ v₂ u₂) (hτ : 0 < τ) :
    ‖u₁ - u₂‖ ^ 2 ≤ ⟪v₁ - v₂, u₁ - u₂⟫_ℝ := by
  have hmono := erealSubdifferential_monotonicity h₁ h₂
  have hrew :
      (τ⁻¹ : ℝ) • (v₁ - u₁) - (τ⁻¹ : ℝ) • (v₂ - u₂) =
        (τ⁻¹ : ℝ) • ((v₁ - v₂) - (u₁ - u₂)) := by
    rw [← smul_sub]; congr 1; abel
  rw [hrew, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq] at hmono
  have hsub : 0 ≤ ⟪v₁ - v₂, u₁ - u₂⟫_ℝ - ‖u₁ - u₂‖ ^ 2 :=
    nonneg_of_mul_nonneg_right hmono (inv_pos.mpr hτ)
  linarith

/-- Nonexpansiveness of the proximal mapping:
$\|\mathbf{u}_1 - \mathbf{u}_2\| \le \|\mathbf{v}_1 - \mathbf{v}_2\|$. -/
theorem IsProxPoint.nonexpansive {f : EuclideanSpace ℂ (Fin n) → EReal}
    {τ : ℝ} {v₁ v₂ u₁ u₂ : EuclideanSpace ℂ (Fin n)}
    (h₁ : IsProxPoint f τ v₁ u₁) (h₂ : IsProxPoint f τ v₂ u₂) (hτ : 0 < τ) :
    ‖u₁ - u₂‖ ≤ ‖v₁ - v₂‖ := by
  have hfirm := h₁.firmly_nonexpansive h₂ hτ
  have hcs := real_inner_le_norm (v₁ - v₂) (u₁ - u₂)
  have hle : ‖u₁ - u₂‖ * ‖u₁ - u₂‖ ≤ ‖v₁ - v₂‖ * ‖u₁ - u₂‖ := by
    calc ‖u₁ - u₂‖ * ‖u₁ - u₂‖ = ‖u₁ - u₂‖ ^ 2 := (sq _).symm
      _ ≤ ⟪v₁ - v₂, u₁ - u₂⟫_ℝ := hfirm
      _ ≤ ‖v₁ - v₂‖ * ‖u₁ - u₂‖ := hcs
  rcases eq_or_lt_of_le (norm_nonneg (u₁ - u₂)) with hzero | hpos
  · rw [← hzero]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right hle hpos

/-- Uniqueness of the proximal point $\mathrm{prox}_{\tau f}(\mathbf{v})$ for $\tau > 0$. -/
theorem eq_of_isProxPoint {f : EuclideanSpace ℂ (Fin n) → EReal}
    {τ : ℝ} {v u₁ u₂ : EuclideanSpace ℂ (Fin n)}
    (h₁ : IsProxPoint f τ v u₁) (h₂ : IsProxPoint f τ v u₂) (hτ : 0 < τ) :
    u₁ = u₂ := by
  have hle := h₁.nonexpansive h₂ hτ
  rw [sub_self, norm_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-! ### Section 3: Classical Augmented Lagrangian and Balanced Augmented Lagrangian -/

/-- The Augmented Lagrangian function
$\mathcal{L}_\beta(\mathbf{u};\boldsymbol{\lambda}) =
f(\mathbf{u}) + \langle \mathbf{D}\mathbf{u} - \mathbf{b}, \boldsymbol{\lambda}\rangle_{\mathbb{R}}
+ \frac{\beta}{2}\|\mathbf{D}\mathbf{u} - \mathbf{b}\|^2$. -/
noncomputable def augLagrangian (f : EuclideanSpace ℂ (Fin n) → EReal)
    (D : Matrix (Fin m) (Fin n) ℂ) (b : EuclideanSpace ℂ (Fin m)) (β : ℝ)
    (u : EuclideanSpace ℂ (Fin n)) (lam : EuclideanSpace ℂ (Fin m)) : EReal :=
  f u + ((⟪matVec D u - b, lam⟫_ℝ + (β / 2) * ‖matVec D u - b‖ ^ 2 : ℝ) : EReal)

theorem augLagrangian_def (f : EuclideanSpace ℂ (Fin n) → EReal)
    (D : Matrix (Fin m) (Fin n) ℂ) (b : EuclideanSpace ℂ (Fin m)) (β : ℝ)
    (u : EuclideanSpace ℂ (Fin n)) (lam : EuclideanSpace ℂ (Fin m)) :
    augLagrangian f D b β u lam =
      f u + ((⟪matVec D u - b, lam⟫_ℝ + (β / 2) * ‖matVec D u - b‖ ^ 2 : ℝ) : EReal) := rfl

@[simp, grind =] theorem augLagrangian_of_feasible (f : EuclideanSpace ℂ (Fin n) → EReal)
    {D : Matrix (Fin m) (Fin n) ℂ} {b : EuclideanSpace ℂ (Fin m)} (β : ℝ)
    {u : EuclideanSpace ℂ (Fin n)} (hu : matVec D u = b) (lam : EuclideanSpace ℂ (Fin m)) :
    augLagrangian f D b β u lam = f u := by simp [augLagrangian, hu]

/-- Saddle-point predicate for the Augmented Lagrangian
$\mathcal{L}_\beta(\mathbf{u};\boldsymbol{\lambda})$ at $(\mathbf{u}^*, \boldsymbol{\lambda}^*)$:
$\mathcal{L}_\beta(\mathbf{u}^*;\boldsymbol{\lambda}) \le
\mathcal{L}_\beta(\mathbf{u}^*;\boldsymbol{\lambda}^*) \le
\mathcal{L}_\beta(\mathbf{u};\boldsymbol{\lambda}^*)$ for all $\mathbf{u}, \boldsymbol{\lambda}$. -/
def IsAugLagSaddle (f : EuclideanSpace ℂ (Fin n) → EReal)
    (D : Matrix (Fin m) (Fin n) ℂ) (b : EuclideanSpace ℂ (Fin m)) (β : ℝ)
    (uStar : EuclideanSpace ℂ (Fin n)) (lamStar : EuclideanSpace ℂ (Fin m)) : Prop :=
  f uStar ≠ ⊥ ∧ f uStar ≠ ⊤ ∧
    (∀ lam, augLagrangian f D b β uStar lam ≤ augLagrangian f D b β uStar lamStar) ∧
    (∀ u, augLagrangian f D b β uStar lamStar ≤ augLagrangian f D b β u lamStar)

theorem isAugLagSaddle_def (f : EuclideanSpace ℂ (Fin n) → EReal)
    (D : Matrix (Fin m) (Fin n) ℂ) (b : EuclideanSpace ℂ (Fin m)) (β : ℝ)
    (uStar : EuclideanSpace ℂ (Fin n)) (lamStar : EuclideanSpace ℂ (Fin m)) :
    IsAugLagSaddle f D b β uStar lamStar ↔
      f uStar ≠ ⊥ ∧ f uStar ≠ ⊤ ∧
        (∀ lam, augLagrangian f D b β uStar lam ≤ augLagrangian f D b β uStar lamStar) ∧
        (∀ u, augLagrangian f D b β uStar lamStar ≤ augLagrangian f D b β u lamStar) := Iff.rfl

/-- For $\beta \ge 0$, every KKT pair $(\mathbf{u}^*, \boldsymbol{\lambda}^*)$ is a saddle point
of the Augmented Lagrangian $\mathcal{L}_\beta$. -/
theorem IsKKTPair.isAugLagSaddle {f : EuclideanSpace ℂ (Fin n) → EReal}
    {D : Matrix (Fin m) (Fin n) ℂ} {b : EuclideanSpace ℂ (Fin m)} {β : ℝ}
    {uStar : EuclideanSpace ℂ (Fin n)} {lamStar : EuclideanSpace ℂ (Fin m)}
    (h : IsKKTPair f D b uStar lamStar) (hβ : 0 ≤ β) :
    IsAugLagSaddle f D b β uStar lamStar := by
  rcases Optimization.mem_erealSubdifferential_iff.mp h.2 with ⟨hbot, htop, _⟩
  refine ⟨hbot, htop, fun lam ↦ by simp [augLagrangian_of_feasible f β h.1], fun u ↦ ?_⟩
  rw [augLagrangian_of_feasible f β h.1]; unfold augLagrangian
  rcases eq_or_ne (f u) ⊤ with hu_top | hu_top
  · rw [hu_top, EReal.top_add_coe]; exact le_top
  have hu_bot : f u ≠ ⊥ := erealSubdiff_apply_ne_bot h.2 u
  have hreal_ineq := erealSubdiff_toReal_add_le h.2 hu_top
  have hinner : ⟪-matAdjVec D lamStar, u - uStar⟫_ℝ = -⟪matVec D u - b, lamStar⟫_ℝ := by
    rw [inner_neg_left, ← inner_matVec_real_right, matVec_sub, h.1, real_inner_comm]
  have hpen : 0 ≤ (β / 2) * ‖matVec D u - b‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  rw [← EReal.coe_toReal htop hbot, ← EReal.coe_toReal hu_top hu_bot,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

/-- Every saddle point $(\mathbf{u}^*, \boldsymbol{\lambda}^*)$ of the Augmented Lagrangian
$\mathcal{L}_\beta$ is primal feasible ($\mathbf{D}\mathbf{u}^* = \mathbf{b}$). -/
theorem IsAugLagSaddle.feasible {f : EuclideanSpace ℂ (Fin n) → EReal}
    {D : Matrix (Fin m) (Fin n) ℂ} {b : EuclideanSpace ℂ (Fin m)} {β : ℝ}
    {uStar : EuclideanSpace ℂ (Fin n)} {lamStar : EuclideanSpace ℂ (Fin m)}
    (h : IsAugLagSaddle f D b β uStar lamStar) : matVec D uStar = b := by
  let r := matVec D uStar - b
  have hdual := h.2.2.1 (lamStar + r)
  unfold augLagrangian at hdual
  rw [← EReal.coe_toReal h.2.1 h.1, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hdual
  have hinner : ⟪r, lamStar + r⟫_ℝ = ⟪r, lamStar⟫_ℝ + ‖r‖ ^ 2 := by
    rw [inner_add_right, real_inner_self_eq_norm_sq]
  change (f uStar).toReal + (⟪r, lamStar + r⟫_ℝ + (β / 2) * ‖r‖ ^ 2) ≤
    (f uStar).toReal + (⟪r, lamStar⟫_ℝ + (β / 2) * ‖r‖ ^ 2) at hdual
  have hr_sq : ‖r‖ ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hr_sq (sq_nonneg _))))

/-- Every saddle point $(\mathbf{u}^*, \boldsymbol{\lambda}^*)$ of the Augmented Lagrangian
$\mathcal{L}_\beta$ yields an optimal primal solution $\mathbf{u}^*$. -/
theorem IsAugLagSaddle.isLinearEqOptimal {f : EuclideanSpace ℂ (Fin n) → EReal}
    {D : Matrix (Fin m) (Fin n) ℂ} {b : EuclideanSpace ℂ (Fin m)} {β : ℝ}
    {uStar : EuclideanSpace ℂ (Fin n)} {lamStar : EuclideanSpace ℂ (Fin m)}
    (h : IsAugLagSaddle f D b β uStar lamStar) : IsLinearEqOptimal f D b uStar := by
  have hfeas := h.feasible
  refine ⟨hfeas, h.1, h.2.1, fun u hu ↦ ?_⟩
  have hprimal := h.2.2.2 u
  rwa [augLagrangian_of_feasible f β hfeas, augLagrangian_of_feasible f β hu] at hprimal

/-- Classical Augmented Lagrangian Method (ALM) one-step update relation:
$\mathbf{u}^{t+1} \in \arg\min_{\mathbf{u}} \mathcal{L}_\beta(\mathbf{u};\boldsymbol{\lambda}^t)$
and $\boldsymbol{\lambda}^{t+1} =
\boldsymbol{\lambda}^t + \beta(\mathbf{D}\mathbf{u}^{t+1} - \mathbf{b})$. -/
def IsALMUpdate (f : EuclideanSpace ℂ (Fin n) → EReal)
    (D : Matrix (Fin m) (Fin n) ℂ) (b : EuclideanSpace ℂ (Fin m)) (β : ℝ)
    (lam : EuclideanSpace ℂ (Fin m))
    (uNext : EuclideanSpace ℂ (Fin n)) (lamNext : EuclideanSpace ℂ (Fin m)) : Prop :=
  (∀ w, augLagrangian f D b β uNext lam ≤ augLagrangian f D b β w lam) ∧
    lamNext = lam + β • (matVec D uNext - b)

theorem isALMUpdate_def (f : EuclideanSpace ℂ (Fin n) → EReal)
    (D : Matrix (Fin m) (Fin n) ℂ) (b : EuclideanSpace ℂ (Fin m)) (β : ℝ)
    (lam : EuclideanSpace ℂ (Fin m))
    (uNext : EuclideanSpace ℂ (Fin n)) (lamNext : EuclideanSpace ℂ (Fin m)) :
    IsALMUpdate f D b β lam uNext lamNext ↔
      (∀ w, augLagrangian f D b β uNext lam ≤ augLagrangian f D b β w lam) ∧
        lamNext = lam + β • (matVec D uNext - b) := Iff.rfl

/-- Extrapolated primal residual vector
$\mathbf{p}^{t+1} = \mathbf{D}(2\mathbf{u}^{t+1} - \mathbf{u}^t) - \mathbf{b}$ in the BAL method. -/
noncomputable def balDualResidual (D : Matrix (Fin m) (Fin n) ℂ)
    (b : EuclideanSpace ℂ (Fin m)) (u uNext : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin m) :=
  matVec D ((2 : ℝ) • uNext - u) - b

theorem balDualResidual_def (D : Matrix (Fin m) (Fin n) ℂ)
    (b : EuclideanSpace ℂ (Fin m)) (u uNext : EuclideanSpace ℂ (Fin n)) :
    balDualResidual D b u uNext = matVec D ((2 : ℝ) • uNext - u) - b := rfl

@[simp, grind =] theorem balDualResidual_self (D : Matrix (Fin m) (Fin n) ℂ)
    (b : EuclideanSpace ℂ (Fin m)) (u : EuclideanSpace ℂ (Fin n)) :
    balDualResidual D b u u = matVec D u - b := by
  unfold balDualResidual; rw [two_smul, add_sub_cancel_right]

/-- Balanced Augmented Lagrangian (BAL) one-step update relation:
$\mathbf{u}^{t+1} =
\mathrm{prox}_{\tau f}(\mathbf{u}^t - \tau \mathbf{D}^\dagger\boldsymbol{\lambda}^t)$,
$\mathbf{p}^{t+1} = \mathbf{D}(2\mathbf{u}^{t+1} - \mathbf{u}^t) - \mathbf{b}$, and
$\boldsymbol{\lambda}^{t+1} = \boldsymbol{\lambda}^t +
(\gamma\tau)^{-1}(\mathbf{D}\mathbf{D}^\dagger + \theta^2\mathbf{I})^{-1}\mathbf{p}^{t+1}$. -/
def IsBALStep (f : EuclideanSpace ℂ (Fin n) → EReal)
    (D : Matrix (Fin m) (Fin n) ℂ) (b : EuclideanSpace ℂ (Fin m)) (τ γ θ : ℝ)
    (u : EuclideanSpace ℂ (Fin n)) (lam : EuclideanSpace ℂ (Fin m))
    (uNext : EuclideanSpace ℂ (Fin n)) (lamNext : EuclideanSpace ℂ (Fin m)) : Prop :=
  IsProxPoint f τ (u - τ • matAdjVec D lam) uNext ∧
    lamNext = lam + ((γ * τ)⁻¹ : ℝ) • balNormalSolve D θ (balDualResidual D b u uNext)

theorem isBALStep_def (f : EuclideanSpace ℂ (Fin n) → EReal)
    (D : Matrix (Fin m) (Fin n) ℂ) (b : EuclideanSpace ℂ (Fin m)) (τ γ θ : ℝ)
    (u : EuclideanSpace ℂ (Fin n)) (lam : EuclideanSpace ℂ (Fin m))
    (uNext : EuclideanSpace ℂ (Fin n)) (lamNext : EuclideanSpace ℂ (Fin m)) :
    IsBALStep f D b τ γ θ u lam uNext lamNext ↔
      IsProxPoint f τ (u - τ • matAdjVec D lam) uNext ∧
        lamNext = lam + ((γ * τ)⁻¹ : ℝ) • balNormalSolve D θ (balDualResidual D b u uNext) :=
  Iff.rfl

/-- Equivalence between the BAL dual update and the regularized normal linear system
$(\mathbf{D}\mathbf{D}^\dagger + \theta^2\mathbf{I})
(\boldsymbol{\lambda}^{t+1} - \boldsymbol{\lambda}^t)
= (\gamma\tau)^{-1}\mathbf{p}^{t+1}$ for $\theta \neq 0$. -/
theorem isBALStep_dual_eq_iff (D : Matrix (Fin m) (Fin n) ℂ)
    (b : EuclideanSpace ℂ (Fin m)) (τ γ : ℝ) {θ : ℝ} (hθ : θ ≠ 0)
    (u uNext : EuclideanSpace ℂ (Fin n)) (lam lamNext : EuclideanSpace ℂ (Fin m)) :
    lamNext = lam + ((γ * τ)⁻¹ : ℝ) • balNormalSolve D θ (balDualResidual D b u uNext) ↔
      matVec (balNormalMat D θ) (lamNext - lam) =
        ((γ * τ)⁻¹ : ℝ) • balDualResidual D b u uNext := by
  rw [matVec_balNormalMat_eq_iff D hθ, balNormalSolve_smul, sub_eq_iff_eq_add']

/-- Reformulation of `IsBALStep` via the linear system
$(\mathbf{D}\mathbf{D}^\dagger + \theta^2\mathbf{I})
(\boldsymbol{\lambda}^{t+1} - \boldsymbol{\lambda}^t)
= (\gamma\tau)^{-1}\mathbf{p}^{t+1}$ for $\theta \neq 0$. -/
theorem isBALStep_iff_linear_eq (f : EuclideanSpace ℂ (Fin n) → EReal)
    (D : Matrix (Fin m) (Fin n) ℂ) (b : EuclideanSpace ℂ (Fin m))
    (τ γ : ℝ) {θ : ℝ} (hθ : θ ≠ 0)
    (u : EuclideanSpace ℂ (Fin n)) (lam : EuclideanSpace ℂ (Fin m))
    (uNext : EuclideanSpace ℂ (Fin n)) (lamNext : EuclideanSpace ℂ (Fin m)) :
    IsBALStep f D b τ γ θ u lam uNext lamNext ↔
      IsProxPoint f τ (u - τ • matAdjVec D lam) uNext ∧
        matVec (balNormalMat D θ) (lamNext - lam) =
          ((γ * τ)⁻¹ : ℝ) • balDualResidual D b u uNext := by
  rw [IsBALStep, isBALStep_dual_eq_iff D b τ γ hθ]

/-- Fixed points of the BAL iteration coincide with KKT pairs of the linear-equality constrained
convex optimization problem when $\tau \neq 0$, $\gamma \neq 0$, and $\theta \neq 0$. -/
theorem isBALStep_fixedPoint_iff_isKKTPair (f : EuclideanSpace ℂ (Fin n) → EReal)
    (D : Matrix (Fin m) (Fin n) ℂ) (b : EuclideanSpace ℂ (Fin m))
    {τ γ θ : ℝ} (hτ : τ ≠ 0) (hγ : γ ≠ 0) (hθ : θ ≠ 0)
    (uStar : EuclideanSpace ℂ (Fin n)) (lamStar : EuclideanSpace ℂ (Fin m)) :
    IsBALStep f D b τ γ θ uStar lamStar uStar lamStar ↔ IsKKTPair f D b uStar lamStar := by
  rw [isBALStep_iff_linear_eq f D b τ γ hθ, IsKKTPair, IsProxPoint]
  have hprimal :
      (τ⁻¹ : ℝ) • (uStar - τ • matAdjVec D lamStar - uStar) = -matAdjVec D lamStar := by
    have hsub : uStar - τ • matAdjVec D lamStar - uStar = -(τ • matAdjVec D lamStar) := by abel
    rw [hsub, smul_neg, smul_smul, inv_mul_cancel₀ hτ, one_smul]
  have hdual :
      matVec (balNormalMat D θ) (lamStar - lamStar) =
          ((γ * τ)⁻¹ : ℝ) • balDualResidual D b uStar uStar ↔
        matVec D uStar = b := by
    rw [sub_self, matVec_zero, balDualResidual_self, eq_comm,
      smul_eq_zero_iff_right (inv_ne_zero (mul_ne_zero hγ hτ)), sub_eq_zero]
  rw [hprimal, hdual, and_comm]

/-! ### Section 4: Lifted Reformulation, Orthogonal Projection, and Monotone Inclusion -/

/-- Lifted feasible set
$\{(\mathbf{u}, \mathbf{v}) \in \mathbb{C}^n \times \mathbb{C}^m \mid
\mathbf{D}\mathbf{u} + \theta\mathbf{v} = \mathbf{b} \wedge \mathbf{v} = \mathbf{0}\}$. -/
def liftedFeasibleSet (D : Matrix (Fin m) (Fin n) ℂ) (θ : ℝ) (b : EuclideanSpace ℂ (Fin m)) :
    Set (EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m)) :=
  {p | matVec D p.1 + θ • p.2 = b ∧ p.2 = 0}

theorem liftedFeasibleSet_def (D : Matrix (Fin m) (Fin n) ℂ) (θ : ℝ)
    (b : EuclideanSpace ℂ (Fin m)) :
    liftedFeasibleSet D θ b = {p | matVec D p.1 + θ • p.2 = b ∧ p.2 = 0} := rfl

@[simp, grind =] theorem mem_liftedFeasibleSet_iff (D : Matrix (Fin m) (Fin n) ℂ) (θ : ℝ)
    (b : EuclideanSpace ℂ (Fin m)) (p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m)) :
    p ∈ liftedFeasibleSet D θ b ↔ matVec D p.1 + θ • p.2 = b ∧ p.2 = 0 := Iff.rfl

/-- Exact equivalence between membership in `liftedFeasibleSet D θ b` and
membership in `linearEqFeasibleSet D b` with $\mathbf{v} = \mathbf{0}$. -/
theorem mem_liftedFeasibleSet_iff_mem_linearEqFeasibleSet
    (D : Matrix (Fin m) (Fin n) ℂ) (θ : ℝ) (b : EuclideanSpace ℂ (Fin m))
    (p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m)) :
    p ∈ liftedFeasibleSet D θ b ↔ p.1 ∈ linearEqFeasibleSet D b ∧ p.2 = 0 := by
  rw [mem_liftedFeasibleSet_iff, mem_linearEqFeasibleSet_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by simpa [h2] using h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by simp [h1, h2], h2⟩⟩

/-- Membership of `(u, 0)` in `liftedFeasibleSet D θ b` reduces to `u ∈ linearEqFeasibleSet D b`. -/
theorem pair_zero_mem_liftedFeasibleSet_iff
    (D : Matrix (Fin m) (Fin n) ℂ) (θ : ℝ) (b : EuclideanSpace ℂ (Fin m))
    (u : EuclideanSpace ℂ (Fin n)) :
    (u, (0 : EuclideanSpace ℂ (Fin m))) ∈ liftedFeasibleSet D θ b ↔
      u ∈ linearEqFeasibleSet D b := by simp

/-- Optimality predicate for the lifted constrained problem
$\min_{\mathbf{u}, \mathbf{v}} f(\mathbf{u})$ s.t.
$\mathbf{D}\mathbf{u} + \theta\mathbf{v} = \mathbf{b}, \mathbf{v} = \mathbf{0}$. -/
def IsLiftedOptimal (f : EuclideanSpace ℂ (Fin n) → EReal)
    (D : Matrix (Fin m) (Fin n) ℂ) (θ : ℝ) (b : EuclideanSpace ℂ (Fin m))
    (pStar : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m)) : Prop :=
  pStar ∈ liftedFeasibleSet D θ b ∧ f pStar.1 ≠ ⊥ ∧ f pStar.1 ≠ ⊤ ∧
    ∀ p ∈ liftedFeasibleSet D θ b, f pStar.1 ≤ f p.1

theorem isLiftedOptimal_def (f : EuclideanSpace ℂ (Fin n) → EReal)
    (D : Matrix (Fin m) (Fin n) ℂ) (θ : ℝ) (b : EuclideanSpace ℂ (Fin m))
    (pStar : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m)) :
    IsLiftedOptimal f D θ b pStar ↔
      pStar ∈ liftedFeasibleSet D θ b ∧ f pStar.1 ≠ ⊥ ∧ f pStar.1 ≠ ⊤ ∧
        ∀ p ∈ liftedFeasibleSet D θ b, f pStar.1 ≤ f p.1 := Iff.rfl

/-- Equivalence between lifted optimality of $(\mathbf{u}^*, \mathbf{v}^*)$ and primal optimality
of $\mathbf{u}^*$ with $\mathbf{v}^* = \mathbf{0}$. -/
theorem isLiftedOptimal_iff (f : EuclideanSpace ℂ (Fin n) → EReal)
    (D : Matrix (Fin m) (Fin n) ℂ) (θ : ℝ) (b : EuclideanSpace ℂ (Fin m))
    (pStar : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m)) :
    IsLiftedOptimal f D θ b pStar ↔ IsLinearEqOptimal f D b pStar.1 ∧ pStar.2 = 0 := by
  rw [IsLiftedOptimal, IsLinearEqOptimal, mem_liftedFeasibleSet_iff_mem_linearEqFeasibleSet,
    mem_linearEqFeasibleSet_iff]
  refine ⟨fun ⟨⟨hfeas, hv⟩, hbot, htop, hmin⟩ ↦
    ⟨⟨hfeas, hbot, htop, fun u hu ↦ hmin (u, 0) (by simp [hu])⟩, hv⟩,
    fun ⟨⟨hfeas, hbot, htop, hmin⟩, hv⟩ ↦ ⟨⟨hfeas, hv⟩, hbot, htop, fun p hp ↦ ?_⟩⟩
  rw [mem_liftedFeasibleSet_iff_mem_linearEqFeasibleSet] at hp; exact hmin p.1 hp.1

/-- Equivalence of primal optimal solutions $\mathbf{u}^*$ of the original problem and lifted
optimal solutions $(\mathbf{u}^*, \mathbf{0})$ of the lifted problem. -/
theorem isLinearEqOptimal_iff_isLiftedOptimal (f : EuclideanSpace ℂ (Fin n) → EReal)
    (D : Matrix (Fin m) (Fin n) ℂ) (θ : ℝ) (b : EuclideanSpace ℂ (Fin m))
    (uStar : EuclideanSpace ℂ (Fin n)) :
    IsLinearEqOptimal f D b uStar ↔ IsLiftedOptimal f D θ b (uStar, 0) := by
  simp [isLiftedOptimal_iff]

/-- Lifted affine constraint subspace
$\{(\mathbf{u}, \mathbf{v}) \in \mathbb{C}^n \times \mathbb{C}^m \mid
\mathbf{D}\mathbf{u} + \theta\mathbf{v} = \mathbf{b}\}$. -/
def liftedAffineSet (D : Matrix (Fin m) (Fin n) ℂ) (θ : ℝ) (b : EuclideanSpace ℂ (Fin m)) :
    Set (EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m)) :=
  {p | matVec D p.1 + θ • p.2 = b}

theorem liftedAffineSet_def (D : Matrix (Fin m) (Fin n) ℂ) (θ : ℝ)
    (b : EuclideanSpace ℂ (Fin m)) :
    liftedAffineSet D θ b = {p | matVec D p.1 + θ • p.2 = b} := rfl

@[simp, grind =] theorem mem_liftedAffineSet_iff (D : Matrix (Fin m) (Fin n) ℂ) (θ : ℝ)
    (b : EuclideanSpace ℂ (Fin m)) (p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m)) :
    p ∈ liftedAffineSet D θ b ↔ matVec D p.1 + θ • p.2 = b := Iff.rfl

/-- First lifted splitting objective
$h(\mathbf{u}, \mathbf{v}) = f(\mathbf{u}) + \mathbb{I}_{\{\mathbf{0}\}}(\mathbf{v})$. -/
noncomputable def liftedH (f : EuclideanSpace ℂ (Fin n) → EReal)
    (p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m)) : EReal :=
  f p.1 + Optimization.erealIndicator ({0} : Set (EuclideanSpace ℂ (Fin m))) p.2

theorem liftedH_def (f : EuclideanSpace ℂ (Fin n) → EReal)
    (p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m)) :
    liftedH f p =
      f p.1 + Optimization.erealIndicator ({0} : Set (EuclideanSpace ℂ (Fin m))) p.2 := rfl

@[simp, grind =] theorem liftedH_pair_zero (f : EuclideanSpace ℂ (Fin n) → EReal)
    (u : EuclideanSpace ℂ (Fin n)) : liftedH f (u, (0 : EuclideanSpace ℂ (Fin m))) = f u := by
  simp [liftedH, Optimization.erealIndicator_of_mem]

/-- Second lifted splitting objective
$g(\mathbf{u}, \mathbf{v}) =
\mathbb{I}_{\{\mathbf{b}\}}(\mathbf{D}\mathbf{u} + \theta\mathbf{v})$. -/
noncomputable def liftedG (D : Matrix (Fin m) (Fin n) ℂ) (θ : ℝ) (b : EuclideanSpace ℂ (Fin m))
    (p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m)) : EReal :=
  Optimization.erealIndicator (liftedAffineSet D θ b) p

theorem liftedG_def (D : Matrix (Fin m) (Fin n) ℂ) (θ : ℝ) (b : EuclideanSpace ℂ (Fin m))
    (p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m)) :
    liftedG D θ b p = Optimization.erealIndicator (liftedAffineSet D θ b) p := rfl

@[simp, grind =] theorem liftedH_add_liftedG_of_mem (f : EuclideanSpace ℂ (Fin n) → EReal)
    {D : Matrix (Fin m) (Fin n) ℂ} {θ : ℝ} {b : EuclideanSpace ℂ (Fin m)}
    {p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m)} (hp : p ∈ liftedFeasibleSet D θ b) :
    liftedH f p + liftedG D θ b p = f p.1 := by
  rcases hp with ⟨haff, hv⟩
  have hmem : p ∈ liftedAffineSet D θ b := haff
  simp [liftedH, liftedG, hv, Optimization.erealIndicator_of_mem, hmem]

/-- Outside `liftedFeasibleSet D θ b`, the split objective
$h(\mathbf{u},\mathbf{v}) + g(\mathbf{u},\mathbf{v})$ evaluates to $\top$ whenever
$f(\mathbf{u}) \neq \bot$. -/
theorem liftedH_add_liftedG_of_notMem {f : EuclideanSpace ℂ (Fin n) → EReal}
    {D : Matrix (Fin m) (Fin n) ℂ} {θ : ℝ} {b : EuclideanSpace ℂ (Fin m)}
    {p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m)}
    (hp : p ∉ liftedFeasibleSet D θ b) (hbot : f p.1 ≠ ⊥) :
    liftedH f p + liftedG D θ b p = ⊤ := by
  rw [mem_liftedFeasibleSet_iff] at hp
  by_cases hv : p.2 = 0
  · have haff : p ∉ liftedAffineSet D θ b := fun h ↦ hp ⟨h, hv⟩
    simp [liftedH, liftedG, hv, Optimization.erealIndicator_of_mem,
      Optimization.erealIndicator_of_notMem haff, EReal.add_top_of_ne_bot hbot]
  · have hH : liftedH f p = ⊤ := by
      rw [liftedH, Optimization.erealIndicator_of_notMem (by simpa using hv)]
      exact EReal.add_top_of_ne_bot hbot
    rw [hH]; exact EReal.top_add_of_ne_bot (Optimization.erealIndicator_ne_bot _ _)

/-- Equivalence between `IsLiftedOptimal f D θ b pStar` and global minimization of the
unconstrained sum $h(\mathbf{u},\mathbf{v}) + g(\mathbf{u},\mathbf{v})$ when $f$ never takes
the value $\bot$. -/
theorem isLiftedOptimal_iff_min_liftedH_add_liftedG
    {f : EuclideanSpace ℂ (Fin n) → EReal} (hf : ∀ u, f u ≠ ⊥)
    (D : Matrix (Fin m) (Fin n) ℂ) (θ : ℝ) (b : EuclideanSpace ℂ (Fin m))
    (pStar : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m)) :
    IsLiftedOptimal f D θ b pStar ↔
      liftedH f pStar + liftedG D θ b pStar ≠ ⊥ ∧
        liftedH f pStar + liftedG D θ b pStar ≠ ⊤ ∧
        ∀ p, liftedH f pStar + liftedG D θ b pStar ≤ liftedH f p + liftedG D θ b p := by
  constructor
  · rintro ⟨hfeas, hbot, htop, hmin⟩
    rw [liftedH_add_liftedG_of_mem f hfeas]
    refine ⟨hbot, htop, fun p ↦ ?_⟩
    by_cases hp : p ∈ liftedFeasibleSet D θ b
    · rw [liftedH_add_liftedG_of_mem f hp]; exact hmin p hp
    · rw [liftedH_add_liftedG_of_notMem hp (hf p.1)]; exact le_top
  · rintro ⟨hbot, htop, hmin⟩
    have hfeas : pStar ∈ liftedFeasibleSet D θ b := by
      by_contra hnot; exact htop (liftedH_add_liftedG_of_notMem hnot (hf pStar.1))
    rw [liftedH_add_liftedG_of_mem f hfeas] at hbot htop hmin
    refine ⟨hfeas, hbot, htop, fun p hp ↦ ?_⟩
    have hle := hmin p; rwa [liftedH_add_liftedG_of_mem f hp] at hle

/-- Residual $\mathbf{D}\mathbf{u} + \theta\mathbf{v} - \mathbf{b}$ with respect to the lifted
affine constraint set. -/
noncomputable def liftedAffineResidual (D : Matrix (Fin m) (Fin n) ℂ) (θ : ℝ)
    (b : EuclideanSpace ℂ (Fin m)) (p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m)) :
    EuclideanSpace ℂ (Fin m) :=
  matVec D p.1 + θ • p.2 - b

theorem liftedAffineResidual_def (D : Matrix (Fin m) (Fin n) ℂ) (θ : ℝ)
    (b : EuclideanSpace ℂ (Fin m)) (p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m)) :
    liftedAffineResidual D θ b p = matVec D p.1 + θ • p.2 - b := rfl

/-- Explicit orthogonal projection onto the lifted affine constraint subspace
$\{(\mathbf{u}, \mathbf{v}) \mid \mathbf{D}\mathbf{u} + \theta\mathbf{v} = \mathbf{b}\}$:
$(\mathbf{u}, \mathbf{v}) \mapsto
(\mathbf{u} - \mathbf{D}^\dagger\mathbf{d}, \mathbf{v} - \theta\mathbf{d})$ where
$\mathbf{d} = (\mathbf{D}\mathbf{D}^\dagger + \theta^2\mathbf{I})^{-1}
(\mathbf{D}\mathbf{u} + \theta\mathbf{v} - \mathbf{b})$. -/
noncomputable def liftedAffineProj (D : Matrix (Fin m) (Fin n) ℂ) (θ : ℝ)
    (b : EuclideanSpace ℂ (Fin m)) (p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m)) :
    EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m) :=
  let d := balNormalSolve D θ (liftedAffineResidual D θ b p)
  (p.1 - matAdjVec D d, p.2 - θ • d)

theorem liftedAffineProj_def (D : Matrix (Fin m) (Fin n) ℂ) (θ : ℝ)
    (b : EuclideanSpace ℂ (Fin m)) (p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m)) :
    liftedAffineProj D θ b p =
      (p.1 - matAdjVec D (balNormalSolve D θ (liftedAffineResidual D θ b p)),
       p.2 - θ • balNormalSolve D θ (liftedAffineResidual D θ b p)) := rfl

@[simp, grind =] theorem liftedAffineProj_fst (D : Matrix (Fin m) (Fin n) ℂ) (θ : ℝ)
    (b : EuclideanSpace ℂ (Fin m)) (p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m)) :
    (liftedAffineProj D θ b p).1 =
      p.1 - matAdjVec D (balNormalSolve D θ (liftedAffineResidual D θ b p)) := rfl

@[simp, grind =] theorem liftedAffineProj_snd (D : Matrix (Fin m) (Fin n) ℂ) (θ : ℝ)
    (b : EuclideanSpace ℂ (Fin m)) (p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m)) :
    (liftedAffineProj D θ b p).2 =
      p.2 - θ • balNormalSolve D θ (liftedAffineResidual D θ b p) := rfl

/-- For $\theta \neq 0$, `liftedAffineProj D θ b p` lies in `liftedAffineSet D θ b`. -/
theorem liftedAffineProj_mem_liftedAffineSet (D : Matrix (Fin m) (Fin n) ℂ)
    {θ : ℝ} (hθ : θ ≠ 0) (b : EuclideanSpace ℂ (Fin m))
    (p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m)) :
    liftedAffineProj D θ b p ∈ liftedAffineSet D θ b := by
  rw [mem_liftedAffineSet_iff, liftedAffineProj_fst, liftedAffineProj_snd]
  set r := liftedAffineResidual D θ b p
  set d := balNormalSolve D θ r
  have hd : matVec D (matAdjVec D d) + (θ ^ 2 : ℝ) • d = r := by
    rw [← matVec_balNormalMat D θ d]; exact matVec_balNormalMat_balNormalSolve D hθ r
  have hrew :
      matVec D (p.1 - matAdjVec D d) + θ • (p.2 - θ • d) =
        (matVec D p.1 + θ • p.2) - (matVec D (matAdjVec D d) + (θ ^ 2 : ℝ) • d) := by
    rw [matVec_sub, smul_sub, smul_smul, ← sq]; abel
  rw [hrew, hd]; unfold r liftedAffineResidual; abel

/-- Real inner product on the product space
`EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m)`. -/
noncomputable def liftedInner
    (p q : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m)) : ℝ :=
  ⟪p.1, q.1⟫_ℝ + ⟪p.2, q.2⟫_ℝ

theorem liftedInner_def (p q : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m)) :
    liftedInner p q = ⟪p.1, q.1⟫_ℝ + ⟪p.2, q.2⟫_ℝ := rfl

@[simp] theorem liftedInner_zero_left (q : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m)) :
    liftedInner 0 q = 0 := by simp [liftedInner]

@[simp] theorem liftedInner_zero_right (p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m)) :
    liftedInner p 0 = 0 := by simp [liftedInner]

theorem liftedInner_comm (p q : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m)) :
    liftedInner p q = liftedInner q p := by simp [liftedInner, real_inner_comm]

/-- The projection residual `p - liftedAffineProj D θ b p` is orthogonal to every tangent vector
$\boldsymbol{\delta} = (\boldsymbol{\delta}_u, \boldsymbol{\delta}_v)$ satisfying
$\mathbf{D}\boldsymbol{\delta}_u + \theta\boldsymbol{\delta}_v = \mathbf{0}$. -/
theorem liftedAffineProj_residual_orthogonal (D : Matrix (Fin m) (Fin n) ℂ) (θ : ℝ)
    (b : EuclideanSpace ℂ (Fin m)) (p δ : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m))
    (hδ : matVec D δ.1 + θ • δ.2 = 0) :
    liftedInner (p - liftedAffineProj D θ b p) δ = 0 := by
  unfold liftedInner
  set d := balNormalSolve D θ (liftedAffineResidual D θ b p)
  have h1 : (p - liftedAffineProj D θ b p).1 = matAdjVec D d := by
    change p.1 - (p.1 - matAdjVec D d) = matAdjVec D d; abel
  have h2 : (p - liftedAffineProj D θ b p).2 = θ • d := by
    change p.2 - (p.2 - θ • d) = θ • d; abel
  rw [h1, h2, ← inner_matVec_real_right, real_inner_smul_left, ← real_inner_smul_right,
    ← inner_add_right, hδ, inner_zero_right]

/-- Pythagorean distance decomposition for `liftedAffineProj`: for $\theta \neq 0$ and every
$\mathbf{q} \in \mathrm{liftedAffineSet}(\mathbf{D}, \theta, \mathbf{b})$,
$\|\mathbf{p}_1 - \mathbf{q}_1\|^2 + \|\mathbf{p}_2 - \mathbf{q}_2\|^2 =
(\|\mathbf{p}_1 - \hat{\mathbf{p}}_1\|^2 + \|\mathbf{p}_2 - \hat{\mathbf{p}}_2\|^2) +
(\|\hat{\mathbf{p}}_1 - \mathbf{q}_1\|^2 + \|\hat{\mathbf{p}}_2 - \mathbf{q}_2\|^2)$ where
$\hat{\mathbf{p}} = \mathrm{liftedAffineProj}(\mathbf{D}, \theta, \mathbf{b}, \mathbf{p})$. -/
theorem liftedAffineProj_pythagorean (D : Matrix (Fin m) (Fin n) ℂ) {θ : ℝ} (hθ : θ ≠ 0)
    (b : EuclideanSpace ℂ (Fin m)) (p q : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m))
    (hq : q ∈ liftedAffineSet D θ b) :
    ‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2 =
      (‖p.1 - (liftedAffineProj D θ b p).1‖ ^ 2 + ‖p.2 - (liftedAffineProj D θ b p).2‖ ^ 2) +
      (‖(liftedAffineProj D θ b p).1 - q.1‖ ^ 2 + ‖(liftedAffineProj D θ b p).2 - q.2‖ ^ 2) := by
  set pProj := liftedAffineProj D θ b p
  have hpProj : matVec D pProj.1 + θ • pProj.2 = b :=
    liftedAffineProj_mem_liftedAffineSet D hθ b p
  rw [mem_liftedAffineSet_iff] at hq
  have htan : matVec D (pProj - q).1 + θ • (pProj - q).2 = 0 := by
    change matVec D (pProj.1 - q.1) + θ • (pProj.2 - q.2) = 0
    rw [matVec_sub, smul_sub]
    calc matVec D pProj.1 - matVec D q.1 + (θ • pProj.2 - θ • q.2)
        = (matVec D pProj.1 + θ • pProj.2) - (matVec D q.1 + θ • q.2) := by abel
      _ = b - b := by rw [hpProj, hq]
      _ = 0 := sub_self b
  have horth := liftedAffineProj_residual_orthogonal D θ b p (pProj - q) htan
  unfold liftedInner at horth
  change ⟪p.1 - pProj.1, pProj.1 - q.1⟫_ℝ + ⟪p.2 - pProj.2, pProj.2 - q.2⟫_ℝ = 0 at horth
  have hdecomp₁ : p.1 - q.1 = (p.1 - pProj.1) + (pProj.1 - q.1) := by abel
  have hdecomp₂ : p.2 - q.2 = (p.2 - pProj.2) + (pProj.2 - q.2) := by abel
  rw [hdecomp₁, hdecomp₂, norm_add_sq_real, norm_add_sq_real]; linarith

/-- Nearest-point optimality of `liftedAffineProj` on `liftedAffineSet D θ b`
for $\theta \neq 0$. -/
theorem liftedAffineProj_dist_sq_le (D : Matrix (Fin m) (Fin n) ℂ) {θ : ℝ} (hθ : θ ≠ 0)
    (b : EuclideanSpace ℂ (Fin m)) (p q : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m))
    (hq : q ∈ liftedAffineSet D θ b) :
    ‖p.1 - (liftedAffineProj D θ b p).1‖ ^ 2 + ‖p.2 - (liftedAffineProj D θ b p).2‖ ^ 2 ≤
      ‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2 := by
  rw [liftedAffineProj_pythagorean D hθ b p q hq]
  linarith [sq_nonneg ‖(liftedAffineProj D θ b p).1 - q.1‖,
    sq_nonneg ‖(liftedAffineProj D θ b p).2 - q.2‖]

/-- Uniqueness of the nearest-point orthogonal projection onto `liftedAffineSet D θ b`:
for $\theta \neq 0$ and $\mathbf{q} \in \mathrm{liftedAffineSet}(\mathbf{D}, \theta, \mathbf{b})$,
the squared distance $\|\mathbf{p}_1 - \mathbf{q}_1\|^2 + \|\mathbf{p}_2 - \mathbf{q}_2\|^2$ is
at most that of `liftedAffineProj D θ b p` if and only if
$\mathbf{q} = \mathrm{liftedAffineProj}(\mathbf{D}, \theta, \mathbf{b}, \mathbf{p})$. -/
theorem liftedAffineProj_unique_nearest (D : Matrix (Fin m) (Fin n) ℂ) {θ : ℝ} (hθ : θ ≠ 0)
    (b : EuclideanSpace ℂ (Fin m)) (p q : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m))
    (hq : q ∈ liftedAffineSet D θ b) :
    ‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2 ≤
        ‖p.1 - (liftedAffineProj D θ b p).1‖ ^ 2 + ‖p.2 - (liftedAffineProj D θ b p).2‖ ^ 2 ↔
      q = liftedAffineProj D θ b p := by
  rw [liftedAffineProj_pythagorean D hθ b p q hq]
  constructor
  · intro hle
    have h1 : ‖(liftedAffineProj D θ b p).1 - q.1‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg ‖(liftedAffineProj D θ b p).2 - q.2‖])
        (sq_nonneg _))
    have h2 : ‖(liftedAffineProj D θ b p).2 - q.2‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg ‖(liftedAffineProj D θ b p).1 - q.1‖])
        (sq_nonneg _))
    exact Prod.ext (sub_eq_zero.mp (norm_eq_zero.mp h1)).symm
      (sub_eq_zero.mp (norm_eq_zero.mp h2)).symm
  · rintro rfl; simp

/-- Real subdifferential membership $\mathbf{g} \in \partial F(\mathbf{p})$ on the lifted product
space `EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m)` equipped with `liftedInner`, matching
`Optimization.erealSubdifferential` on
`WithLp 2 (EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m))`. -/
def InLiftedSubdiff (F : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m) → EReal)
    (p g : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m)) : Prop :=
  F p ≠ ⊥ ∧ F p ≠ ⊤ ∧ ∀ q, F p + ((liftedInner g (q - p) : ℝ) : EReal) ≤ F q

theorem inLiftedSubdiff_def (F : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m) → EReal)
    (p g : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m)) :
    InLiftedSubdiff F p g ↔
      F p ≠ ⊥ ∧ F p ≠ ⊤ ∧ ∀ q, F p + ((liftedInner g (q - p) : ℝ) : EReal) ≤ F q := Iff.rfl

/-- Characterization of $\partial h(\mathbf{u}^*, \mathbf{0})$ for
$h(\mathbf{u}, \mathbf{v}) = f(\mathbf{u}) + \mathbb{I}_{\{\mathbf{0}\}}(\mathbf{v})$:
$(\mathbf{g}_u, \mathbf{g}_v) \in \partial h(\mathbf{u}^*, \mathbf{0})$ if and only if
$\mathbf{g}_u \in \partial f(\mathbf{u}^*)$. -/
theorem inLiftedSubdiff_liftedH_pair_zero_iff (f : EuclideanSpace ℂ (Fin n) → EReal)
    (uStar : EuclideanSpace ℂ (Fin n))
    (gH : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m)) :
    InLiftedSubdiff (liftedH f) (uStar, 0) gH ↔
      gH.1 ∈ Optimization.erealSubdifferential f uStar := by
  rw [Optimization.mem_erealSubdifferential_iff]
  constructor
  · rintro ⟨hbot, htop, hle⟩
    rw [liftedH_pair_zero] at hbot htop
    refine ⟨hbot, htop, fun w ↦ ?_⟩
    have hw := hle (w, 0)
    rw [liftedH_pair_zero, liftedH_pair_zero] at hw
    have hinner : liftedInner gH ((w, (0 : EuclideanSpace ℂ (Fin m))) - (uStar, 0)) =
        ⟪gH.1, w - uStar⟫_ℝ := by
      change ⟪gH.1, w - uStar⟫_ℝ + ⟪gH.2, (0 : EuclideanSpace ℂ (Fin m)) - 0⟫_ℝ =
        ⟪gH.1, w - uStar⟫_ℝ
      simp
    rwa [hinner] at hw
  · rintro ⟨hbot, htop, hle⟩
    refine ⟨by simpa using hbot, by simpa using htop, fun q ↦ ?_⟩
    rw [liftedH_pair_zero]
    by_cases hq2 : q.2 = 0
    · have hq : liftedH f q = f q.1 := by simp [liftedH, hq2, Optimization.erealIndicator_of_mem]
      have hinner : liftedInner gH (q - (uStar, 0)) = ⟪gH.1, q.1 - uStar⟫_ℝ := by
        change ⟪gH.1, q.1 - uStar⟫_ℝ + ⟪gH.2, q.2 - 0⟫_ℝ = ⟪gH.1, q.1 - uStar⟫_ℝ; simp [hq2]
      rw [hq, hinner]; exact hle q.1
    · have hq1_ne_bot : f q.1 ≠ ⊥ :=
        erealSubdiff_apply_ne_bot (Optimization.mem_erealSubdifferential_iff.mpr ⟨hbot, htop, hle⟩)
          q.1
      have hq : liftedH f q = ⊤ := by
        rw [liftedH, Optimization.erealIndicator_of_notMem (by simpa using hq2)]
        exact EReal.add_top_of_ne_bot hq1_ne_bot
      rw [hq]; exact le_top

/-- Characterization of $\partial g(\mathbf{u}^*, \mathbf{0})$ for
$g(\mathbf{u}, \mathbf{v}) = \mathbb{I}_{\{\mathbf{b}\}}(\mathbf{D}\mathbf{u} + \theta\mathbf{v})$
when $\theta \neq 0$: $\mathbf{g}_G \in \partial g(\mathbf{u}^*, \mathbf{0})$ if and only if
$\mathbf{D}\mathbf{u}^* = \mathbf{b}$ and
$\mathbf{g}_G = (\mathbf{D}^\dagger\boldsymbol{\lambda}, \theta\boldsymbol{\lambda})$ for some
$\boldsymbol{\lambda} \in \mathbb{C}^m$. -/
theorem inLiftedSubdiff_liftedG_pair_zero_iff (D : Matrix (Fin m) (Fin n) ℂ) {θ : ℝ} (hθ : θ ≠ 0)
    (b : EuclideanSpace ℂ (Fin m)) (uStar : EuclideanSpace ℂ (Fin n))
    (gG : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m)) :
    InLiftedSubdiff (liftedG D θ b) (uStar, 0) gG ↔
      matVec D uStar = b ∧
        ∃ lam : EuclideanSpace ℂ (Fin m), gG = (matAdjVec D lam, θ • lam) := by
  constructor
  · rintro ⟨_, htop, hle⟩
    have hmem : (uStar, (0 : EuclideanSpace ℂ (Fin m))) ∈ liftedAffineSet D θ b := by
      rw [liftedG, ne_eq, Optimization.erealIndicator_eq_top_iff, not_not] at htop; exact htop
    have hfeas : matVec D uStar = b := by simpa [mem_liftedAffineSet_iff] using hmem
    let lam : EuclideanSpace ℂ (Fin m) := (θ⁻¹ : ℝ) • gG.2
    refine ⟨hfeas, lam, ?_⟩
    have hlam2 : gG.2 = θ • lam := by
      dsimp [lam]; rw [smul_smul, mul_inv_cancel₀ hθ, one_smul]
    have htest : ∀ du : EuclideanSpace ℂ (Fin n), ⟪gG.1 - matAdjVec D lam, du⟫_ℝ ≤ 0 := by
      intro du
      let dv : EuclideanSpace ℂ (Fin m) := -((θ⁻¹ : ℝ) • matVec D du)
      have hq_mem : (uStar + du, dv) ∈ liftedAffineSet D θ b := by
        rw [mem_liftedAffineSet_iff]; dsimp [dv]
        rw [matVec_add, hfeas, smul_neg, smul_smul, mul_inv_cancel₀ hθ, one_smul,
          add_neg_cancel_right]
      have hsub := hle (uStar + du, dv)
      simp only [liftedG_def] at hsub
      rw [Optimization.erealIndicator_of_mem hmem,
        Optimization.erealIndicator_of_mem hq_mem, zero_add] at hsub
      have hreal : liftedInner gG ((uStar + du, dv) - (uStar, 0)) ≤ 0 :=
        EReal.coe_le_coe_iff.mp hsub
      have hinner :
          liftedInner gG ((uStar + du, dv) - (uStar, 0)) = ⟪gG.1 - matAdjVec D lam, du⟫_ℝ := by
        change ⟪gG.1, uStar + du - uStar⟫_ℝ + ⟪gG.2, dv - 0⟫_ℝ = ⟪gG.1 - matAdjVec D lam, du⟫_ℝ
        rw [add_sub_cancel_left, sub_zero, hlam2]; dsimp [dv]
        rw [inner_neg_right, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
          mul_inv_cancel₀ hθ, one_mul, inner_matVec_real_right, inner_sub_left, sub_eq_add_neg]
      rwa [hinner] at hreal
    have hnorm_sq : ‖gG.1 - matAdjVec D lam‖ ^ 2 ≤ 0 := by
      have h := htest (gG.1 - matAdjVec D lam); rwa [real_inner_self_eq_norm_sq] at h
    have hlam1 : gG.1 = matAdjVec D lam :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm_sq (sq_nonneg _))))
    exact Prod.ext hlam1 hlam2
  · rintro ⟨hfeas, lam, rfl⟩
    have hmem : (uStar, (0 : EuclideanSpace ℂ (Fin m))) ∈ liftedAffineSet D θ b := by
      simp [mem_liftedAffineSet_iff, hfeas]
    refine ⟨by simp [liftedG, Optimization.erealIndicator_of_mem hmem],
      by simp [liftedG, Optimization.erealIndicator_of_mem hmem], fun q ↦ ?_⟩
    simp only [liftedG_def]; rw [Optimization.erealIndicator_of_mem hmem, zero_add]
    by_cases hq : q ∈ liftedAffineSet D θ b
    · rw [Optimization.erealIndicator_of_mem hq]
      have hzero : matVec D (q.1 - uStar) + θ • q.2 = 0 := by
        rw [matVec_sub, hfeas, sub_add_eq_add_sub, show matVec D q.1 + θ • q.2 = b from hq,
          sub_self]
      have hinner : liftedInner (matAdjVec D lam, θ • lam) (q - (uStar, 0)) = 0 := by
        change ⟪matAdjVec D lam, q.1 - uStar⟫_ℝ + ⟪θ • lam, q.2 - 0⟫_ℝ = 0
        rw [sub_zero, ← inner_matVec_real_right, real_inner_smul_left, ← real_inner_smul_right,
          ← inner_add_right, hzero, inner_zero_right]
      simp [hinner]
    · rw [Optimization.erealIndicator_of_notMem hq]; exact le_top

/-- Equivalence between the lifted monotone inclusion
$\mathbf{0} \in (\partial h + \partial g)(\mathbf{u}^*, \mathbf{0})$ and the KKT optimality
conditions for the linear-equality constrained convex optimization problem when $\theta \neq 0$. -/
theorem zero_in_liftedSubdiff_sum_iff_exists_isKKTPair (f : EuclideanSpace ℂ (Fin n) → EReal)
    (D : Matrix (Fin m) (Fin n) ℂ) {θ : ℝ} (hθ : θ ≠ 0) (b : EuclideanSpace ℂ (Fin m))
    (uStar : EuclideanSpace ℂ (Fin n)) :
    (∃ gH gG, InLiftedSubdiff (liftedH f) (uStar, 0) gH ∧
        InLiftedSubdiff (liftedG D θ b) (uStar, 0) gG ∧ gH + gG = 0) ↔
      ∃ lamStar, IsKKTPair f D b uStar lamStar := by
  constructor
  · rintro ⟨gH, gG, hH, hG, hsum⟩
    rw [inLiftedSubdiff_liftedH_pair_zero_iff] at hH
    rw [inLiftedSubdiff_liftedG_pair_zero_iff D hθ] at hG
    rcases hG with ⟨hfeas, lamStar, rfl⟩
    refine ⟨lamStar, hfeas, ?_⟩
    have hgH1 : gH.1 = -matAdjVec D lamStar :=
      eq_neg_of_add_eq_zero_left (congr_arg Prod.fst hsum)
    rwa [← hgH1]
  · rintro ⟨lamStar, hfeas, hsub⟩
    let gG : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin m) :=
      (matAdjVec D lamStar, θ • lamStar)
    refine ⟨-gG, gG, ?_, ?_, neg_add_cancel gG⟩
    · rw [inLiftedSubdiff_liftedH_pair_zero_iff]; exact hsub
    · rw [inLiftedSubdiff_liftedG_pair_zero_iff D hθ]; exact ⟨hfeas, lamStar, rfl⟩

end Papers.arxiv_2410_15358
