module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ha Pham, Florian Faucher, Hélène Barucq,
   "Numerical investigation of stabilization in the Hybridizable Discontinuous Galerkin method
   for linear anisotropic elastic equation", arXiv:2403.02862 (v2),
   https://arxiv.org/abs/2403.02862v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02862.KelvinChristoffel
public import Mathlib.LinearAlgebra.Dimension.RankNullity

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-Order Elastodynamic Flux Operator, 9-Wave Spectrum, and Interface Transmission

Subsection 5.1 and the stationary Rankine–Hugoniot transmission analysis in Subsection 5.2 of
Ha Pham, Florian Faucher, and Hélène Barucq, *Numerical investigation of stabilization in the
Hybridizable Discontinuous Galerkin method for linear anisotropic elastic equation*
(`arXiv:2403.02862v2`).

## Main declarations

- Differential Voigt & first-order system: `FluxIdx`, `elasticStateVec`, `spatialPartial`,
  `voigtDiffOp`, `voigtDiffOpTranspose`, `voigtVecGen_symGrad_eq_voigtDiffOpTranspose`,
  `matDiv_tensorAct_eq_voigtDiffOp`, `fluxMatB`, `fluxMatBx`, `fluxMatBy`, `fluxMatBz`,
  `fluxMatB_eq_sum_dir`, `fluxMatB_mulVec_elasticStateVec`, `fluxDiffOp`, `fluxAdjointMat`,
  `fluxAdjointDiffOp`, `first_order_system_fluxDiffOp`, `fluxDiffOp_dotProduct_eq_adjoint_add_div`.
- Spectrum & diagonalizability:
  `fluxMatB_mulVec_eq_smul_iff`, `fluxMatB_mulVec_eq_zero_iff`,
  `surjective_voigtMatA_mul_voigtDoubleDagger`, `finrank_ker_fluxMatB`, `fluxEigenvalues`,
  `fluxEigenbasisVecs`, `fluxMatB_mulVec_fluxEigenbasisVecs`,
  `linearIndependent_fluxEigenbasisVecs`, `exists_fluxMatB_eigenbasis`,
  `exists_fluxMatB_iso_eigenbasis`.
- Interface jump & errata:
  `rankineHugoniot_stationary_iff`, `rankineHugoniot_outward_sum_iff`,
  `rankineHugoniot_opposite_normals_flips_velocity`, `inte_eq_ani_first_three_counterexample`.
-/

public section

namespace Papers.arxiv_2403_02862

open Matrix Elasticity

/-! ### 1. First-Order Elastodynamic System, Flux Matrix, and Formal Adjoint -/

/-- Block index `Fin 6 ⊕ Fin 3` for
$\mathbf{q} = (\overrightarrow{\boldsymbol{\epsilon}}, \rho \mathbf{v})^t$. -/
abbrev FluxIdx : Type := Fin 6 ⊕ Fin 3

/-- Strain–momentum vector $\mathbf{q} = (\overrightarrow{\boldsymbol{\epsilon}},
\rho \mathbf{v})^t$. -/
def elasticStateVec {R : Type*} [SMul R R] (rho : R) (ε : Matrix (Fin 3) (Fin 3) R)
    (v : Fin 3 → R) : FluxIdx → R := Sum.elim (voigtVecGen ε) (rho • v)

theorem elasticStateVec_def {R : Type*} [SMul R R] (rho : R) (ε : Matrix (Fin 3) (Fin 3) R)
    (v : Fin 3 → R) : elasticStateVec rho ε v = Sum.elim (voigtVecGen ε) (rho • v) := by rfl

@[simp, grind =] theorem elasticStateVec_inl {R : Type*} [SMul R R] (rho : R)
    (ε : Matrix (Fin 3) (Fin 3) R) (v : Fin 3 → R) (J : Fin 6) :
    elasticStateVec rho ε v (Sum.inl J) = voigtVecGen ε J := by rfl

@[simp, grind =] theorem elasticStateVec_inr {R : Type*} [SMul R R] (rho : R)
    (ε : Matrix (Fin 3) (Fin 3) R) (v : Fin 3 → R) (i : Fin 3) :
    elasticStateVec rho ε v (Sum.inr i) = rho • v i := by rfl

/-- Componentwise spatial partial derivative $\partial_I f(x)$ on $\mathbb{R}^3$. -/
noncomputable def spatialPartial {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} (I : Fin 3)
    (f : Space3 → (ι → 𝕜)) (x : Space3) : ι → 𝕜 :=
  fun j ↦ fderiv ℝ (fun y ↦ f y j) x (EuclideanSpace.single I 1)

theorem spatialPartial_def {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} (I : Fin 3)
    (f : Space3 → (ι → 𝕜)) (x : Space3) :
    spatialPartial I f x =
      fun j ↦ fderiv ℝ (fun y ↦ f y j) x (EuclideanSpace.single I 1) := by rfl

@[simp, grind =] theorem spatialPartial_apply {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} (I : Fin 3)
    (f : Space3 → (ι → 𝕜)) (x : Space3) (j : ι) :
    spatialPartial I f x j = fderiv ℝ (fun y ↦ f y j) x (EuclideanSpace.single I 1) := by rfl

/-- Differential Voigt operator $\mathbb{A}(\partial_{\mathbf{x}}) u(x) =
\sum_I \mathbb{A}(\mathbf{e}_I) \partial_I u(x)$. -/
noncomputable def voigtDiffOp {𝕜 : Type*} [RCLike 𝕜] [Invertible (2 : 𝕜)]
    (u : Space3 → (Fin 6 → 𝕜)) (x : Space3) : Fin 3 → 𝕜 :=
  ∑ I : Fin 3, voigtMatA (Pi.single I (1 : 𝕜)) *ᵥ spatialPartial I u x

theorem voigtDiffOp_def {𝕜 : Type*} [RCLike 𝕜] [Invertible (2 : 𝕜)]
    (u : Space3 → (Fin 6 → 𝕜)) (x : Space3) :
    voigtDiffOp u x = ∑ I : Fin 3, voigtMatA (Pi.single I (1 : 𝕜)) *ᵥ spatialPartial I u x := by
  rfl

/-- Transposed differential Voigt operator $\mathbb{A}(\partial_{\mathbf{x}})^t \mathbf{v}(x) =
\sum_I \mathbb{A}(\mathbf{e}_I)^t \partial_I \mathbf{v}(x)$. -/
noncomputable def voigtDiffOpTranspose {𝕜 : Type*} [RCLike 𝕜] [Invertible (2 : 𝕜)]
    (v : Space3 → (Fin 3 → 𝕜)) (x : Space3) : Fin 6 → 𝕜 :=
  ∑ I : Fin 3, (voigtMatA (Pi.single I (1 : 𝕜)))ᵀ *ᵥ spatialPartial I v x

theorem voigtDiffOpTranspose_def {𝕜 : Type*} [RCLike 𝕜] [Invertible (2 : 𝕜)]
    (v : Space3 → (Fin 3 → 𝕜)) (x : Space3) :
    voigtDiffOpTranspose v x =
      ∑ I : Fin 3, (voigtMatA (Pi.single I (1 : 𝕜)))ᵀ *ᵥ spatialPartial I v x := by rfl

/-- Pointwise symmetric-gradient Voigt identity
$\overrightarrow{\nabla^{\mathfrak{s}} \mathbf{v}}(x) =
\mathbb{A}(\partial_{\mathbf{x}})^t \mathbf{v}(x)$. -/
theorem voigtVecGen_symGrad_eq_voigtDiffOpTranspose {𝕜 : Type*} [RCLike 𝕜] [Invertible (2 : 𝕜)]
    (v : Space3 → (Fin 3 → 𝕜)) (x : Space3) :
    voigtVecGen (symGrad v x) = voigtDiffOpTranspose v x := by
  rw [voigtDiffOpTranspose_def]; simp_rw [voigtMatA_transpose_mulVec]
  have hinv2 : (⅟(2 : 𝕜) : 𝕜) = (2 : 𝕜)⁻¹ := invOf_eq_inv (2 : 𝕜)
  ext J
  simp only [voigtVecGen_apply, symGrad_def, Matrix.smul_apply, Matrix.add_apply, transpose_apply,
    vecGrad_apply, Finset.sum_apply, symOuterProd_apply, spatialPartial_apply, Pi.single_apply,
    smul_eq_mul, hinv2, Fin.sum_univ_three]
  fin_cases J <;>
    simp [Elasticity.voigtIdx_zero, Elasticity.voigtIdx_one, Elasticity.voigtIdx_two,
      Elasticity.voigtIdx_three, Elasticity.voigtIdx_four, Elasticity.voigtIdx_five] <;> ring

/-- Pointwise stress-divergence Voigt identity for constant stiffness $\mathbf{C}$:
$\nabla \cdot (\mathbf{C}\boldsymbol{\epsilon})(x) =
\sum_I \mathbb{A}(\mathbf{e}_I) ({}^\dagger\overset{=}{\mathbf{C}}{}^\dagger
\partial_I \overrightarrow{\boldsymbol{\epsilon}}(x))$. -/
theorem matDiv_tensorAct_eq_voigtDiffOp {𝕜 : Type*} [RCLike 𝕜] [Invertible (2 : 𝕜)]
    {C : FourthOrderGen 𝕜} (hC : IsElasticSymm C) {ε : Space3 → Matrix (Fin 3) (Fin 3) 𝕜}
    (hε_symm : ∀ y, (ε y).IsSymm) {x : Space3}
    (hε_diff : ∀ k l : Fin 3, DifferentiableAt ℝ (fun y ↦ ε y k l) x) :
    matDiv (fun y ↦ tensorAct C (ε y)) x =
      ∑ I : Fin 3, voigtMatA (Pi.single I (1 : 𝕜)) *ᵥ
        (voigtDoubleDagger C *ᵥ spatialPartial I (fun y ↦ voigtVecGen (ε y)) x) := by
  let dε : Fin 3 → Matrix (Fin 3) (Fin 3) 𝕜 := fun I ↦
    Matrix.of fun k l ↦ fderiv ℝ (fun y ↦ ε y k l) x (EuclideanSpace.single I 1)
  have hdε_symm : ∀ I : Fin 3, (dε I).IsSymm := fun I ↦ by
    ext k l; simp only [dε, transpose_apply, of_apply]
    rw [show (fun y ↦ ε y l k) = (fun y ↦ ε y k l) from funext fun y ↦ (hε_symm y).apply k l]
  have hsp : ∀ I : Fin 3,
      spatialPartial I (fun y ↦ voigtVecGen (ε y)) x = voigtVecGen (dε I) := fun I ↦ by
    ext J; simp [dε, spatialPartial_apply, voigtVecGen_apply]
  have hterm : ∀ I : Fin 3,
      voigtMatA (Pi.single I (1 : 𝕜)) *ᵥ (voigtDoubleDagger C *ᵥ voigtVecGen (dε I)) =
        tensorAct C (dε I) *ᵥ Pi.single I 1 := fun I ↦ by
    rw [mulVec_mulVec, voigtDoubleDagger_def, Matrix.mul_assoc, ← Matrix.mul_assoc (voigtMatA _),
      ← voigtMatADagger_def, ← mulVec_mulVec, ← (voigtVecGen_tensorAct hC (hdε_symm I)).1,
      ← mulVec_eq_voigtMatADagger_mulVec (isSymm_tensorAct hC (dε I))]
  simp_rw [hsp, hterm]; ext i; rw [matDiv_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hf : HasFDerivAt (fun y ↦ tensorAct C (ε y) i I)
      (∑ k : Fin 3, ∑ l : Fin 3, C i I k l • fderiv ℝ (fun y ↦ ε y k l) x) x := by
    simp only [tensorAct_apply]
    exact HasFDerivAt.fun_sum fun k _ ↦
      HasFDerivAt.fun_sum fun l _ ↦ (hε_diff k l).hasFDerivAt.const_mul (C i I k l)
  rw [hf.fderiv]; simp [dε, mulVec, dotProduct, Pi.single_apply]

/-- The $9 \times 9$ elastodynamic directional flux matrix
$\mathfrak{B}(\boldsymbol{\nu}) = -\begin{pmatrix} 0 & \rho^{-1}\mathbb{A}^t(\boldsymbol{\nu}) \\
\mathbb{A}(\boldsymbol{\nu}){}^\dagger\overset{=}{\mathbf{C}}{}^\dagger & 0 \end{pmatrix}$. -/
noncomputable def fluxMatB {K : Type*} [Field K] [Invertible (2 : K)] (rho : K)
    (C : FourthOrderGen K) (ν : Fin 3 → K) : Matrix FluxIdx FluxIdx K :=
  -Matrix.fromBlocks 0 (rho⁻¹ • (voigtMatA ν)ᵀ) (voigtMatA ν * voigtDoubleDagger C) 0

theorem fluxMatB_def {K : Type*} [Field K] [Invertible (2 : K)] (rho : K)
    (C : FourthOrderGen K) (ν : Fin 3 → K) :
    fluxMatB rho C ν =
      -Matrix.fromBlocks 0 (rho⁻¹ • (voigtMatA ν)ᵀ) (voigtMatA ν * voigtDoubleDagger C) 0 := by rfl

/-- Elementary $x$-directional flux matrix $\mathfrak{B}_x = \mathfrak{B}(\mathbf{e}_x)$. -/
noncomputable def fluxMatBx {K : Type*} [Field K] [Invertible (2 : K)] (rho : K)
    (C : FourthOrderGen K) : Matrix FluxIdx FluxIdx K := fluxMatB rho C (Pi.single 0 1)

theorem fluxMatBx_def {K : Type*} [Field K] [Invertible (2 : K)] (rho : K)
    (C : FourthOrderGen K) : fluxMatBx rho C = fluxMatB rho C (Pi.single 0 1) := by rfl

/-- Elementary $y$-directional flux matrix $\mathfrak{B}_y = \mathfrak{B}(\mathbf{e}_y)$. -/
noncomputable def fluxMatBy {K : Type*} [Field K] [Invertible (2 : K)] (rho : K)
    (C : FourthOrderGen K) : Matrix FluxIdx FluxIdx K := fluxMatB rho C (Pi.single 1 1)

theorem fluxMatBy_def {K : Type*} [Field K] [Invertible (2 : K)] (rho : K)
    (C : FourthOrderGen K) : fluxMatBy rho C = fluxMatB rho C (Pi.single 1 1) := by rfl

/-- Elementary $z$-directional flux matrix $\mathfrak{B}_z = \mathfrak{B}(\mathbf{e}_z)$. -/
noncomputable def fluxMatBz {K : Type*} [Field K] [Invertible (2 : K)] (rho : K)
    (C : FourthOrderGen K) : Matrix FluxIdx FluxIdx K := fluxMatB rho C (Pi.single 2 1)

theorem fluxMatBz_def {K : Type*} [Field K] [Invertible (2 : K)] (rho : K)
    (C : FourthOrderGen K) : fluxMatBz rho C = fluxMatB rho C (Pi.single 2 1) := by rfl

private theorem voigtMatA_linear_add {R : Type*} [CommRing R] [Invertible (2 : R)]
    (ξ₁ ξ₂ : Fin 3 → R) : voigtMatA (ξ₁ + ξ₂) = voigtMatA ξ₁ + voigtMatA ξ₂ := by
  simp only [voigtMatA_def, Pi.add_apply, add_smul]; abel

private theorem voigtMatA_linear_smul {R : Type*} [CommRing R] [Invertible (2 : R)]
    (a : R) (ξ : Fin 3 → R) : voigtMatA (a • ξ) = a • voigtMatA ξ := by
  simp only [voigtMatA_def, Pi.smul_apply, smul_eq_mul, ← smul_smul, smul_add]

/-- Oddness $\mathfrak{B}(-\boldsymbol{\nu}) = -\mathfrak{B}(\boldsymbol{\nu})$. -/
@[simp] theorem fluxMatB_neg {K : Type*} [Field K] [Invertible (2 : K)] (rho : K)
    (C : FourthOrderGen K) (ν : Fin 3 → K) :
    fluxMatB rho C (-ν) = -fluxMatB rho C ν := by
  rw [show -ν = (-1 : K) • ν by ext i; simp, fluxMatB_def, voigtMatA_linear_smul]
  ext (a | a) (b | b) <;> simp [fluxMatB_def, fromBlocks]

/-- Directional linearity $\mathfrak{B}(\boldsymbol{\nu}) = \sum_I \nu_I \mathfrak{B}(\mathbf{e}_I)
= \nu_x \mathfrak{B}_x + \nu_y \mathfrak{B}_y + \nu_z \mathfrak{B}_z$. -/
theorem fluxMatB_eq_sum_dir {K : Type*} [Field K] [Invertible (2 : K)] (rho : K)
    (C : FourthOrderGen K) (ν : Fin 3 → K) :
    fluxMatB rho C ν = ∑ I : Fin 3, ν I • fluxMatB rho C (Pi.single I 1) ∧
      ∑ I : Fin 3, ν I • fluxMatB rho C (Pi.single I 1) =
        ν 0 • fluxMatBx rho C + ν 1 • fluxMatBy rho C + ν 2 • fluxMatBz rho C := by
  have hsum : ∑ I : Fin 3, ν I • fluxMatB rho C (Pi.single I 1) =
      ν 0 • fluxMatBx rho C + ν 1 • fluxMatBy rho C + ν 2 • fluxMatBz rho C := by
    rw [Fin.sum_univ_three, fluxMatBx_def, fluxMatBy_def, fluxMatBz_def]
  refine ⟨?_, hsum⟩
  have hν : ν = ν 0 • Pi.single 0 1 + ν 1 • Pi.single 1 1 + ν 2 • Pi.single 2 1 := by
    ext i; fin_cases i <;> simp
  rw [hsum, fluxMatBx_def, fluxMatBy_def, fluxMatBz_def]
  conv_lhs => rw [hν]
  simp only [fluxMatB_def, voigtMatA_linear_add, voigtMatA_linear_smul]
  ext (a | a) (b | b) <;> simp [fromBlocks, Matrix.add_mul, Matrix.smul_mul] <;> ring

/-- Block action of $\mathfrak{B}(\boldsymbol{\nu})$ on $(\mathbf{e}, \mathbf{m})$. -/
theorem fluxMatB_mulVec_elim {K : Type*} [Field K] [Invertible (2 : K)] (rho : K)
    (C : FourthOrderGen K) (ν : Fin 3 → K) (e : Fin 6 → K) (m : Fin 3 → K) :
    fluxMatB rho C ν *ᵥ Sum.elim e m =
      -Sum.elim (rho⁻¹ • ((voigtMatA ν)ᵀ *ᵥ m)) ((voigtMatA ν * voigtDoubleDagger C) *ᵥ e) := by
  rw [fluxMatB_def, neg_mulVec, fromBlocks_mulVec]; simp [smul_mulVec]

/-- Action of $\mathfrak{B}(\boldsymbol{\nu})$ on
$\mathbf{q} = (\overrightarrow{\boldsymbol{\epsilon}}, \rho \mathbf{v})^t$:
$\mathfrak{B}(\boldsymbol{\nu})\mathbf{q} =
-(\mathbb{A}^t(\boldsymbol{\nu})\mathbf{v},
(\mathbf{C}\boldsymbol{\epsilon})\boldsymbol{\nu})^t$. -/
theorem fluxMatB_mulVec_elasticStateVec {K : Type*} [Field K] [Invertible (2 : K)] {rho : K}
    (hrho : rho ≠ 0) {C : FourthOrderGen K} (hC : IsElasticSymm C) (ν : Fin 3 → K)
    {ε : Matrix (Fin 3) (Fin 3) K} (hε : ε.IsSymm) (v : Fin 3 → K) :
    fluxMatB rho C ν *ᵥ elasticStateVec rho ε v =
      -Sum.elim ((voigtMatA ν)ᵀ *ᵥ v) (tensorAct C ε *ᵥ ν) := by
  rw [elasticStateVec_def, fluxMatB_mulVec_elim, mulVec_smul, smul_smul, inv_mul_cancel₀ hrho,
    one_smul, voigtDoubleDagger_def, Matrix.mul_assoc, ← Matrix.mul_assoc (voigtMatA ν),
    ← voigtMatADagger_def, ← mulVec_mulVec, ← (voigtVecGen_tensorAct hC hε).1,
    ← mulVec_eq_voigtMatADagger_mulVec (isSymm_tensorAct hC ε)]

/-- Differential flux operator $\mathfrak{B}(\partial_{\mathbf{x}})\mathbf{q}(x) =
\sum_I \mathfrak{B}(\mathbf{e}_I) \partial_I \mathbf{q}(x)$. -/
noncomputable def fluxDiffOp {𝕜 : Type*} [RCLike 𝕜] [Invertible (2 : 𝕜)] (rho : 𝕜)
    (C : FourthOrderGen 𝕜) (q : Space3 → (FluxIdx → 𝕜)) (x : Space3) : FluxIdx → 𝕜 :=
  ∑ I : Fin 3, fluxMatB rho C (Pi.single I (1 : 𝕜)) *ᵥ spatialPartial I q x

theorem fluxDiffOp_def {𝕜 : Type*} [RCLike 𝕜] [Invertible (2 : 𝕜)] (rho : 𝕜)
    (C : FourthOrderGen 𝕜) (q : Space3 → (FluxIdx → 𝕜)) (x : Space3) :
    fluxDiffOp rho C q x =
      ∑ I : Fin 3, fluxMatB rho C (Pi.single I (1 : 𝕜)) *ᵥ spatialPartial I q x := by rfl

/-- First-order Voigt system identity: for constant $\rho \neq 0$ and
$\mathbf{C} \in \mathcal{S}_4$,
$\mathfrak{B}(\partial_{\mathbf{x}})(\overrightarrow{\boldsymbol{\epsilon}}, \rho \mathbf{v})^t =
-(\overrightarrow{\nabla^{\mathfrak{s}}\mathbf{v}},
\nabla \cdot (\mathbf{C}\boldsymbol{\epsilon}))^t$. -/
theorem first_order_system_fluxDiffOp {𝕜 : Type*} [RCLike 𝕜] [Invertible (2 : 𝕜)] {rho : 𝕜}
    (hrho : rho ≠ 0) {C : FourthOrderGen 𝕜} (hC : IsElasticSymm C)
    {ε : Space3 → Matrix (Fin 3) (Fin 3) 𝕜} (hε_symm : ∀ y, (ε y).IsSymm)
    {v : Space3 → (Fin 3 → 𝕜)} {x : Space3}
    (hε_diff : ∀ k l : Fin 3, DifferentiableAt ℝ (fun y ↦ ε y k l) x)
    (hv_diff : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ v y i) x) :
    fluxDiffOp rho C (fun y ↦ elasticStateVec rho (ε y) (v y)) x =
      -Sum.elim (voigtVecGen (symGrad v x)) (matDiv (fun y ↦ tensorAct C (ε y)) x) := by
  have hsp : ∀ I : Fin 3, spatialPartial I (fun y ↦ elasticStateVec rho (ε y) (v y)) x =
      Sum.elim (spatialPartial I (fun y ↦ voigtVecGen (ε y)) x)
        (rho • spatialPartial I v x) := fun I ↦ by
    ext (J | i); · rfl
    · simp only [spatialPartial_apply, elasticStateVec_inr, Sum.elim_inr, Pi.smul_apply,
        smul_eq_mul]
      rw [((hv_diff i).hasFDerivAt.const_mul rho).fderiv, smul_apply, smul_eq_mul]
  rw [fluxDiffOp_def, voigtVecGen_symGrad_eq_voigtDiffOpTranspose, voigtDiffOpTranspose_def,
    matDiv_tensorAct_eq_voigtDiffOp hC hε_symm hε_diff]
  simp_rw [hsp, fluxMatB_mulVec_elim, mulVec_smul, smul_smul, inv_mul_cancel₀ hrho, one_smul,
    ← mulVec_mulVec]
  ext (J | i) <;> simp

/-- Directional formal adjoint matrix $\mathfrak{B}^{\mathrm{ad}}(\boldsymbol{\nu}) =
\begin{pmatrix} 0 & {}^\dagger\overset{=}{\mathbf{C}}{}^\dagger \mathbb{A}^t(\boldsymbol{\nu}) \\
\rho^{-1}\mathbb{A}(\boldsymbol{\nu}) & 0 \end{pmatrix}$. -/
noncomputable def fluxAdjointMat {K : Type*} [Field K] [Invertible (2 : K)] (rho : K)
    (C : FourthOrderGen K) (ν : Fin 3 → K) : Matrix FluxIdx FluxIdx K :=
  Matrix.fromBlocks 0 (voigtDoubleDagger C * (voigtMatA ν)ᵀ) (rho⁻¹ • voigtMatA ν) 0

theorem fluxAdjointMat_def {K : Type*} [Field K] [Invertible (2 : K)] (rho : K)
    (C : FourthOrderGen K) (ν : Fin 3 → K) :
    fluxAdjointMat rho C ν =
      Matrix.fromBlocks 0 (voigtDoubleDagger C * (voigtMatA ν)ᵀ) (rho⁻¹ • voigtMatA ν) 0 := by rfl

/-- Formal adjoint differential operator
$\mathfrak{B}^{\mathrm{ad}}(\partial_{\mathbf{x}})\boldsymbol{\varphi}(x) =
\sum_I \mathfrak{B}^{\mathrm{ad}}(\mathbf{e}_I) \partial_I \boldsymbol{\varphi}(x)$. -/
noncomputable def fluxAdjointDiffOp {𝕜 : Type*} [RCLike 𝕜] [Invertible (2 : 𝕜)] (rho : 𝕜)
    (C : FourthOrderGen 𝕜) (φ : Space3 → (FluxIdx → 𝕜)) (x : Space3) : FluxIdx → 𝕜 :=
  ∑ I : Fin 3, fluxAdjointMat rho C (Pi.single I (1 : 𝕜)) *ᵥ spatialPartial I φ x

theorem fluxAdjointDiffOp_def {𝕜 : Type*} [RCLike 𝕜] [Invertible (2 : 𝕜)] (rho : 𝕜)
    (C : FourthOrderGen 𝕜) (φ : Space3 → (FluxIdx → 𝕜)) (x : Space3) :
    fluxAdjointDiffOp rho C φ x =
      ∑ I : Fin 3, fluxAdjointMat rho C (Pi.single I (1 : 𝕜)) *ᵥ spatialPartial I φ x := by rfl

/-- Under `IsElasticSymm C`, $\mathfrak{B}^{\mathrm{ad}}(\boldsymbol{\nu}) =
-(\mathfrak{B}(\boldsymbol{\nu}))^t$. -/
theorem fluxAdjointMat_eq_neg_transpose {K : Type*} [Field K] [Invertible (2 : K)] (rho : K)
    {C : FourthOrderGen K} (hC : IsElasticSymm C) (ν : Fin 3 → K) :
    fluxAdjointMat rho C ν = -(fluxMatB rho C ν)ᵀ := by
  rw [fluxMatB_def, fluxAdjointMat_def, transpose_neg, neg_neg, fromBlocks_transpose,
    transpose_smul, transpose_transpose, transpose_mul, (isSymm_voigtDoubleDagger hC).eq]
  simp only [transpose_zero]

/-- Pointwise divergence and boundary-trace identities underlying integration by parts of
$\mathfrak{B}(\partial_{\mathbf{x}})$. -/
theorem fluxDiffOp_dotProduct_eq_adjoint_add_div {𝕜 : Type*} [RCLike 𝕜] [Invertible (2 : 𝕜)]
    (rho : 𝕜) {C : FourthOrderGen 𝕜} (hC : IsElasticSymm C) {q φ : Space3 → (FluxIdx → 𝕜)}
    {x : Space3} (hq : ∀ a : FluxIdx, DifferentiableAt ℝ (fun y ↦ q y a) x)
    (hφ : ∀ a : FluxIdx, DifferentiableAt ℝ (fun y ↦ φ y a) x) (ν : Fin 3 → 𝕜) :
    fluxDiffOp rho C q x ⬝ᵥ φ x =
        q x ⬝ᵥ fluxAdjointDiffOp rho C φ x +
          ∑ I : Fin 3, fderiv ℝ
            (fun y ↦ (fluxMatB rho C (Pi.single I (1 : 𝕜)) *ᵥ q y) ⬝ᵥ φ y) x
            (EuclideanSpace.single I 1) ∧
      ∑ I : Fin 3, ν I * ((fluxMatB rho C (Pi.single I (1 : 𝕜)) *ᵥ q x) ⬝ᵥ φ x) =
        (fluxMatB rho C ν *ᵥ q x) ⬝ᵥ φ x := by
  refine ⟨?_, ?_⟩
  · rw [fluxDiffOp_def, fluxAdjointDiffOp_def, sum_dotProduct, dotProduct_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    set B := fluxMatB rho C (Pi.single I (1 : 𝕜))
    rw [fluxAdjointMat_eq_neg_transpose rho hC (Pi.single I (1 : 𝕜)), neg_mulVec, dotProduct_neg,
      dotProduct_mulVec, vecMul_transpose]
    have hBq : ∀ a : FluxIdx,
        HasFDerivAt (fun y ↦ (B *ᵥ q y) a) (∑ b : FluxIdx, B a b • fderiv ℝ (fun y ↦ q y b) x) x :=
      fun a ↦ by
        simp only [mulVec, dotProduct]
        exact HasFDerivAt.fun_sum fun b _ ↦ (hq b).hasFDerivAt.const_mul (B a b)
    have hprod : HasFDerivAt (fun y ↦ (B *ᵥ q y) ⬝ᵥ φ y)
        (∑ a : FluxIdx, ((B *ᵥ q x) a • fderiv ℝ (fun y ↦ φ y a) x +
          φ x a • ∑ b : FluxIdx, B a b • fderiv ℝ (fun y ↦ q y b) x)) x := by
      simp only [dotProduct]
      exact HasFDerivAt.fun_sum fun a _ ↦ (hBq a).mul (hφ a).hasFDerivAt
    have hval : fderiv ℝ (fun y ↦ (B *ᵥ q y) ⬝ᵥ φ y) x (EuclideanSpace.single I 1) =
        (B *ᵥ spatialPartial I q x) ⬝ᵥ φ x + (B *ᵥ q x) ⬝ᵥ spatialPartial I φ x := by
      rw [hprod.fderiv]
      simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, dotProduct, mulVec,
        spatialPartial_apply, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hcomm : ∑ b : FluxIdx, φ x a * (B a b * fderiv ℝ (fun y ↦ q y b) x
          (EuclideanSpace.single I 1)) = (∑ b : FluxIdx, B a b * fderiv ℝ (fun y ↦ q y b) x
          (EuclideanSpace.single I 1)) * φ x a := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hcomm]; ring
    rw [hval]; ring
  · conv_rhs => rw [(fluxMatB_eq_sum_dir rho C ν).1]
    rw [sum_mulVec, sum_dotProduct]
    exact Finset.sum_congr rfl fun I _ ↦ by rw [smul_mulVec, smul_dotProduct, smul_eq_mul]

/-! ### 2. Eigenpairs, Kernel Dimension, and 9-Wave Spectrum -/

/-- Nonzero eigenpair equivalence: for $\rho \neq 0$ and $\alpha \neq 0$,
$\mathfrak{B}(\boldsymbol{\nu})(\mathbf{e}, \mathbf{w})^t = \alpha (\mathbf{e}, \mathbf{w})^t$ holds
if and only if $\mathbf{e} = -(\rho \alpha)^{-1}\mathbb{A}^t(\boldsymbol{\nu})\mathbf{w}$ and
$\boldsymbol{\Gamma}(\boldsymbol{\nu})\mathbf{w} = (\rho \alpha^2)\mathbf{w}$. -/
theorem fluxMatB_mulVec_eq_smul_iff {K : Type*} [Field K] [Invertible (2 : K)] {rho : K}
    (hrho : rho ≠ 0) {C : FourthOrderGen K} (hC : IsElasticSymm C) (ν : Fin 3 → K)
    {α : K} (hα : α ≠ 0) (e : Fin 6 → K) (w : Fin 3 → K) :
    fluxMatB rho C ν *ᵥ Sum.elim e w = α • Sum.elim e w ↔
      e = -(rho * α)⁻¹ • ((voigtMatA ν)ᵀ *ᵥ w) ∧
        kelvinChristoffel C ν *ᵥ w = (rho * α ^ 2) • w := by
  rw [fluxMatB_mulVec_elim]
  constructor
  · intro h
    have hinl : -(rho⁻¹ • ((voigtMatA ν)ᵀ *ᵥ w)) = α • e := funext fun J ↦ congr_fun h (Sum.inl J)
    have hinr : -((voigtMatA ν * voigtDoubleDagger C) *ᵥ e) = α • w :=
      funext fun i ↦ congr_fun h (Sum.inr i)
    have he : e = -(rho * α)⁻¹ • ((voigtMatA ν)ᵀ *ᵥ w) := by
      have h1 := congrArg (α⁻¹ • ·) hinl
      rw [smul_smul, inv_mul_cancel₀ hα, one_smul] at h1
      rw [← h1, smul_neg, smul_smul, ← _root_.mul_inv_rev, ← neg_smul]
    refine ⟨he, ?_⟩
    rw [he, neg_smul, mulVec_neg, neg_neg, mulVec_smul, mulVec_mulVec,
      ← (kelvinChristoffel_eq_voigt hC ν).1] at hinr
    have h2 := congrArg ((rho * α) • ·) hinr
    rw [smul_smul, mul_inv_cancel₀ (mul_ne_zero hrho hα), one_smul, smul_smul] at h2
    convert h2 using 2; ring
  · rintro ⟨rfl, hkc⟩
    ext (J | i)
    · simp only [Pi.neg_apply, Sum.elim_inl, Pi.smul_apply, smul_eq_mul]; field_simp [hrho, hα]
    · have hinr : -((voigtMatA ν * voigtDoubleDagger C) *ᵥ
          (-(rho * α)⁻¹ • ((voigtMatA ν)ᵀ *ᵥ w))) = α • w := by
        rw [neg_smul, mulVec_neg, neg_neg, mulVec_smul, mulVec_mulVec,
          ← (kelvinChristoffel_eq_voigt hC ν).1, hkc, smul_smul]
        congr 1; field_simp [hrho, hα]
      exact congr_fun hinr i

/-- Kernel characterization: for $\rho \neq 0$ and $\boldsymbol{\nu} \neq 0$,
$\mathfrak{B}(\boldsymbol{\nu})(\mathbf{e}, \mathbf{w})^t = 0$ holds if and only if $\mathbf{w} = 0$
and $(\mathbb{A}(\boldsymbol{\nu}){}^\dagger\overset{=}{\mathbf{C}}{}^\dagger)\mathbf{e} = 0$. -/
theorem fluxMatB_mulVec_eq_zero_iff {K : Type*} [Field K] [Invertible (2 : K)] {rho : K}
    (hrho : rho ≠ 0) (C : FourthOrderGen K) {ν : Fin 3 → K} (hν : ν ≠ 0)
    (e : Fin 6 → K) (w : Fin 3 → K) :
    fluxMatB rho C ν *ᵥ Sum.elim e w = 0 ↔
      w = 0 ∧ (voigtMatA ν * voigtDoubleDagger C) *ᵥ e = 0 := by
  rw [fluxMatB_mulVec_elim, neg_eq_zero]
  constructor
  · intro h
    have hinl : rho⁻¹ • ((voigtMatA ν)ᵀ *ᵥ w) = 0 := funext fun J ↦ congr_fun h (Sum.inl J)
    have hinr : (voigtMatA ν * voigtDoubleDagger C) *ᵥ e = 0 :=
      funext fun i ↦ congr_fun h (Sum.inr i)
    have hAw : (voigtMatA ν)ᵀ *ᵥ w = 0 := by
      have h1 := congrArg (rho • ·) hinl
      rwa [smul_smul, mul_inv_cancel₀ hrho, one_smul, smul_zero] at h1
    rw [voigtMatA_transpose_mulVec] at hAw
    have hm := congrArg voigtMatGen hAw
    rw [voigtMatGen_voigtVecGen (isSymm_symOuterProd ν w)] at hm
    exact ⟨(symOuterProd_eq_zero_iff hν w).mp (hm.trans (by ext i j; simp)), hinr⟩
  · rintro ⟨rfl, he⟩; ext (J | i); exacts [by simp, congr_fun he i]

private theorem finrank_ker_voigtMatA_of_surj {M : Matrix (Fin 3) (Fin 6) ℝ}
    (hsurj : Function.Surjective (Matrix.toLin' M)) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' M)) = 3 := by
  have hrn := Submodule.finrank_quotient_add_finrank (LinearMap.ker (Matrix.toLin' M))
  rw [LinearEquiv.finrank_eq ((Matrix.toLin' M).quotKerEquivOfSurjective hsurj)] at hrn
  simp only [Module.finrank_fin_fun] at hrn
  omega

/-- Surjectivity of $\mathbb{A}(\boldsymbol{\nu}){}^\dagger\overset{=}{\mathbf{C}}{}^\dagger :
\mathbb{R}^6 \to \mathbb{R}^3$ for `IsHookePosDef C` and $\boldsymbol{\nu} \neq 0$. -/
theorem surjective_voigtMatA_mul_voigtDoubleDagger {C : Elasticity.FourthOrderTensor (Fin 3)}
    (hC : IsHookePosDef C) {ν : Fin 3 → ℝ} (hν : ν ≠ 0) :
    Function.Surjective (Matrix.toLin' (voigtMatA ν * voigtDoubleDagger C)) := fun y ↦
  let hsym : IsElasticSymm C := isElasticSymm_real_iff.mpr (isHookePosDef_def C ▸ hC).1
  let hu := (posDef_kelvinChristoffel hC hν).isUnit
  ⟨(voigtMatA ν)ᵀ *ᵥ ((kelvinChristoffel C ν)⁻¹ *ᵥ y), by
    rw [toLin'_apply, mulVec_mulVec, ← (kelvinChristoffel_eq_voigt hsym ν).1, mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp hu), one_mulVec]⟩

/-- For $\rho \neq 0$, `IsHookePosDef C`, and $\boldsymbol{\nu} \neq 0$, the stationary kernel of
$\mathfrak{B}(\boldsymbol{\nu})$ has dimension $3$. -/
theorem finrank_ker_fluxMatB {rho : ℝ} (hrho : rho ≠ 0) {C : Elasticity.FourthOrderTensor (Fin 3)}
    (hC : IsHookePosDef C) {ν : Fin 3 → ℝ} (hν : ν ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (fluxMatB rho C ν))) = 3 := by
  have hkerL := finrank_ker_voigtMatA_of_surj (surjective_voigtMatA_mul_voigtDoubleDagger hC hν)
  let L := Matrix.toLin' (voigtMatA ν * voigtDoubleDagger C)
  let eKer : LinearMap.ker L ≃ₗ[ℝ] LinearMap.ker (Matrix.toLin' (fluxMatB rho C ν)) :=
    { toFun := fun z ↦ ⟨Sum.elim z.1 0, by
        rw [LinearMap.mem_ker, toLin'_apply]
        exact (fluxMatB_mulVec_eq_zero_iff hrho C hν z.1 0).mpr ⟨rfl, z.2⟩⟩
      map_add' := fun _ _ ↦ by ext (J | i) <;> simp
      map_smul' := fun _ _ ↦ by ext (J | i) <;> simp
      invFun := fun q ↦ ⟨q.1 ∘ Sum.inl, by
        have hmem := q.2
        rw [LinearMap.mem_ker, toLin'_apply,
          show q.1 = Sum.elim (q.1 ∘ Sum.inl) (q.1 ∘ Sum.inr) by ext (J | i) <;> rfl,
          fluxMatB_mulVec_eq_zero_iff hrho C hν] at hmem
        exact hmem.2⟩
      left_inv := fun _ ↦ by ext J; rfl
      right_inv := fun q ↦ by
        have hmem := q.2
        rw [LinearMap.mem_ker, toLin'_apply,
          show q.1 = Sum.elim (q.1 ∘ Sum.inl) (q.1 ∘ Sum.inr) by ext (J | i) <;> rfl,
          fluxMatB_mulVec_eq_zero_iff hrho C hν] at hmem
        ext (J | i); exacts [rfl, (congr_fun hmem.1 i).symm] }
  rw [← eKer.finrank_eq, hkerL]

/-- Ordered 9-tuple $(-c_0, -c_1, -c_2, 0, 0, 0, c_2, c_1, c_0)$ of eigenvalues of
$\mathfrak{B}(\boldsymbol{\nu})$. -/
def fluxEigenvalues (c : Fin 3 → ℝ) : Fin 9 → ℝ := ![-c 0, -c 1, -c 2, 0, 0, 0, c 2, c 1, c 0]

theorem fluxEigenvalues_def (c : Fin 3 → ℝ) :
    fluxEigenvalues c = ![-c 0, -c 1, -c 2, 0, 0, 0, c 2, c 1, c 0] := by rfl

/-- Explicit 9-element family of eigenvectors of $\mathfrak{B}(\boldsymbol{\nu})$. -/
noncomputable def fluxEigenbasisVecs (rho : ℝ) (ν : Fin 3 → ℝ) (c : Fin 3 → ℝ)
    (w : Fin 3 → (Fin 3 → ℝ)) (z : Fin 3 → (Fin 6 → ℝ)) : Fin 9 → (FluxIdx → ℝ) :=
  ![Sum.elim ((c 0)⁻¹ • ((voigtMatA ν)ᵀ *ᵥ w 0)) (rho • w 0),
    Sum.elim ((c 1)⁻¹ • ((voigtMatA ν)ᵀ *ᵥ w 1)) (rho • w 1),
    Sum.elim ((c 2)⁻¹ • ((voigtMatA ν)ᵀ *ᵥ w 2)) (rho • w 2),
    Sum.elim (z 0) 0, Sum.elim (z 1) 0, Sum.elim (z 2) 0,
    Sum.elim (-(c 2)⁻¹ • ((voigtMatA ν)ᵀ *ᵥ w 2)) (rho • w 2),
    Sum.elim (-(c 1)⁻¹ • ((voigtMatA ν)ᵀ *ᵥ w 1)) (rho • w 1),
    Sum.elim (-(c 0)⁻¹ • ((voigtMatA ν)ᵀ *ᵥ w 0)) (rho • w 0)]

/-- Each vector in `fluxEigenbasisVecs` is an eigenvector of $\mathfrak{B}(\boldsymbol{\nu})$ with
eigenvalue `fluxEigenvalues c m`. -/
theorem fluxMatB_mulVec_fluxEigenbasisVecs {rho : ℝ} (hrho : rho ≠ 0)
    {C : Elasticity.FourthOrderTensor (Fin 3)} (hC : IsElasticSymm C) {ν : Fin 3 → ℝ}
    (hν : ν ≠ 0) {c : Fin 3 → ℝ} (hc : ∀ k, c k ≠ 0) {w : Fin 3 → (Fin 3 → ℝ)}
    (hw : ∀ k, kelvinChristoffel C ν *ᵥ w k = (rho * (c k) ^ 2) • w k)
    {z : Fin 3 → (Fin 6 → ℝ)} (hz : ∀ k, (voigtMatA ν * voigtDoubleDagger C) *ᵥ z k = 0)
    (m : Fin 9) :
    fluxMatB rho C ν *ᵥ fluxEigenbasisVecs rho ν c w z m =
      fluxEigenvalues c m • fluxEigenbasisVecs rho ν c w z m := by
  have hpos : ∀ k : Fin 3,
      fluxMatB rho C ν *ᵥ Sum.elim (-(c k)⁻¹ • ((voigtMatA ν)ᵀ *ᵥ w k)) (rho • w k) =
        c k • Sum.elim (-(c k)⁻¹ • ((voigtMatA ν)ᵀ *ᵥ w k)) (rho • w k) := fun k ↦ by
    rw [fluxMatB_mulVec_eq_smul_iff hrho hC ν (hc k)]
    refine ⟨?_, by rw [mulVec_smul, hw k, smul_smul, smul_smul]; ring_nf⟩
    rw [mulVec_smul, smul_smul]
    ext J; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hrho, hc k]
  have hneg : ∀ k : Fin 3,
      fluxMatB rho C ν *ᵥ Sum.elim ((c k)⁻¹ • ((voigtMatA ν)ᵀ *ᵥ w k)) (rho • w k) =
        (-c k) • Sum.elim ((c k)⁻¹ • ((voigtMatA ν)ᵀ *ᵥ w k)) (rho • w k) := fun k ↦ by
    rw [fluxMatB_mulVec_eq_smul_iff hrho hC ν (neg_ne_zero.mpr (hc k))]
    refine ⟨?_, by rw [mulVec_smul, hw k, smul_smul, smul_smul]; ring_nf⟩
    rw [mulVec_smul, smul_smul]
    ext J; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hrho, hc k]
  have hzero : ∀ k : Fin 3, fluxMatB rho C ν *ᵥ Sum.elim (z k) 0 = 0 := fun k ↦
    (fluxMatB_mulVec_eq_zero_iff hrho C hν (z k) 0).mpr ⟨rfl, hz k⟩
  fin_cases m <;> first
    | exact hneg _
    | exact hpos _
    | (dsimp [fluxEigenbasisVecs, fluxEigenvalues]; rw [hzero _, zero_smul])

private theorem sum_fin_nine {M : Type*} [AddCommGroup M] (f : Fin 9 → M) :
    ∑ m : Fin 9, f m = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_eight]; dsimp; abel

/-- Linear independence of the 9 eigenvectors `fluxEigenbasisVecs` whenever `w` and `z` are
linearly independent and $\rho \neq 0$, $c_k \neq 0$ (including coalescing wave speeds). -/
theorem linearIndependent_fluxEigenbasisVecs {rho : ℝ} (hrho : rho ≠ 0)
    {C : Elasticity.FourthOrderTensor (Fin 3)} (hC : IsElasticSymm C) (ν : Fin 3 → ℝ)
    {c : Fin 3 → ℝ} (hc : ∀ k, c k ≠ 0) {w : Fin 3 → (Fin 3 → ℝ)} (hw_li : LinearIndependent ℝ w)
    (hw : ∀ k, kelvinChristoffel C ν *ᵥ w k = (rho * (c k) ^ 2) • w k)
    {z : Fin 3 → (Fin 6 → ℝ)} (hz_li : LinearIndependent ℝ z)
    (hz : ∀ k, (voigtMatA ν * voigtDoubleDagger C) *ᵥ z k = 0) :
    LinearIndependent ℝ (fluxEigenbasisVecs rho ν c w z) := by
  rw [Fintype.linearIndependent_iff]; intro g hg; rw [sum_fin_nine] at hg
  have hinr : ∑ k : Fin 3, (![g 0 + g 8, g 1 + g 7, g 2 + g 6] k * rho) • w k = 0 := by
    rw [Fin.sum_univ_three]; ext i
    have hi := congr_fun hg (Sum.inr i); dsimp [fluxEigenbasisVecs] at hi ⊢; linarith
  have hsum_zero := Fintype.linearIndependent_iff.mp hw_li _ hinr
  have hg8 : g 8 = -g 0 := by
    have h0 := (mul_eq_zero.mp (hsum_zero 0)).resolve_right hrho; dsimp at h0; linarith
  have hg7 : g 7 = -g 1 := by
    have h1 := (mul_eq_zero.mp (hsum_zero 1)).resolve_right hrho; dsimp at h1; linarith
  have hg6 : g 6 = -g 2 := by
    have h2 := (mul_eq_zero.mp (hsum_zero 2)).resolve_right hrho; dsimp at h2; linarith
  have hinl : (g 0 - g 8) • ((c 0)⁻¹ • ((voigtMatA ν)ᵀ *ᵥ w 0)) +
      (g 1 - g 7) • ((c 1)⁻¹ • ((voigtMatA ν)ᵀ *ᵥ w 1)) +
      (g 2 - g 6) • ((c 2)⁻¹ • ((voigtMatA ν)ᵀ *ᵥ w 2)) +
      (g 3 • z 0 + g 4 • z 1 + g 5 • z 2) = 0 := by
    ext J; have hJ := congr_fun hg (Sum.inl J); dsimp [fluxEigenbasisVecs] at hJ ⊢; linarith
  have hact := congrArg ((voigtMatA ν * voigtDoubleDagger C) *ᵥ ·) hinl
  have hKC : ∀ k : Fin 3,
      (voigtMatA ν * voigtDoubleDagger C) *ᵥ ((voigtMatA ν)ᵀ *ᵥ w k) =
        (rho * (c k) ^ 2) • w k := fun k ↦ by
    rw [mulVec_mulVec, ← (kelvinChristoffel_eq_voigt hC ν).1, hw k]
  simp only [mulVec_add, mulVec_smul, hKC, hz 0, hz 1, hz 2, smul_zero, add_zero,
    mulVec_zero, hg8, hg7, hg6, sub_neg_eq_add] at hact
  have hw_comb2 : ∑ k : Fin 3,
      (![g 0 + g 0, g 1 + g 1, g 2 + g 2] k * ((c k)⁻¹ * (rho * (c k) ^ 2))) • w k = 0 := by
    rw [Fin.sum_univ_three]; simpa [smul_smul, mul_assoc] using hact
  have hdiff_zero := Fintype.linearIndependent_iff.mp hw_li _ hw_comb2
  have hg_low : ∀ k : Fin 3, ![g 0, g 1, g 2] k = 0 := fun k ↦ by
    have hck : (c k)⁻¹ * (rho * (c k) ^ 2) ≠ 0 :=
      mul_ne_zero (inv_ne_zero (hc k)) (mul_ne_zero hrho (pow_ne_zero 2 (hc k)))
    have hk0 := (mul_eq_zero.mp (hdiff_zero k)).resolve_right hck
    fin_cases k <;> (dsimp at hk0 ⊢; linarith)
  have hg0 : g 0 = 0 := hg_low 0
  have hg1 : g 1 = 0 := hg_low 1
  have hg2 : g 2 = 0 := hg_low 2
  rw [hg0] at hg8; rw [hg1] at hg7; rw [hg2] at hg6
  simp only [hg0, hg1, hg2, hg8, hg7, hg6, neg_zero, sub_zero, zero_smul, add_zero,
    zero_add] at hinl
  have hz_zero := Fintype.linearIndependent_iff.mp hz_li (![g 3, g 4, g 5])
    (by rw [Fin.sum_univ_three]; exact hinl)
  have hg3 : g 3 = 0 := hz_zero 0
  have hg4 : g 4 = 0 := hz_zero 1
  have hg5 : g 5 = 0 := hz_zero 2
  intro m; fin_cases m <;> simp [hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]

private theorem exists_fluxMatB_basis_of_kc {rho : ℝ} (hrho : rho ≠ 0)
    {C : Elasticity.FourthOrderTensor (Fin 3)} (hsym : IsElasticSymm C) {ν : Fin 3 → ℝ}
    (hν : ν ≠ 0) {c : Fin 3 → ℝ} (hc : ∀ k, c k ≠ 0)
    {w : Fin 3 → (Fin 3 → ℝ)} (hw_li : LinearIndependent ℝ w)
    (hw_eig : ∀ k, kelvinChristoffel C ν *ᵥ w k = (rho * (c k) ^ 2) • w k) :
    ∃ B : Module.Basis (Fin 9) ℝ (FluxIdx → ℝ),
      ∀ m : Fin 9, fluxMatB rho C ν *ᵥ B m = fluxEigenvalues c m • B m := by
  let bw := basisOfLinearIndependentOfCardEqFinrank hw_li (by simp : Fintype.card (Fin 3) = _)
  have hsurj : Function.Surjective (Matrix.toLin' (voigtMatA ν * voigtDoubleDagger C)) := fun y ↦
    ⟨(voigtMatA ν)ᵀ *ᵥ ∑ k : Fin 3, (bw.repr y k / (rho * (c k) ^ 2)) • w k, by
      rw [toLin'_apply, mulVec_mulVec, ← (kelvinChristoffel_eq_voigt hsym ν).1, mulVec_sum]
      conv_rhs => rw [← bw.sum_repr y]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mulVec_smul, hw_eig k, smul_smul,
        div_mul_cancel₀ _ (mul_ne_zero hrho (pow_ne_zero 2 (hc k))),
        coe_basisOfLinearIndependentOfCardEqFinrank]⟩
  let bKer := Module.finBasisOfFinrankEq ℝ
    (LinearMap.ker (Matrix.toLin' (voigtMatA ν * voigtDoubleDagger C)))
    (finrank_ker_voigtMatA_of_surj hsurj)
  let z : Fin 3 → (Fin 6 → ℝ) := fun k ↦ (bKer k).1
  have hz_li : LinearIndependent ℝ z :=
    bKer.linearIndependent.map' (Submodule.subtype _)
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hli := linearIndependent_fluxEigenbasisVecs hrho hsym ν hc hw_li hw_eig hz_li
    fun k ↦ (bKer k).2
  have hfin9 : Fintype.card (Fin 9) = Module.finrank ℝ (FluxIdx → ℝ) := by
    rw [Module.finrank_pi]; decide
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli hfin9, fun m ↦ ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  exact fluxMatB_mulVec_fluxEigenbasisVecs hrho hsym hν hc hw_eig (fun k ↦ (bKer k).2) m

/-- Full 9-eigenvalue diagonalization of $\mathfrak{B}(\boldsymbol{\nu})$ for any `IsHookePosDef C`,
$\rho > 0$, and $\boldsymbol{\nu} \neq 0$. -/
theorem exists_fluxMatB_eigenbasis {rho : ℝ} (hrho : 0 < rho)
    {C : Elasticity.FourthOrderTensor (Fin 3)} (hC : IsHookePosDef C) {ν : Fin 3 → ℝ}
    (hν : ν ≠ 0) :
    ∃ (c : Fin 3 → ℝ) (B : Module.Basis (Fin 9) ℝ (FluxIdx → ℝ)),
      (∀ k : Fin 3, 0 < c k) ∧
      (∀ m : Fin 9, fluxMatB rho C ν *ᵥ B m = fluxEigenvalues c m • B m) := by
  have hsym : IsElasticSymm C := isElasticSymm_real_iff.mpr (isHookePosDef_def C ▸ hC).1
  have hpd := posDef_kelvinChristoffel hC hν
  let c : Fin 3 → ℝ := fun k ↦ Real.sqrt (hpd.1.eigenvalues k / rho)
  have hc_pos : ∀ k : Fin 3, 0 < c k := fun k ↦
    Real.sqrt_pos.mpr (div_pos (hpd.eigenvalues_pos k) hrho)
  let w : Fin 3 → (Fin 3 → ℝ) := fun k ↦ ⇑(hpd.1.eigenvectorBasis k)
  have hw_eig : ∀ k : Fin 3, kelvinChristoffel C ν *ᵥ w k = (rho * (c k) ^ 2) • w k := fun k ↦ by
    have hsq : rho * (c k) ^ 2 = hpd.1.eigenvalues k := by
      dsimp [c]
      rw [Real.sq_sqrt (div_nonneg (hpd.eigenvalues_pos k).le hrho.le),
        mul_div_cancel₀ _ hrho.ne']
    rw [hsq]; exact hpd.1.mulVec_eigenvectorBasis k
  have hw_li : LinearIndependent ℝ w := Fintype.linearIndependent_iff.mpr fun g hg ↦
    Fintype.linearIndependent_iff.mp hpd.1.eigenvectorBasis.toBasis.linearIndependent g
      (by ext i; simpa [w] using congr_fun hg i)
  obtain ⟨B, hB⟩ := exists_fluxMatB_basis_of_kc hrho.ne' hsym hν (fun k ↦ (hc_pos k).ne') hw_li
    hw_eig
  exact ⟨c, B, hc_pos, hB⟩

/-- Isotropic 9-eigenvalue basis on unit normals with eigenvalues
$(-c_{\mathrm{P}}, -c_{\mathrm{S}}, -c_{\mathrm{S}}, 0, 0, 0, c_{\mathrm{S}}, c_{\mathrm{S}},
c_{\mathrm{P}})$. -/
theorem exists_fluxMatB_iso_eigenbasis {lam mu rho cp cs : ℝ} (hrho : 0 < rho)
    (hcp : 0 < cp) (hcs : 0 < cs) (hmu : mu = rho * cs ^ 2) (hlam : lam + 2 * mu = rho * cp ^ 2)
    {ν : Fin 3 → ℝ} (hν : ν ⬝ᵥ ν = 1) :
    ∃ B : Module.Basis (Fin 9) ℝ (FluxIdx → ℝ),
      ∀ m : Fin 9, fluxMatB rho (isoStiffnessTensor lam mu) ν *ᵥ B m =
        fluxEigenvalues ![cp, cs, cs] m • B m := by
  have hν_ne : ν ≠ 0 := fun h0 ↦ by simp [h0] at hν
  have hsym : IsElasticSymm (isoStiffnessTensor lam mu) :=
    isElasticSymm_real_iff.mpr (isHookeTensor_isoStiffnessTensor lam mu)
  let dotNu : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ν ⬝ᵥ x, map_add' := dotProduct_add ν,
      map_smul' := fun _ _ ↦ by simp [dotProduct_smul] }
  have hrn_dot := Submodule.finrank_quotient_add_finrank (LinearMap.ker dotNu)
  rw [LinearEquiv.finrank_eq (dotNu.quotKerEquivOfSurjective fun r ↦ ⟨r • ν, by simp [dotNu, hν]⟩),
    Module.finrank_self, Module.finrank_fin_fun] at hrn_dot
  let bPerp := Module.finBasisOfFinrankEq ℝ (LinearMap.ker dotNu) (by omega : _ = 2)
  let w : Fin 3 → (Fin 3 → ℝ) := ![ν, (bPerp 0).1, (bPerp 1).1]
  have hw_li : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hsum : g 0 • ν + g 1 • (bPerp 0).1 + g 2 • (bPerp 1).1 = 0 := by
      rw [Fin.sum_univ_three] at hg; simpa [w, add_assoc] using hg
    have hg0 : g 0 = 0 := by
      have hp0 : ν ⬝ᵥ (bPerp 0).1 = 0 := (bPerp 0).2
      have hp1 : ν ⬝ᵥ (bPerp 1).1 = 0 := (bPerp 1).2
      simpa [dotNu, hν, hp0, hp1] using congrArg dotNu hsum
    rw [hg0, zero_smul, zero_add] at hsum
    have hb_li := Fintype.linearIndependent_iff.mp bPerp.linearIndependent ![g 1, g 2]
      (by rw [Fin.sum_univ_two]; exact Subtype.ext hsum)
    intro k; fin_cases k; exacts [hg0, hb_li 0, hb_li 1]
  have hw_eig : ∀ k : Fin 3, kelvinChristoffel (isoStiffnessTensor lam mu) ν *ᵥ w k =
      (rho * (![cp, cs, cs] k) ^ 2) • w k := fun k ↦ by
    fin_cases k
    · dsimp [w]; rw [kelvinChristoffel_iso_mulVec_parallel lam mu hν, hlam]
    · dsimp [w]; rw [kelvinChristoffel_iso_mulVec_perp lam mu hν (bPerp 0).2, hmu]
    · dsimp [w]; rw [kelvinChristoffel_iso_mulVec_perp lam mu hν (bPerp 1).2, hmu]
  have hc_ne : ∀ k : Fin 3, (![cp, cs, cs] : Fin 3 → ℝ) k ≠ 0 := fun k ↦ by
    fin_cases k <;> simp [hcp.ne', hcs.ne']
  exact exists_fluxMatB_basis_of_kc hrho.ne' hsym hν_ne hc_ne hw_li hw_eig

/-! ### 3. Stationary Rankine–Hugoniot Interface Jump and Errata Counterexamples -/

/-- Stationary Rankine–Hugoniot transmission equivalence in a common nonzero normal
$\boldsymbol{\nu} \neq 0$. -/
theorem rankineHugoniot_stationary_iff {K : Type*} [Field K] [Invertible (2 : K)]
    {rhoM rhoP : K} (hrhoM : rhoM ≠ 0) (hrhoP : rhoP ≠ 0) {CM CP : FourthOrderGen K}
    (hCM : IsElasticSymm CM) (hCP : IsElasticSymm CP) {ν : Fin 3 → K} (hν : ν ≠ 0)
    {εM εP : Matrix (Fin 3) (Fin 3) K} (hεM : εM.IsSymm) (hεP : εP.IsSymm)
    (vM vP : Fin 3 → K) :
    (fluxMatB rhoM CM ν *ᵥ elasticStateVec rhoM εM vM =
        fluxMatB rhoP CP ν *ᵥ elasticStateVec rhoP εP vP ↔
      (voigtMatA ν)ᵀ *ᵥ vM = (voigtMatA ν)ᵀ *ᵥ vP ∧
        tensorAct CM εM *ᵥ ν = tensorAct CP εP *ᵥ ν) ∧
    (((voigtMatA ν)ᵀ *ᵥ vM = (voigtMatA ν)ᵀ *ᵥ vP ∧
        tensorAct CM εM *ᵥ ν = tensorAct CP εP *ᵥ ν) ↔
      vM = vP ∧ tensorAct CM εM *ᵥ ν = tensorAct CP εP *ᵥ ν) := by
  rw [fluxMatB_mulVec_elasticStateVec hrhoM hCM ν hεM vM,
    fluxMatB_mulVec_elasticStateVec hrhoP hCP ν hεP vP, neg_inj]
  have hsum : (Sum.elim ((voigtMatA ν)ᵀ *ᵥ vM) (tensorAct CM εM *ᵥ ν) =
      Sum.elim ((voigtMatA ν)ᵀ *ᵥ vP) (tensorAct CP εP *ᵥ ν)) ↔
      (voigtMatA ν)ᵀ *ᵥ vM = (voigtMatA ν)ᵀ *ᵥ vP ∧
        tensorAct CM εM *ᵥ ν = tensorAct CP εP *ᵥ ν :=
    ⟨fun h ↦ ⟨funext fun J ↦ congr_fun h (Sum.inl J), funext fun i ↦ congr_fun h (Sum.inr i)⟩,
      fun ⟨h1, h2⟩ ↦ by ext (J | i); exacts [congr_fun h1 J, congr_fun h2 i]⟩
  refine ⟨hsum, ?_⟩
  have hinj : (voigtMatA ν)ᵀ *ᵥ vM = (voigtMatA ν)ᵀ *ᵥ vP ↔ vM = vP := by
    rw [← sub_eq_zero, ← mulVec_sub, voigtMatA_transpose_mulVec]
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [sub_eq_zero.mpr h0]; ext J; simp⟩
    have hm := congrArg voigtMatGen h0
    rw [voigtMatGen_voigtVecGen (isSymm_symOuterProd ν (vM - vP))] at hm
    exact sub_eq_zero.mp ((symOuterProd_eq_zero_iff hν (vM - vP)).mp (hm.trans (by ext i j; simp)))
  rw [hinj]

/-- Equivalent outward-normal conservation form with $\boldsymbol{\nu}^+ = -\boldsymbol{\nu}^-$. -/
theorem rankineHugoniot_outward_sum_iff {K : Type*} [Field K] [Invertible (2 : K)]
    {rhoM rhoP : K} (hrhoM : rhoM ≠ 0) (hrhoP : rhoP ≠ 0) {CM CP : FourthOrderGen K}
    (hCM : IsElasticSymm CM) (hCP : IsElasticSymm CP) {νM : Fin 3 → K} (hνM : νM ≠ 0)
    {εM εP : Matrix (Fin 3) (Fin 3) K} (hεM : εM.IsSymm) (hεP : εP.IsSymm)
    (vM vP : Fin 3 → K) :
    fluxMatB rhoM CM νM *ᵥ elasticStateVec rhoM εM vM +
        fluxMatB rhoP CP (-νM) *ᵥ elasticStateVec rhoP εP vP = 0 ↔
      vM = vP ∧ tensorAct CM εM *ᵥ νM + tensorAct CP εP *ᵥ (-νM) = 0 := by
  rw [fluxMatB_neg, neg_mulVec, ← sub_eq_add_neg, sub_eq_zero]
  have hstat := rankineHugoniot_stationary_iff hrhoM hrhoP hCM hCP hνM hεM hεP vM vP
  rw [hstat.1.trans hstat.2, mulVec_neg, ← sub_eq_add_neg, sub_eq_zero]

/-- Discrepancy witness (part a): writing equality with opposite outward normals
$\boldsymbol{\nu}^+ = -\boldsymbol{\nu}^-$ flips the velocity condition to
$\mathbf{v}^{\star-} = -\mathbf{v}^{\star+}$. -/
theorem rankineHugoniot_opposite_normals_flips_velocity {K : Type*} [Field K] [Invertible (2 : K)]
    {rhoM rhoP : K} (hrhoM : rhoM ≠ 0) (hrhoP : rhoP ≠ 0) {CM CP : FourthOrderGen K}
    (hCM : IsElasticSymm CM) (hCP : IsElasticSymm CP) {νM : Fin 3 → K} (hνM : νM ≠ 0)
    {εM εP : Matrix (Fin 3) (Fin 3) K} (hεM : εM.IsSymm) (hεP : εP.IsSymm)
    (vM vP : Fin 3 → K) :
    fluxMatB rhoM CM νM *ᵥ elasticStateVec rhoM εM vM =
        fluxMatB rhoP CP (-νM) *ᵥ elasticStateVec rhoP εP vP ↔
      vM = -vP ∧ tensorAct CM εM *ᵥ νM = -(tensorAct CP εP *ᵥ νM) := by
  have hact_neg : tensorAct CP (-εP) = -tensorAct CP εP := by ext i j; simp [tensorAct_apply]
  have hneg_state : -fluxMatB rhoP CP νM *ᵥ elasticStateVec rhoP εP vP =
      fluxMatB rhoP CP νM *ᵥ elasticStateVec rhoP (-εP) (-vP) := by
    rw [neg_mulVec, fluxMatB_mulVec_elasticStateVec hrhoP hCP νM hεP vP,
      fluxMatB_mulVec_elasticStateVec hrhoP hCP νM hεP.neg (-vP), neg_neg, mulVec_neg,
      hact_neg, neg_mulVec]
    ext (J | i) <;> simp
  rw [fluxMatB_neg, hneg_state]
  have hstat := rankineHugoniot_stationary_iff hrhoM hrhoP hCM hCP hνM hεM hεP.neg vM (-vP)
  rw [hstat.1.trans hstat.2, hact_neg, neg_mulVec]

/-- Discrepancy counterexample (part b): on positive-definite isotropic elasticity
($\lambda = 1$, $\mu = 1$, $\rho = 1$) with axis-aligned unit normal $\boldsymbol{\nu} = (1,0,0)^t$,
velocities $\mathbf{v}^{\star-} = (0,1,0)^t$ and $\mathbf{v}^{\star+} = (0,0,0)^t$ agree on all
three diagonal strain-flux components $\nu_I v_I^{\star\pm}$ and tractions, yet
$\mathbf{v}^{\star-} \neq \mathbf{v}^{\star+}$ and
$\mathbb{A}^t(\boldsymbol{\nu})\mathbf{v}^{\star-} \neq
\mathbb{A}^t(\boldsymbol{\nu})\mathbf{v}^{\star+}$. -/
theorem inte_eq_ani_first_three_counterexample :
    IsHookePosDef (isoStiffnessTensor 1 1) ∧
      (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ (![1, 0, 0] : Fin 3 → ℝ) = 1 ∧
      (∀ I : Fin 3, (![1, 0, 0] : Fin 3 → ℝ) I * (![0, 1, 0] : Fin 3 → ℝ) I =
        (![1, 0, 0] : Fin 3 → ℝ) I * (0 : Fin 3 → ℝ) I) ∧
      (∀ k : Fin 3,
        ((voigtMatA (![1, 0, 0] : Fin 3 → ℝ))ᵀ *ᵥ (![0, 1, 0] : Fin 3 → ℝ)) (Fin.castAdd 3 k) =
          ((voigtMatA (![1, 0, 0] : Fin 3 → ℝ))ᵀ *ᵥ (0 : Fin 3 → ℝ)) (Fin.castAdd 3 k)) ∧
      ![0, 1, 0] ≠ (0 : Fin 3 → ℝ) ∧
      (voigtMatA (![1, 0, 0] : Fin 3 → ℝ))ᵀ *ᵥ (![0, 1, 0] : Fin 3 → ℝ) ≠
        (voigtMatA (![1, 0, 0] : Fin 3 → ℝ))ᵀ *ᵥ (0 : Fin 3 → ℝ) := by
  refine ⟨isHookePosDef_isoStiffnessTensor (by norm_num) (by norm_num), ?_, ?_, ?_, ?_, ?_⟩
  · simp [dotProduct, Fin.sum_univ_three]
  · intro I; fin_cases I <;> simp
  · intro k
    rw [voigtMatA_transpose_mulVec, voigtMatA_transpose_mulVec]
    fin_cases k <;>
      simp [voigtVecGen_apply, Elasticity.voigtIdx_zero, Elasticity.voigtIdx_one,
        Elasticity.voigtIdx_two, symOuterProd_apply]
  · intro h; have h1 := congr_fun h 1; norm_num at h1
  · intro h
    rw [voigtMatA_transpose_mulVec, voigtMatA_transpose_mulVec] at h
    have h5 := congr_fun h 5
    have hinv2 : (⅟(2 : ℝ) : ℝ) = (2 : ℝ)⁻¹ := invOf_eq_inv (2 : ℝ)
    simp only [voigtVecGen_apply, Elasticity.voigtIdx_five, symOuterProd_apply, hinv2] at h5
    norm_num at h5

end Papers.arxiv_2403_02862
