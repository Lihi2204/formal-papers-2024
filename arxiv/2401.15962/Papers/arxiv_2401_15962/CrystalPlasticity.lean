module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Areias, Charles dos Santos, Rui Melicio,
   and Nuno Silvestre, "An implicit staggered algorithm for CPFEM-based analysis of aluminum",
   arXiv:2401.15962 (v1), https://arxiv.org/abs/2401.15962. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Aluminum Single-Crystal Visco-Plasticity and Slip Geometry

This module formalizes the geometric, algebraic, elastic, and visco-plastic foundations of
face-centered cubic (FCC) single-crystal plasticity for aluminum from Section 2 and the kinematics
subsection of Section 3 of Pedro Areias, Charles dos Santos, Rui Melicio, and Nuno Silvestre,
*An implicit staggered algorithm for CPFEM-based analysis of aluminum*, `arXiv:2401.15962v1`.

## Main declarations

* `CrystalPlasticity.fccSlipPlaneRaw`, `CrystalPlasticity.fccSlipDirRaw`,
  `CrystalPlasticity.fccSlipPlane`, `CrystalPlasticity.fccSlipDir`: the twelve dominant $\{111\}$
  slip plane normals and $\langle 110\rangle$ slip directions of an FCC crystal, together with
  unit-norm and mutual orthogonality proofs (`dotProduct_fccSlipPlane_self`,
  `dotProduct_fccSlipDir_self`, `dotProduct_fccSlipPlane_fccSlipDir`, and Euclidean `L²` norm
  forms).
* `CrystalPlasticity.schmidTensor`, `CrystalPlasticity.symmSchmidTensor`,
  `CrystalPlasticity.fccSymmSchmidTensor`, `CrystalPlasticity.frobeniusInner`: Schmid dyadic
  tensors, their symmetric parts, double contraction, symmetry, tracelessness (isochoric plastic
  flow), and Cauchy resolved-shear-stress equivalence (`dotProduct_mulVec_eq_frobeniusInner`).
* `CrystalPlasticity.voigtStress`, `CrystalPlasticity.voigtStrain`,
  `CrystalPlasticity.fromVoigtStress`, `CrystalPlasticity.fromVoigtStrain`: symmetric $3 \times 3$
  stress/strain Voigt maps, their inverses, work-conjugate inner-product preservation
  (`dotProduct_voigtStrain_voigtStress`), and Voigt resolved shear stress equivalence.
* `CrystalPlasticity.orientationMatrix`: spherical-angle crystal orientation matrix
  $\boldsymbol{T}(\theta,\phi) \in \mathrm{SO}(3)$ (`orientationMatrix_mem_SO3`) and orthogonal
  invariance of rotated slip systems and Schmid tensors.
* `CrystalPlasticity.cubicElasticityMatrix`, `CrystalPlasticity.aluminumElasticityMatrix`,
  `CrystalPlasticity.cubicElasticityMatrixInv`: cubic $6 \times 6$ Voigt stiffness matrix, exact
  hydrostatic/deviatoric/shear quadratic-form decomposition, Born stability equivalence for
  `Matrix.PosDef` (`cubicElasticityMatrix_posDef_iff`), positive definiteness and invertibility for
  pure aluminum (`aluminumElasticityMatrix_posDef`), and closed-form compliance inverse.
* `CrystalPlasticity.latentHardeningMatrix`, `CrystalPlasticity.viscoPlasticSlipRate`: latent
  hardening coupling matrix, aluminum material parameters, power-law visco-plastic slip rate,
  dissipation nonnegativity, global Fréchet/1D differentiability including at $\tau = 0$
  (`hasDerivAt_viscoPlasticSlipRate`), and strict monotonicity (`strictMono_viscoPlasticSlipRate`).
* `CrystalPlasticity.kronerLeeElasticStep`, `CrystalPlasticity.rotatedNormal`: Kröner–Lee
  multiplicative elastic deformation update, elastic push-forward of slip normals, zero-slip
  recovery, and tracelessness of the incremental plastic velocity gradient.

## Source correspondence

* Table 1 (`tab:planes`): `fccSlipPlaneRaw`, `fccSlipDirRaw`, `fccSlipPlane`, `fccSlipDir`,
  `dotProduct_fccSlipPlane_fccSlipDir`.
* Table 2(a) (`tab:Lattice-elasticity-matrix`) & Eq. (5) (`eq:sigmaeps`):
  `cubicElasticityMatrix`, `aluminumElasticityMatrix`, `cubicElasticityMatrix_posDef_iff`,
  `aluminumElasticityMatrix_posDef`, `cubicElasticityMatrixInv`, `cubicElasticityMatrix_mul_inv`.
* Table 2(b) (`tab:Hardening-properties`) & Eq. (14) (`eq:hab`):
  `latentHardeningMatrix`, `aluminumGammaDot0`, `aluminumH0`, `aluminumXi0`, `aluminumXiInf`,
  `aluminumXiInfSoft`, `aluminumQ`, `aluminumN`.
* Eq. (1) (`eq:tthetaphi`): `orientationMatrix`, `orientationMatrix_mul_transpose`,
  `transpose_mul_orientationMatrix`, `det_orientationMatrix`, `orientationMatrix_mem_SO3`.
* Eqs. (6)–(10) (`eq:tauresolved`, `eq:flowlaw`, `eq:mac`): `schmidTensor`, `symmSchmidTensor`,
  `fccSymmSchmidTensor`, `plasticStrainRate`, `trace_plasticStrainRate_eq_zero`,
  `dotProduct_mulVec_eq_frobeniusInner`, `dotProduct_voigtStrain_voigtStress`,
  `resolvedShearStress_voigt_eq`.
* Eq. (12) (`eq:gammadotalpha`): `viscoPlasticSlipRate`, `mul_viscoPlasticSlipRate_nonneg`,
  `hasDerivAt_viscoPlasticSlipRate`, `strictMono_viscoPlasticSlipRate`.
* Eqs. (26)–(28) (`eq:fefp`, `eq:fe`, `eq:fepullback`): `kronerLeeElasticStep`, `rotatedNormal`,
  `kronerLeeElasticStep_zero`, `kronerLeeElasticStep_zero_mul`,
  `trace_sum_smul_schmidTensor_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_15962.CrystalPlasticity

open Matrix

/-! ### 1. Dominant FCC Slip Systems, Schmid Tensors, and Voigt Isomorphism -/

/-- Unnormalized Miller indices of the twelve $\{111\}$ dense slip plane normals of an FCC single
crystal. -/
def fccSlipPlaneRaw : Fin 12 → (Fin 3 → ℝ)
  | 0 => ![1, 1, 1]
  | 1 => ![1, 1, 1]
  | 2 => ![1, 1, 1]
  | 3 => ![1, 1, -1]
  | 4 => ![1, 1, -1]
  | 5 => ![1, 1, -1]
  | 6 => ![1, -1, 1]
  | 7 => ![1, -1, 1]
  | 8 => ![1, -1, 1]
  | 9 => ![-1, 1, 1]
  | 10 => ![-1, 1, 1]
  | 11 => ![-1, 1, 1]

/-- Unnormalized Miller indices of the twelve $\langle 110\rangle$ dense slip directions of an FCC
single crystal. -/
def fccSlipDirRaw : Fin 12 → (Fin 3 → ℝ)
  | 0 => ![0, 1, -1]
  | 1 => ![1, 0, -1]
  | 2 => ![1, -1, 0]
  | 3 => ![0, 1, 1]
  | 4 => ![-1, 0, -1]
  | 5 => ![-1, 1, 0]
  | 6 => ![0, 1, 1]
  | 7 => ![-1, 0, 1]
  | 8 => ![-1, -1, 0]
  | 9 => ![0, 1, -1]
  | 10 => ![-1, 0, -1]
  | 11 => ![-1, -1, 0]

/-- Unit slip plane normal $\boldsymbol{m}_\alpha = \tilde{\boldsymbol{m}}_\alpha / \sqrt{3}$ for
each of the twelve FCC slip systems. -/
noncomputable def fccSlipPlane (α : Fin 12) : Fin 3 → ℝ :=
  (1 / Real.sqrt 3) • fccSlipPlaneRaw α

theorem fccSlipPlane_def (α : Fin 12) :
    fccSlipPlane α = (1 / Real.sqrt 3) • fccSlipPlaneRaw α := by
  rfl

@[simp, grind =]
theorem fccSlipPlane_apply (α : Fin 12) (i : Fin 3) :
    fccSlipPlane α i = fccSlipPlaneRaw α i / Real.sqrt 3 := by
  simp [fccSlipPlane, div_eq_inv_mul]

/-- Unit slip direction $\boldsymbol{n}_\alpha = \tilde{\boldsymbol{n}}_\alpha / \sqrt{2}$ for
each of the twelve FCC slip systems. -/
noncomputable def fccSlipDir (α : Fin 12) : Fin 3 → ℝ :=
  (1 / Real.sqrt 2) • fccSlipDirRaw α

theorem fccSlipDir_def (α : Fin 12) :
    fccSlipDir α = (1 / Real.sqrt 2) • fccSlipDirRaw α := by
  rfl

@[simp, grind =]
theorem fccSlipDir_apply (α : Fin 12) (i : Fin 3) :
    fccSlipDir α i = fccSlipDirRaw α i / Real.sqrt 2 := by
  simp [fccSlipDir, div_eq_inv_mul]

/-- Every unnormalized FCC $\{111\}$ slip plane normal has squared Euclidean length $3$. -/
@[simp, grind =]
theorem dotProduct_fccSlipPlaneRaw_self (α : Fin 12) :
    dotProduct (fccSlipPlaneRaw α) (fccSlipPlaneRaw α) = 3 := by
  fin_cases α <;> simp [fccSlipPlaneRaw] <;> norm_num

/-- Every unnormalized FCC $\langle 110\rangle$ slip direction has squared Euclidean length $2$. -/
@[simp, grind =]
theorem dotProduct_fccSlipDirRaw_self (α : Fin 12) :
    dotProduct (fccSlipDirRaw α) (fccSlipDirRaw α) = 2 := by
  fin_cases α <;> simp [fccSlipDirRaw] <;> norm_num

/-- Unnormalized FCC slip plane normals and slip directions are mutually orthogonal across all
twelve dominant slip systems. -/
@[simp, grind =]
theorem dotProduct_fccSlipPlaneRaw_fccSlipDirRaw (α : Fin 12) :
    dotProduct (fccSlipPlaneRaw α) (fccSlipDirRaw α) = 0 := by
  fin_cases α <;> simp [fccSlipPlaneRaw, fccSlipDirRaw]

/-- Every normalized FCC slip plane normal $\boldsymbol{m}_\alpha$ has unit dot product with
itself. -/
@[simp, grind =]
theorem dotProduct_fccSlipPlane_self (α : Fin 12) :
    dotProduct (fccSlipPlane α) (fccSlipPlane α) = 1 := by
  rw [fccSlipPlane, smul_dotProduct, dotProduct_smul, dotProduct_fccSlipPlaneRaw_self]
  simp only [smul_eq_mul, one_div]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hne]
  linarith

/-- Every normalized FCC slip direction $\boldsymbol{n}_\alpha$ has unit dot product with
itself. -/
@[simp, grind =]
theorem dotProduct_fccSlipDir_self (α : Fin 12) :
    dotProduct (fccSlipDir α) (fccSlipDir α) = 1 := by
  rw [fccSlipDir, smul_dotProduct, dotProduct_smul, dotProduct_fccSlipDirRaw_self]
  simp only [smul_eq_mul, one_div]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hne]
  linarith

/-- For all twelve FCC slip systems, the normalized slip plane normal $\boldsymbol{m}_\alpha$ and
slip direction $\boldsymbol{n}_\alpha$ are orthogonal ($\boldsymbol{m}_\alpha \cdot
\boldsymbol{n}_\alpha = 0$). -/
@[simp, grind =]
theorem dotProduct_fccSlipPlane_fccSlipDir (α : Fin 12) :
    dotProduct (fccSlipPlane α) (fccSlipDir α) = 0 := by
  rw [fccSlipPlane, fccSlipDir, smul_dotProduct, dotProduct_smul,
    dotProduct_fccSlipPlaneRaw_fccSlipDirRaw, smul_zero, smul_zero]

/-- In `EuclideanSpace ℝ (Fin 3)`, every normalized FCC slip plane normal has unit `L²` norm. -/
@[simp, grind =]
theorem norm_fccSlipPlane_toLp (α : Fin 12) :
    ‖WithLp.toLp 2 (fccSlipPlane α)‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 (fccSlipPlane α)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa [dotProduct, sq] using dotProduct_fccSlipPlane_self α
  nlinarith [norm_nonneg (WithLp.toLp 2 (fccSlipPlane α))]

/-- In `EuclideanSpace ℝ (Fin 3)`, every normalized FCC slip direction has unit `L²` norm. -/
@[simp, grind =]
theorem norm_fccSlipDir_toLp (α : Fin 12) :
    ‖WithLp.toLp 2 (fccSlipDir α)‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 (fccSlipDir α)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa [dotProduct, sq] using dotProduct_fccSlipDir_self α
  nlinarith [norm_nonneg (WithLp.toLp 2 (fccSlipDir α))]

/-- In `EuclideanSpace ℝ (Fin 3)`, the real inner product of $\boldsymbol{m}_\alpha$ and
$\boldsymbol{n}_\alpha$ vanishes for every FCC slip system. -/
@[simp, grind =]
theorem inner_fccSlipPlane_fccSlipDir_toLp (α : Fin 12) :
    inner ℝ (WithLp.toLp 2 (fccSlipPlane α)) (WithLp.toLp 2 (fccSlipDir α)) = 0 := by
  rw [PiLp.inner_apply]
  simpa [dotProduct, mul_comm] using dotProduct_fccSlipPlane_fccSlipDir α

/-- The dyadic Schmid tensor $\boldsymbol{m} \otimes \boldsymbol{n}$ associated with slip plane
normal $\boldsymbol{m}$ and slip direction $\boldsymbol{n}$. -/
def schmidTensor (m n : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.vecMulVec m n

theorem schmidTensor_def (m n : Fin 3 → ℝ) :
    schmidTensor m n = Matrix.vecMulVec m n := by
  rfl

@[simp, grind =]
theorem schmidTensor_apply (m n : Fin 3 → ℝ) (i j : Fin 3) :
    schmidTensor m n i j = m i * n j := by
  rfl

@[simp, grind =]
theorem transpose_schmidTensor (m n : Fin 3 → ℝ) :
    (schmidTensor m n)ᵀ = schmidTensor n m := by
  ext i j
  simp [schmidTensor_apply, mul_comm]

/-- The trace of a Schmid tensor $\boldsymbol{m} \otimes \boldsymbol{n}$ equals the dot product
$\boldsymbol{m} \cdot \boldsymbol{n}$. -/
@[simp, grind =]
theorem trace_schmidTensor (m n : Fin 3 → ℝ) :
    Matrix.trace (schmidTensor m n) = dotProduct m n := by
  rfl

/-- The symmetric Schmid tensor
$\boldsymbol{M} = [\boldsymbol{m} \otimes \boldsymbol{n}]_{\mathrm{symm}}
= \frac{1}{2}(\boldsymbol{m} \otimes \boldsymbol{n} + \boldsymbol{n} \otimes \boldsymbol{m})$. -/
noncomputable def symmSchmidTensor (m n : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • (schmidTensor m n + (schmidTensor m n)ᵀ)

theorem symmSchmidTensor_def (m n : Fin 3 → ℝ) :
    symmSchmidTensor m n = (1 / 2 : ℝ) • (schmidTensor m n + (schmidTensor m n)ᵀ) := by
  rfl

@[simp, grind =]
theorem symmSchmidTensor_apply (m n : Fin 3 → ℝ) (i j : Fin 3) :
    symmSchmidTensor m n i j = (m i * n j + m j * n i) / 2 := by
  simp [symmSchmidTensor, schmidTensor_apply]
  ring

/-- The symmetric Schmid tensor $\boldsymbol{M}_\alpha$ for the $\alpha$-th dominant FCC slip
system. -/
noncomputable def fccSymmSchmidTensor (α : Fin 12) : Matrix (Fin 3) (Fin 3) ℝ :=
  symmSchmidTensor (fccSlipPlane α) (fccSlipDir α)

theorem fccSymmSchmidTensor_def (α : Fin 12) :
    fccSymmSchmidTensor α = symmSchmidTensor (fccSlipPlane α) (fccSlipDir α) := by
  rfl

/-- The symmetric Schmid tensor is symmetric ($\boldsymbol{M}^T = \boldsymbol{M}$). -/
@[simp]
theorem symmSchmidTensor_isSymm (m n : Fin 3 → ℝ) :
    (symmSchmidTensor m n).IsSymm := by
  ext i j
  simp [symmSchmidTensor_apply]
  ring

/-- Every FCC symmetric Schmid tensor $\boldsymbol{M}_\alpha$ is symmetric. -/
@[simp]
theorem fccSymmSchmidTensor_isSymm (α : Fin 12) :
    (fccSymmSchmidTensor α).IsSymm :=
  symmSchmidTensor_isSymm (fccSlipPlane α) (fccSlipDir α)

/-- The trace of the symmetric Schmid tensor equals $\boldsymbol{m} \cdot \boldsymbol{n}$. -/
@[simp, grind =]
theorem trace_symmSchmidTensor (m n : Fin 3 → ℝ) :
    Matrix.trace (symmSchmidTensor m n) = dotProduct m n := by
  rw [symmSchmidTensor, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_transpose,
    trace_schmidTensor]
  simp only [smul_eq_mul]
  ring

/-- Isochoric slip property: whenever the slip plane normal $\boldsymbol{m}$ and slip direction
$\boldsymbol{n}$ are orthogonal, the symmetric Schmid tensor has zero trace. -/
theorem trace_symmSchmidTensor_eq_zero {m n : Fin 3 → ℝ} (hmn : dotProduct m n = 0) :
    Matrix.trace (symmSchmidTensor m n) = 0 := by
  rw [trace_symmSchmidTensor, hmn]

/-- Every FCC symmetric Schmid tensor $\boldsymbol{M}_\alpha$ is traceless. -/
@[simp, grind =]
theorem trace_fccSymmSchmidTensor (α : Fin 12) :
    Matrix.trace (fccSymmSchmidTensor α) = 0 :=
  trace_symmSchmidTensor_eq_zero (dotProduct_fccSlipPlane_fccSlipDir α)

/-- Single-crystal plastic strain-rate tensor
$\dot{\boldsymbol{\varepsilon}}_p = \sum_{\alpha=1}^{12} \boldsymbol{M}_\alpha \dot{\gamma}^\alpha$
constructed from the twelve FCC slip rates. -/
noncomputable def plasticStrainRate (γdot : Fin 12 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ α, γdot α • fccSymmSchmidTensor α

theorem plasticStrainRate_def (γdot : Fin 12 → ℝ) :
    plasticStrainRate γdot = ∑ α, γdot α • fccSymmSchmidTensor α := by
  rfl

/-- The FCC plastic strain-rate tensor $\dot{\boldsymbol{\varepsilon}}_p$ is symmetric for all slip
rates $\dot{\gamma}^\alpha$. -/
theorem plasticStrainRate_isSymm (γdot : Fin 12 → ℝ) :
    (plasticStrainRate γdot).IsSymm := by
  rw [Matrix.IsSymm, plasticStrainRate, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Matrix.transpose_smul, (fccSymmSchmidTensor_isSymm α).eq]

/-- Isochoric plastic flow: the FCC plastic strain-rate tensor
$\dot{\boldsymbol{\varepsilon}}_p = \sum_{\alpha=1}^{12} \boldsymbol{M}_\alpha \dot{\gamma}^\alpha$
is identically traceless (volume-preserving) for all slip rates $\dot{\gamma}^\alpha$. -/
@[simp, grind =]
theorem trace_plasticStrainRate_eq_zero (γdot : Fin 12 → ℝ) :
    Matrix.trace (plasticStrainRate γdot) = 0 := by
  rw [plasticStrainRate, Matrix.trace_sum]
  simp [trace_fccSymmSchmidTensor]

/-- Double contraction (Frobenius inner product) $\boldsymbol{A} : \boldsymbol{B}
= \mathrm{tr}(\boldsymbol{A}^T \boldsymbol{B})$ of $3 \times 3$ real tensors. -/
def frobeniusInner (A B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Matrix.trace (Aᵀ * B)

theorem frobeniusInner_def (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner A B = Matrix.trace (Aᵀ * B) := by
  rfl

/-- Componentwise sum formula $\boldsymbol{A} : \boldsymbol{B} = \sum_{i,j} A_{ij} B_{ij}$ for
tensor double contraction. -/
theorem frobeniusInner_eq_sum (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner A B = ∑ i, ∑ j, A i j * B i j := by
  rw [frobeniusInner, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- Tensor double contraction is symmetric ($\boldsymbol{A} : \boldsymbol{B}
= \boldsymbol{B} : \boldsymbol{A}$). -/
theorem frobeniusInner_comm (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner A B = frobeniusInner B A := by
  simp_rw [frobeniusInner_eq_sum, mul_comm]

@[simp, grind =]
theorem frobeniusInner_transpose (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner Aᵀ Bᵀ = frobeniusInner A B := by
  rw [frobeniusInner_eq_sum, frobeniusInner_eq_sum, Finset.sum_comm]
  rfl

/-- Double contraction of a dyadic Schmid tensor with any $3 \times 3$ tensor equals the bilinear
quadratic evaluation $\boldsymbol{m} \cdot (\boldsymbol{\sigma} \boldsymbol{n})$. -/
theorem dotProduct_mulVec_eq_frobeniusInner_schmidTensor (m n : Fin 3 → ℝ)
    (σ : Matrix (Fin 3) (Fin 3) ℝ) :
    dotProduct m (σ.mulVec n) = frobeniusInner (schmidTensor m n) σ := by
  rw [frobeniusInner_eq_sum]
  simp only [dotProduct, Matrix.mulVec, schmidTensor_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Resolved shear stress equivalence: for any symmetric stress tensor $\boldsymbol{\sigma}$,
Cauchy's traction projection $\boldsymbol{m} \cdot (\boldsymbol{\sigma} \boldsymbol{n})$ equals the
double contraction $\boldsymbol{M} : \boldsymbol{\sigma}$ with the symmetric Schmid tensor
$\boldsymbol{M} = [\boldsymbol{m} \otimes \boldsymbol{n}]_{\mathrm{symm}}$. -/
theorem dotProduct_mulVec_eq_frobeniusInner (m n : Fin 3 → ℝ) {σ : Matrix (Fin 3) (Fin 3) ℝ}
    (hσ : σ.IsSymm) :
    dotProduct m (σ.mulVec n) = frobeniusInner (symmSchmidTensor m n) σ := by
  rw [dotProduct_mulVec_eq_frobeniusInner_schmidTensor, frobeniusInner_eq_sum,
    frobeniusInner_eq_sum]
  simp only [Fin.sum_univ_three, schmidTensor_apply, symmSchmidTensor_apply]
  have h01 : σ 1 0 = σ 0 1 := hσ.apply 0 1
  have h02 : σ 2 0 = σ 0 2 := hσ.apply 0 2
  have h12 : σ 2 1 = σ 1 2 := hσ.apply 1 2
  rw [h01, h02, h12]
  ring

/-- Voigt 6-vector representation of a $3 \times 3$ stress-like tensor using ordering
$(11, 22, 33, 23, 13, 12)$. -/
def voigtStress (A : Matrix (Fin 3) (Fin 3) ℝ) : Fin 6 → ℝ :=
  ![A 0 0, A 1 1, A 2 2, A 1 2, A 0 2, A 0 1]

theorem voigtStress_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    voigtStress A = ![A 0 0, A 1 1, A 2 2, A 1 2, A 0 2, A 0 1] := by
  rfl

/-- Engineering Voigt 6-vector representation of a $3 \times 3$ strain-like tensor with factor $2$
on shear components $(2 A_{23}, 2 A_{13}, 2 A_{12})$. -/
def voigtStrain (A : Matrix (Fin 3) (Fin 3) ℝ) : Fin 6 → ℝ :=
  ![A 0 0, A 1 1, A 2 2, 2 * A 1 2, 2 * A 0 2, 2 * A 0 1]

theorem voigtStrain_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    voigtStrain A = ![A 0 0, A 1 1, A 2 2, 2 * A 1 2, 2 * A 0 2, 2 * A 0 1] := by
  rfl

/-- Reconstruction of a symmetric $3 \times 3$ stress tensor from its 6-component Voigt vector. -/
def fromVoigtStress (v : Fin 6 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![
    ![v 0, v 5, v 4],
    ![v 5, v 1, v 3],
    ![v 4, v 3, v 2]]

theorem fromVoigtStress_def (v : Fin 6 → ℝ) :
    fromVoigtStress v = Matrix.of ![![v 0, v 5, v 4], ![v 5, v 1, v 3], ![v 4, v 3, v 2]] := by
  rfl

/-- Reconstruction of a symmetric $3 \times 3$ strain tensor from its 6-component engineering Voigt
vector. -/
noncomputable def fromVoigtStrain (v : Fin 6 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![
    ![v 0, v 5 / 2, v 4 / 2],
    ![v 5 / 2, v 1, v 3 / 2],
    ![v 4 / 2, v 3 / 2, v 2]]

theorem fromVoigtStrain_def (v : Fin 6 → ℝ) :
    fromVoigtStrain v = Matrix.of ![
      ![v 0, v 5 / 2, v 4 / 2],
      ![v 5 / 2, v 1, v 3 / 2],
      ![v 4 / 2, v 3 / 2, v 2]] := by
  rfl

/-- Every matrix reconstructed via `fromVoigtStress` is symmetric. -/
@[simp]
theorem fromVoigtStress_isSymm (v : Fin 6 → ℝ) :
    (fromVoigtStress v).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Every matrix reconstructed via `fromVoigtStrain` is symmetric. -/
@[simp]
theorem fromVoigtStrain_isSymm (v : Fin 6 → ℝ) :
    (fromVoigtStrain v).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

@[simp, grind =]
theorem voigtStress_fromVoigtStress (v : Fin 6 → ℝ) :
    voigtStress (fromVoigtStress v) = v := by
  ext k
  fin_cases k <;> rfl

@[simp, grind =]
theorem voigtStrain_fromVoigtStrain (v : Fin 6 → ℝ) :
    voigtStrain (fromVoigtStrain v) = v := by
  ext k
  fin_cases k <;> simp [voigtStrain, fromVoigtStrain] <;> ring

/-- `fromVoigtStress` is a left inverse to `voigtStress` on symmetric $3 \times 3$ matrices. -/
theorem fromVoigtStress_voigtStress {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    fromVoigtStress (voigtStress A) = A := by
  ext i j
  have h01 : A 1 0 = A 0 1 := hA.apply 0 1
  have h02 : A 2 0 = A 0 2 := hA.apply 0 2
  have h12 : A 2 1 = A 1 2 := hA.apply 1 2
  fin_cases i <;> fin_cases j <;> simp [fromVoigtStress, voigtStress, h01, h02, h12]

/-- `fromVoigtStrain` is a left inverse to `voigtStrain` on symmetric $3 \times 3$ matrices. -/
theorem fromVoigtStrain_voigtStrain {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    fromVoigtStrain (voigtStrain A) = A := by
  ext i j
  have h01 : A 1 0 = A 0 1 := hA.apply 0 1
  have h02 : A 2 0 = A 0 2 := hA.apply 0 2
  have h12 : A 2 1 = A 1 2 := hA.apply 1 2
  fin_cases i <;> fin_cases j <;> simp [fromVoigtStrain, voigtStrain, h01, h02, h12]

@[simp, grind =]
theorem voigtStrain_sub (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    voigtStrain (A - B) = voigtStrain A - voigtStrain B := by
  ext k
  fin_cases k <;> simp [voigtStrain] <;> ring

/-- Work-conjugate Voigt isomorphism: for symmetric $3 \times 3$ matrices $\boldsymbol{A}$ and
$\boldsymbol{B}$, the $\mathbb{R}^6$ dot product of `voigtStrain A` and `voigtStress B` equals the
tensor double contraction $\boldsymbol{A} : \boldsymbol{B}$. -/
theorem dotProduct_voigtStrain_voigtStress {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    dotProduct (voigtStrain A) (voigtStress B) = frobeniusInner A B := by
  rw [frobeniusInner_eq_sum]
  simp only [Fin.sum_univ_three, dotProduct, Fin.sum_univ_six, voigtStrain, voigtStress]
  have hA10 : A 1 0 = A 0 1 := hA.apply 0 1
  have hA20 : A 2 0 = A 0 2 := hA.apply 0 2
  have hA21 : A 2 1 = A 1 2 := hA.apply 1 2
  have hB10 : B 1 0 = B 0 1 := hB.apply 0 1
  have hB20 : B 2 0 = B 0 2 := hB.apply 0 2
  have hB21 : B 2 1 = B 1 2 := hB.apply 1 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hA10, hA20, hA21, hB10, hB20, hB21]
  ring

/-- Voigt equivalence for the resolved shear stress: for any symmetric $6 \times 6$ elasticity
matrix $\mathcal{C}$ and total/plastic strain tensors $\boldsymbol{\varepsilon},
\boldsymbol{\varepsilon}_p$, if $\boldsymbol{\sigma}$ is given by the elastic constitutive law
$\boldsymbol{\sigma} = \mathrm{fromVoigtStress}(\mathcal{C}\,
\mathrm{voigtStrain}(\boldsymbol{\varepsilon} - \boldsymbol{\varepsilon}_p))$ and
$\boldsymbol{P} = \mathcal{C}\,\mathrm{voigtStrain}(\boldsymbol{M})$, then
$\boldsymbol{m} \cdot (\boldsymbol{\sigma} \boldsymbol{n})
= \boldsymbol{P} \cdot \mathrm{voigtStrain}(\boldsymbol{\varepsilon} - \boldsymbol{\varepsilon}_p)$.
-/
theorem resolvedShearStress_voigt_eq (m n : Fin 3 → ℝ) {C : Matrix (Fin 6) (Fin 6) ℝ}
    (hC : C.IsSymm) (ε εp : Matrix (Fin 3) (Fin 3) ℝ) :
    let σ := fromVoigtStress (C.mulVec (voigtStrain (ε - εp)))
    let P := C.mulVec (voigtStrain (symmSchmidTensor m n))
    dotProduct m (σ.mulVec n) = dotProduct P (voigtStrain (ε - εp)) := by
  intro σ P
  have hσ : σ.IsSymm := fromVoigtStress_isSymm _
  rw [dotProduct_mulVec_eq_frobeniusInner m n hσ,
    ← dotProduct_voigtStrain_voigtStress (symmSchmidTensor_isSymm m n) hσ]
  simp only [σ, P, voigtStress_fromVoigtStress]
  rw [dotProduct_mulVec, ← vecMul_transpose, hC.eq]

/-- Under symmetric total and plastic strains $\boldsymbol{\varepsilon}$ and
$\boldsymbol{\varepsilon}_p$, the elastic strain energy density satisfies
$(\boldsymbol{\varepsilon} - \boldsymbol{\varepsilon}_p) : \boldsymbol{\sigma}
= \mathrm{voigtStrain}(\boldsymbol{\varepsilon} - \boldsymbol{\varepsilon}_p) \cdot
(\mathcal{C}\,\mathrm{voigtStrain}(\boldsymbol{\varepsilon} - \boldsymbol{\varepsilon}_p))$. -/
theorem elasticEnergy_voigt_eq (C : Matrix (Fin 6) (Fin 6) ℝ)
    {ε εp : Matrix (Fin 3) (Fin 3) ℝ} (hε : ε.IsSymm) (hεp : εp.IsSymm) :
    let σ := fromVoigtStress (C.mulVec (voigtStrain (ε - εp)))
    frobeniusInner (ε - εp) σ =
      dotProduct (voigtStrain (ε - εp)) (C.mulVec (voigtStrain (ε - εp))) := by
  intro σ
  rw [← dotProduct_voigtStrain_voigtStress (hε.sub hεp) (fromVoigtStress_isSymm _)]
  simp only [voigtStress_fromVoigtStress]

/-! ### 2. Crystal Orientation Rotation Matrix $\boldsymbol{T}(\theta, \phi)$ -/

/-- Spherical-coordinate crystal orientation transformation matrix $\boldsymbol{T}(\theta, \phi)$.
-/
noncomputable def orientationMatrix (θ φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![
    ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ],
    ![-Real.sin φ, Real.cos φ, 0],
    ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]]

theorem orientationMatrix_def (θ φ : ℝ) :
    orientationMatrix θ φ = Matrix.of ![
      ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ],
      ![-Real.sin φ, Real.cos φ, 0],
      ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]] := by
  rfl

/-- Right-orthogonality $\boldsymbol{T}(\theta, \phi) \boldsymbol{T}(\theta, \phi)^T =
\boldsymbol{I}_3$. -/
@[simp, grind =]
theorem orientationMatrix_mul_transpose (θ φ : ℝ) :
    orientationMatrix θ φ * (orientationMatrix θ φ)ᵀ = 1 := by
  ext i j
  have hθ := Real.cos_sq_add_sin_sq θ
  have hφ := Real.cos_sq_add_sin_sq φ
  fin_cases i <;> fin_cases j <;>
    simp [orientationMatrix, Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination Real.cos θ ^ 2 * hφ + hθ
  · ring
  · linear_combination Real.cos θ * Real.sin θ * hφ
  · ring
  · linear_combination hφ
  · ring
  · linear_combination Real.sin θ * Real.cos θ * hφ
  · ring
  · linear_combination Real.sin θ ^ 2 * hφ + hθ

/-- Left-orthogonality $\boldsymbol{T}(\theta, \phi)^T \boldsymbol{T}(\theta, \phi) =
\boldsymbol{I}_3$. -/
@[simp, grind =]
theorem transpose_mul_orientationMatrix (θ φ : ℝ) :
    (orientationMatrix θ φ)ᵀ * orientationMatrix θ φ = 1 := by
  ext i j
  have hθ := Real.cos_sq_add_sin_sq θ
  have hφ := Real.cos_sq_add_sin_sq φ
  fin_cases i <;> fin_cases j <;>
    simp [orientationMatrix, Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination Real.cos φ ^ 2 * hθ + hφ
  · linear_combination Real.cos φ * Real.sin φ * hθ
  · ring
  · linear_combination Real.sin φ * Real.cos φ * hθ
  · linear_combination Real.sin φ ^ 2 * hθ + hφ
  · ring
  · ring
  · ring
  · linear_combination hθ

/-- The orientation matrix $\boldsymbol{T}(\theta, \phi)$ is proper orthogonal with unit
determinant. -/
@[simp, grind =]
theorem det_orientationMatrix (θ φ : ℝ) :
    (orientationMatrix θ φ).det = 1 := by
  rw [Matrix.det_fin_three]
  simp only [orientationMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have hθ := Real.cos_sq_add_sin_sq θ
  have hφ := Real.cos_sq_add_sin_sq φ
  nlinarith [hθ, hφ]

/-- The crystal orientation matrix $\boldsymbol{T}(\theta, \phi)$ belongs to $\mathrm{SO}(3)$. -/
theorem orientationMatrix_mem_SO3 (θ φ : ℝ) :
    orientationMatrix θ φ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  exact ⟨orientationMatrix_mul_transpose θ φ, det_orientationMatrix θ φ⟩

/-- Rotating any two vectors in $\mathbb{R}^3$ by $\boldsymbol{T}(\theta, \phi)$ preserves their
dot product. -/
@[simp, grind =]
theorem dotProduct_orientationMatrix_mulVec (θ φ : ℝ) (u v : Fin 3 → ℝ) :
    dotProduct ((orientationMatrix θ φ).mulVec u) ((orientationMatrix θ φ).mulVec v) =
      dotProduct u v := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, transpose_mul_orientationMatrix,
    Matrix.vecMul_one]

/-- Rotating any slip system $(\boldsymbol{m}, \boldsymbol{n})$ by $\boldsymbol{T}(\theta, \phi)$
preserves unit norms and orthogonality. -/
theorem orientationMatrix_preserves_slipSystem (θ φ : ℝ) {m n : Fin 3 → ℝ}
    (hm : dotProduct m m = 1) (hn : dotProduct n n = 1) (hmn : dotProduct m n = 0) :
    let m' := (orientationMatrix θ φ).mulVec m
    let n' := (orientationMatrix θ φ).mulVec n
    dotProduct m' m' = 1 ∧ dotProduct n' n' = 1 ∧ dotProduct m' n' = 0 := by
  simp [dotProduct_orientationMatrix_mulVec, hm, hn, hmn]

/-- Rotating $\boldsymbol{m}$ and $\boldsymbol{n}$ by any $3 \times 3$ matrix $\boldsymbol{T}$
conjugates the dyadic Schmid tensor to $\boldsymbol{T} (\boldsymbol{m} \otimes \boldsymbol{n})
\boldsymbol{T}^T$. -/
theorem schmidTensor_mulVec (T : Matrix (Fin 3) (Fin 3) ℝ) (m n : Fin 3 → ℝ) :
    schmidTensor (T.mulVec m) (T.mulVec n) = T * schmidTensor m n * Tᵀ := by
  ext i j
  simp only [schmidTensor_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- Rotating $\boldsymbol{m}$ and $\boldsymbol{n}$ by $\boldsymbol{T}(\theta, \phi)$ conjugates the
symmetric Schmid tensor to $\boldsymbol{T}(\theta, \phi) \boldsymbol{M}
\boldsymbol{T}(\theta, \phi)^T$. -/
theorem symmSchmidTensor_orientationMatrix_mulVec (θ φ : ℝ) (m n : Fin 3 → ℝ) :
    symmSchmidTensor ((orientationMatrix θ φ).mulVec m) ((orientationMatrix θ φ).mulVec n) =
      orientationMatrix θ φ * symmSchmidTensor m n * (orientationMatrix θ φ)ᵀ := by
  set T := orientationMatrix θ φ
  ext i j
  rw [symmSchmidTensor_def, symmSchmidTensor_def, schmidTensor_mulVec]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-! ### 3. Cubic and Aluminum Lattice Elasticity Matrix $\mathcal{C}$ -/

/-- General $6 \times 6$ cubic lattice elasticity matrix $\mathcal{C}$ in engineering Voigt
notation parameterized by the three cubic elastic constants $c_{11}, c_{12}, c_{44}$. -/
def cubicElasticityMatrix (c11 c12 c44 : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of ![
    ![c11, c12, c12, 0, 0, 0],
    ![c12, c11, c12, 0, 0, 0],
    ![c12, c12, c11, 0, 0, 0],
    ![0, 0, 0, c44, 0, 0],
    ![0, 0, 0, 0, c44, 0],
    ![0, 0, 0, 0, 0, c44]]

theorem cubicElasticityMatrix_def (c11 c12 c44 : ℝ) :
    cubicElasticityMatrix c11 c12 c44 = Matrix.of ![
      ![c11, c12, c12, 0, 0, 0],
      ![c12, c11, c12, 0, 0, 0],
      ![c12, c12, c11, 0, 0, 0],
      ![0, 0, 0, c44, 0, 0],
      ![0, 0, 0, 0, c44, 0],
      ![0, 0, 0, 0, 0, c44]] := by
  rfl

/-- Cubic elastic stiffness constant $c_{11} = 106.75 \times 10^9\,\mathrm{Pa}$ for pure aluminum.
-/
noncomputable def aluminumC11 : ℝ := (10675 / 100 : ℝ) * 10 ^ 9

/-- Cubic elastic stiffness constant $c_{12} = 60.41 \times 10^9\,\mathrm{Pa}$ for pure aluminum.
-/
noncomputable def aluminumC12 : ℝ := (6041 / 100 : ℝ) * 10 ^ 9

/-- Cubic shear stiffness constant $c_{44} = 28.34 \times 10^9\,\mathrm{Pa}$ for pure aluminum. -/
noncomputable def aluminumC44 : ℝ := (2834 / 100 : ℝ) * 10 ^ 9

/-- Single-crystal lattice elasticity matrix $\mathcal{C}$ (in $\mathrm{Pa}$) for pure FCC
aluminum. -/
noncomputable def aluminumElasticityMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  cubicElasticityMatrix aluminumC11 aluminumC12 aluminumC44

theorem aluminumElasticityMatrix_def :
    aluminumElasticityMatrix = cubicElasticityMatrix aluminumC11 aluminumC12 aluminumC44 := by
  rfl

/-- The cubic elasticity matrix $\mathcal{C}(c_{11}, c_{12}, c_{44})$ is symmetric. -/
@[simp]
theorem cubicElasticityMatrix_isSymm (c11 c12 c44 : ℝ) :
    (cubicElasticityMatrix c11 c12 c44).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The aluminum lattice elasticity matrix is symmetric. -/
@[simp]
theorem aluminumElasticityMatrix_isSymm :
    aluminumElasticityMatrix.IsSymm :=
  cubicElasticityMatrix_isSymm aluminumC11 aluminumC12 aluminumC44

/-- Hydrostatic-deviatoric-shear orthogonal decomposition of the quadratic form of the cubic
elasticity matrix $\mathcal{C}(c_{11}, c_{12}, c_{44})$. -/
theorem dotProduct_cubicElasticityMatrix_mulVec (c11 c12 c44 : ℝ) (x : Fin 6 → ℝ) :
    dotProduct x ((cubicElasticityMatrix c11 c12 c44).mulVec x) =
      ((c11 + 2 * c12) / 3) * (x 0 + x 1 + x 2) ^ 2 +
      ((c11 - c12) / 3) * ((x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2 - x 0) ^ 2) +
      c44 * (x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_six, cubicElasticityMatrix, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Born mechanical stability criterion: the $6 \times 6$ cubic elasticity matrix
$\mathcal{C}(c_{11}, c_{12}, c_{44})$ is positive definite if and only if
$c_{11} + 2 c_{12} > 0$, $c_{11} - c_{12} > 0$, and $c_{44} > 0$. -/
theorem cubicElasticityMatrix_posDef_iff (c11 c12 c44 : ℝ) :
    (cubicElasticityMatrix c11 c12 c44).PosDef ↔
      0 < c11 + 2 * c12 ∧ 0 < c11 - c12 ∧ 0 < c44 := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpos⟩
    have h1 : ![1, 1, 1, 0, 0, 0] ≠ (0 : Fin 6 → ℝ) := by
      intro h
      have h0 : (![1, 1, 1, 0, 0, 0] : Fin 6 → ℝ) 0 = 0 := congrFun h 0
      norm_num at h0
    have h2 : ![1, -1, 0, 0, 0, 0] ≠ (0 : Fin 6 → ℝ) := by
      intro h
      have h0 : (![1, -1, 0, 0, 0, 0] : Fin 6 → ℝ) 0 = 0 := congrFun h 0
      norm_num at h0
    have h3 : ![0, 0, 0, 1, 0, 0] ≠ (0 : Fin 6 → ℝ) := by
      intro h
      have h0 : (![0, 0, 0, 1, 0, 0] : Fin 6 → ℝ) 3 = 0 := congrFun h 3
      norm_num at h0
    have p1 := hpos h1
    have p2 := hpos h2
    have p3 := hpos h3
    simp only [star_trivial, dotProduct_cubicElasticityMatrix_mulVec, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at p1 p2 p3
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hbulk, hdev, hshear⟩
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact cubicElasticityMatrix_isSymm c11 c12 c44
    · rw [star_trivial, dotProduct_cubicElasticityMatrix_mulVec]
      by_contra hle
      push Not at hle
      have hc1 : 0 < (c11 + 2 * c12) / 3 := by linarith
      have hc2 : 0 < (c11 - c12) / 3 := by linarith
      have hs1 : 0 ≤ (x 0 + x 1 + x 2) ^ 2 := sq_nonneg _
      have hs2a : 0 ≤ (x 0 - x 1) ^ 2 := sq_nonneg _
      have hs2b : 0 ≤ (x 1 - x 2) ^ 2 := sq_nonneg _
      have hs2c : 0 ≤ (x 2 - x 0) ^ 2 := sq_nonneg _
      have hs3a : 0 ≤ x 3 ^ 2 := sq_nonneg _
      have hs3b : 0 ≤ x 4 ^ 2 := sq_nonneg _
      have hs3c : 0 ≤ x 5 ^ 2 := sq_nonneg _
      have t1 : 0 ≤ ((c11 + 2 * c12) / 3) * (x 0 + x 1 + x 2) ^ 2 := mul_nonneg hc1.le hs1
      have t2 : 0 ≤ ((c11 - c12) / 3) *
          ((x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2 - x 0) ^ 2) :=
        mul_nonneg hc2.le (add_nonneg (add_nonneg hs2a hs2b) hs2c)
      have t3 : 0 ≤ c44 * (x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2) :=
        mul_nonneg hshear.le (add_nonneg (add_nonneg hs3a hs3b) hs3c)
      have hz1 : ((c11 + 2 * c12) / 3) * (x 0 + x 1 + x 2) ^ 2 = 0 := by linarith
      have hz2 : ((c11 - c12) / 3) *
          ((x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2 - x 0) ^ 2) = 0 := by linarith
      have hz3 : c44 * (x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2) = 0 := by linarith
      have z1 : (x 0 + x 1 + x 2) ^ 2 = 0 := (mul_eq_zero.mp hz1).resolve_left hc1.ne'
      have z2 : (x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2 - x 0) ^ 2 = 0 :=
        (mul_eq_zero.mp hz2).resolve_left hc2.ne'
      have z3 : x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 = 0 := (mul_eq_zero.mp hz3).resolve_left hshear.ne'
      have hs : x 0 + x 1 + x 2 = 0 := sq_eq_zero_iff.mp z1
      have hd01 : x 0 - x 1 = 0 := sq_eq_zero_iff.mp (by linarith)
      have hd12 : x 1 - x 2 = 0 := sq_eq_zero_iff.mp (by linarith)
      have hx3 : x 3 = 0 := sq_eq_zero_iff.mp (by linarith)
      have hx4 : x 4 = 0 := sq_eq_zero_iff.mp (by linarith)
      have hx5 : x 5 = 0 := sq_eq_zero_iff.mp (by linarith)
      have hx0 : x 0 = 0 := by linarith
      have hx1 : x 1 = 0 := by linarith
      have hx2 : x 2 = 0 := by linarith
      apply hx
      ext k
      fin_cases k <;> simp [hx0, hx1, hx2, hx3, hx4, hx5]

/-- The aluminum single-crystal elasticity matrix $\mathcal{C}$ is positive definite. -/
theorem aluminumElasticityMatrix_posDef :
    aluminumElasticityMatrix.PosDef := by
  rw [aluminumElasticityMatrix, cubicElasticityMatrix_posDef_iff]
  unfold aluminumC11 aluminumC12 aluminumC44
  norm_num

/-- The aluminum single-crystal elasticity matrix has strictly positive determinant and is
invertible. -/
theorem isUnit_det_aluminumElasticityMatrix :
    IsUnit aluminumElasticityMatrix.det :=
  isUnit_iff_ne_zero.mpr aluminumElasticityMatrix_posDef.det_pos.ne'

/-- Explicit closed-form $6 \times 6$ compliance matrix $\mathcal{C}^{-1}$ of a cubic crystal with
elastic stiffnesses $c_{11}, c_{12}, c_{44}$. -/
noncomputable def cubicElasticityMatrixInv (c11 c12 c44 : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  let s11 := (c11 + c12) / ((c11 - c12) * (c11 + 2 * c12))
  let s12 := -c12 / ((c11 - c12) * (c11 + 2 * c12))
  let s44 := 1 / c44
  Matrix.of ![
    ![s11, s12, s12, 0, 0, 0],
    ![s12, s11, s12, 0, 0, 0],
    ![s12, s12, s11, 0, 0, 0],
    ![0, 0, 0, s44, 0, 0],
    ![0, 0, 0, 0, s44, 0],
    ![0, 0, 0, 0, 0, s44]]

theorem cubicElasticityMatrixInv_def (c11 c12 c44 : ℝ) :
    cubicElasticityMatrixInv c11 c12 c44 =
      cubicElasticityMatrix
        ((c11 + c12) / ((c11 - c12) * (c11 + 2 * c12)))
        (-c12 / ((c11 - c12) * (c11 + 2 * c12)))
        (1 / c44) := by
  rfl

/-- Right-inverse identity $\mathcal{C} \mathcal{C}^{-1} = \boldsymbol{I}_6$ for the explicit cubic
compliance matrix whenever the three cubic eigenmoduli are nonzero. -/
theorem cubicElasticityMatrix_mul_inv {c11 c12 c44 : ℝ}
    (hbulk : c11 + 2 * c12 ≠ 0) (hdev : c11 - c12 ≠ 0) (hshear : c44 ≠ 0) :
    cubicElasticityMatrix c11 c12 c44 * cubicElasticityMatrixInv c11 c12 c44 = 1 := by
  have hprod : (c11 - c12) * (c11 + 2 * c12) ≠ 0 := mul_ne_zero hdev hbulk
  have hdiag :
      c11 * ((c11 + c12) / ((c11 - c12) * (c11 + 2 * c12))) +
      c12 * (-c12 / ((c11 - c12) * (c11 + 2 * c12))) +
      c12 * (-c12 / ((c11 - c12) * (c11 + 2 * c12))) = 1 := by
    calc
      c11 * ((c11 + c12) / ((c11 - c12) * (c11 + 2 * c12))) +
          c12 * (-c12 / ((c11 - c12) * (c11 + 2 * c12))) +
          c12 * (-c12 / ((c11 - c12) * (c11 + 2 * c12)))
        = ((c11 - c12) * (c11 + 2 * c12)) / ((c11 - c12) * (c11 + 2 * c12)) := by ring
      _ = 1 := div_self hprod
  have hs44 : c44 * (1 / c44) = 1 := one_div c44 ▸ mul_inv_cancel₀ hshear
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [cubicElasticityMatrix, cubicElasticityMatrixInv, Matrix.mul_apply,
      Fin.sum_univ_six, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.one_apply, reduceIte, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.reduceEq, mul_zero, zero_mul, add_zero, zero_add]
  all_goals first | exact hs44 | linear_combination hdiag | ring

/-- Left-inverse identity $\mathcal{C}^{-1} \mathcal{C} = \boldsymbol{I}_6$ for the explicit cubic
compliance matrix whenever the three cubic eigenmoduli are nonzero. -/
theorem inv_mul_cubicElasticityMatrix {c11 c12 c44 : ℝ}
    (hbulk : c11 + 2 * c12 ≠ 0) (hdev : c11 - c12 ≠ 0) (hshear : c44 ≠ 0) :
    cubicElasticityMatrixInv c11 c12 c44 * cubicElasticityMatrix c11 c12 c44 = 1 := by
  have hsymm1 : (cubicElasticityMatrix c11 c12 c44)ᵀ = cubicElasticityMatrix c11 c12 c44 :=
    cubicElasticityMatrix_isSymm _ _ _
  have hsymm2 : (cubicElasticityMatrixInv c11 c12 c44)ᵀ = cubicElasticityMatrixInv c11 c12 c44 :=
    cubicElasticityMatrix_isSymm _ _ _
  calc
    cubicElasticityMatrixInv c11 c12 c44 * cubicElasticityMatrix c11 c12 c44
      = (cubicElasticityMatrixInv c11 c12 c44)ᵀ * (cubicElasticityMatrix c11 c12 c44)ᵀ := by
        rw [hsymm1, hsymm2]
    _ = (cubicElasticityMatrix c11 c12 c44 * cubicElasticityMatrixInv c11 c12 c44)ᵀ :=
        (Matrix.transpose_mul _ _).symm
    _ = 1ᵀ := by rw [cubicElasticityMatrix_mul_inv hbulk hdev hshear]
    _ = 1 := Matrix.transpose_one

/-- Nonsingular matrix inverse equality $(\mathcal{C}(c_{11}, c_{12}, c_{44}))^{-1} =
\mathrm{cubicElasticityMatrixInv}(c_{11}, c_{12}, c_{44})$ under nonzero cubic eigenmoduli. -/
theorem cubicElasticityMatrix_inv_eq {c11 c12 c44 : ℝ}
    (hbulk : c11 + 2 * c12 ≠ 0) (hdev : c11 - c12 ≠ 0) (hshear : c44 ≠ 0) :
    (cubicElasticityMatrix c11 c12 c44)⁻¹ = cubicElasticityMatrixInv c11 c12 c44 :=
  Matrix.inv_eq_right_inv (cubicElasticityMatrix_mul_inv hbulk hdev hshear)

/-! ### 4. Hardening Parameters, Visco-Plastic Flow Law, and Kröner–Lee Update -/

/-- Latent hardening coupling matrix $h_{\alpha\beta}$ with unit self-hardening on the diagonal and
cross-slip coupling ratio $q$ off the diagonal. -/
def latentHardeningMatrix (q : ℝ) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun α β ↦ if α = β then 1 else q

theorem latentHardeningMatrix_def (q : ℝ) (m : ℕ) :
    latentHardeningMatrix q m = Matrix.of fun α β ↦ if α = β then 1 else q := by
  rfl

@[simp, grind =]
theorem latentHardeningMatrix_apply (q : ℝ) {m : ℕ} (α β : Fin m) :
    latentHardeningMatrix q m α β = if α = β then 1 else q := by
  rfl

/-- The latent hardening coupling matrix $h_{\alpha\beta}$ is symmetric. -/
@[simp]
theorem latentHardeningMatrix_isSymm (q : ℝ) (m : ℕ) :
    (latentHardeningMatrix q m).IsSymm := by
  ext α β
  simp [latentHardeningMatrix_apply, eq_comm]

/-- Reference slip rate $\dot{\gamma}_0 = 0.001\,\mathrm{s}^{-1}$ for pure aluminum. -/
noncomputable def aluminumGammaDot0 : ℝ := 1 / 1000

/-- Initial hardening modulus $h_0 = 75 \times 10^6\,\mathrm{Pa}$ for pure aluminum. -/
noncomputable def aluminumH0 : ℝ := 75 * 10 ^ 6

/-- Initial critical resolved shear stress $\xi_0 = 31 \times 10^6\,\mathrm{Pa}$ for pure
aluminum. -/
noncomputable def aluminumXi0 : ℝ := 31 * 10 ^ 6

/-- Saturation critical resolved shear stress $\xi_\infty = 63 \times 10^6\,\mathrm{Pa}$ for
hardening pure aluminum. -/
noncomputable def aluminumXiInf : ℝ := 63 * 10 ^ 6

/-- Saturation critical resolved shear stress $\xi_\infty^\star = 7 \times 10^6\,\mathrm{Pa}$ for
softening pure aluminum. -/
noncomputable def aluminumXiInfSoft : ℝ := 7 * 10 ^ 6

/-- Latent-to-self hardening ratio $q = 1.4$ for pure FCC aluminum. -/
noncomputable def aluminumQ : ℝ := 14 / 10

/-- Rate-sensitivity power-law exponent $n = 30$ for pure FCC aluminum. -/
def aluminumN : ℕ := 30

/-- Power-law visco-plastic slip rate
$\dot{\gamma}(\tau) = \dot{\gamma}_0 |\tau / \xi|^n \mathrm{sign}(\tau)$. -/
noncomputable def viscoPlasticSlipRate (γdot0 ξ : ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  γdot0 * |τ / ξ| ^ n * Real.sign τ

theorem viscoPlasticSlipRate_def (γdot0 ξ : ℝ) (n : ℕ) (τ : ℝ) :
    viscoPlasticSlipRate γdot0 ξ n τ = γdot0 * |τ / ξ| ^ n * Real.sign τ := by
  rfl

/-- At zero resolved shear stress, the visco-plastic slip rate vanishes. -/
@[simp, grind =]
theorem viscoPlasticSlipRate_zero (γdot0 ξ : ℝ) (n : ℕ) :
    viscoPlasticSlipRate γdot0 ξ n 0 = 0 := by
  simp [viscoPlasticSlipRate]

/-- The visco-plastic slip rate is an odd function of the resolved shear stress $\tau$. -/
@[simp, grind =]
theorem viscoPlasticSlipRate_neg (γdot0 ξ : ℝ) (n : ℕ) (τ : ℝ) :
    viscoPlasticSlipRate γdot0 ξ n (-τ) = -viscoPlasticSlipRate γdot0 ξ n τ := by
  simp only [viscoPlasticSlipRate, neg_div, abs_neg, Real.sign_neg, mul_neg]

/-- Plastic dissipation nonnegativity: for $\dot{\gamma}_0 \ge 0$, the slip power
$\tau \dot{\gamma}(\tau)$ is nonnegative for every resolved shear stress $\tau$. -/
theorem mul_viscoPlasticSlipRate_nonneg {γdot0 : ℝ} (hγ : 0 ≤ γdot0) (ξ : ℝ) (n : ℕ) (τ : ℝ) :
    0 ≤ τ * viscoPlasticSlipRate γdot0 ξ n τ := by
  have h1 : 0 ≤ γdot0 * |τ / ξ| ^ n := by positivity
  have h2 : 0 ≤ Real.sign τ * τ := Real.sign_mul_nonneg τ
  calc
    0 ≤ (γdot0 * |τ / ξ| ^ n) * (Real.sign τ * τ) := mul_nonneg h1 h2
    _ = τ * viscoPlasticSlipRate γdot0 ξ n τ := by
      simp only [viscoPlasticSlipRate]
      ring

private lemma hasDerivAt_abs_pow_mul_sign {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ n * Real.sign t) ((n : ℝ) * |x| ^ (n - 1)) x := by
  obtain hx | rfl | hx := lt_trichotomy x 0
  · have h_eq : (fun t : ℝ ↦ -((-t) ^ n)) =ᶠ[nhds x] (fun t : ℝ ↦ |t| ^ n * Real.sign t) := by
      filter_upwards [gt_mem_nhds hx] with t ht
      rw [abs_of_neg ht, Real.sign_of_neg ht]
      ring
    have hd : HasDerivAt (fun t : ℝ ↦ -((-t) ^ n)) (-((n : ℝ) * (-x) ^ (n - 1) * (-1))) x :=
      ((hasDerivAt_neg x).pow n).neg
    refine (hd.congr_of_eventuallyEq h_eq.symm).congr_deriv ?_
    rw [abs_of_neg hx]
    ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hslope : (fun t : ℝ ↦ t⁻¹ • ((|0 + t| ^ n * Real.sign (0 + t)) -
        (|(0 : ℝ)| ^ n * Real.sign 0))) =ᶠ[nhdsWithin 0 {0}ᶜ] (fun t : ℝ ↦ |t| ^ (n - 1)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 0 := ht
      simp only [zero_add, Real.sign_zero, mul_zero, sub_zero, smul_eq_mul]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      simp only [Nat.succ_sub_one]
      obtain hlt | hgt := ht'.lt_or_gt
      · rw [abs_of_neg hlt, Real.sign_of_neg hlt, pow_succ]
        field_simp [ht']
      · rw [abs_of_pos hgt, Real.sign_of_pos hgt, pow_succ]
        field_simp [ht']
    refine Filter.Tendsto.congr' hslope.symm ?_
    by_cases hn1 : n = 1
    · subst hn1
      simp only [Nat.sub_self, pow_zero, Nat.cast_one, mul_one]
      exact tendsto_const_nhds
    · have hpos : 0 < n - 1 := by omega
      have hcont : Continuous (fun t : ℝ ↦ |t| ^ (n - 1)) := continuous_abs.pow (n - 1)
      have hval : (n : ℝ) * |(0 : ℝ)| ^ (n - 1) = |(0 : ℝ)| ^ (n - 1) := by
        rw [abs_zero, zero_pow hpos.ne', mul_zero]
      rw [hval]
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · have h_eq : (fun t : ℝ ↦ t ^ n) =ᶠ[nhds x] (fun t : ℝ ↦ |t| ^ n * Real.sign t) := by
      filter_upwards [lt_mem_nhds hx] with t ht
      rw [abs_of_pos ht, Real.sign_of_pos ht, mul_one]
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ n) ((n : ℝ) * x ^ (n - 1)) x := hasDerivAt_pow n x
    refine (hd.congr_of_eventuallyEq h_eq.symm).congr_deriv ?_
    rw [abs_of_pos hx]

private lemma sign_div_of_pos (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    Real.sign (t / ξ) = Real.sign t := by
  obtain ht | rfl | ht := lt_trichotomy t 0
  · rw [Real.sign_of_neg (div_neg_of_neg_of_pos ht hξ), Real.sign_of_neg ht]
  · simp
  · rw [Real.sign_of_pos (div_pos ht hξ), Real.sign_of_pos ht]

/-- Global differentiability of the visco-plastic slip rate: for every exponent $n \ge 1$ and
critical stress $\xi > 0$, $\tau \mapsto \dot{\gamma}_0 |\tau/\xi|^n \mathrm{sign}(\tau)$ is
everywhere differentiable on $\mathbb{R}$ (including at $\tau = 0$) with derivative
$(n \dot{\gamma}_0 / \xi) |\tau/\xi|^{n-1}$. -/
theorem hasDerivAt_viscoPlasticSlipRate (γdot0 : ℝ) {ξ : ℝ} (hξ : 0 < ξ) {n : ℕ} (hn : 1 ≤ n)
    (τ : ℝ) :
    HasDerivAt (viscoPlasticSlipRate γdot0 ξ n) ((n * γdot0 / ξ) * |τ / ξ| ^ (n - 1)) τ := by
  have hfn : viscoPlasticSlipRate γdot0 ξ n =
      fun t ↦ γdot0 * (|t / ξ| ^ n * Real.sign (t / ξ)) := by
    ext t
    rw [viscoPlasticSlipRate_def, sign_div_of_pos t hξ, mul_assoc]
  rw [hfn]
  have hlin : HasDerivAt (fun t : ℝ ↦ t / ξ) (1 / ξ) τ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id τ).mul_const ξ⁻¹
  have hcomp := (hasDerivAt_abs_pow_mul_sign hn (τ / ξ)).comp τ hlin
  have hmul := hcomp.const_mul γdot0
  refine hmul.congr_deriv ?_
  field_simp [hξ.ne']

/-- For $\dot{\gamma}_0 > 0$, $\xi > 0$, and $n \ge 1$, the power-law visco-plastic slip rate is
strictly monotonically increasing on $\mathbb{R}$. -/
theorem strictMono_viscoPlasticSlipRate {γdot0 ξ : ℝ} (hγ : 0 < γdot0) (hξ : 0 < ξ)
    {n : ℕ} (hn : 1 ≤ n) :
    StrictMono (viscoPlasticSlipRate γdot0 ξ n) := by
  have hcont : Continuous (viscoPlasticSlipRate γdot0 ξ n) :=
    continuous_iff_continuousAt.mpr fun τ ↦
      (hasDerivAt_viscoPlasticSlipRate γdot0 hξ hn τ).continuousAt
  have hIci : StrictMonoOn (viscoPlasticSlipRate γdot0 ξ n) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont.continuousOn fun τ hτ ↦ ?_
    rw [interior_Ici] at hτ
    have hτ_pos : 0 < τ := hτ
    rw [(hasDerivAt_viscoPlasticSlipRate γdot0 hξ hn τ).deriv]
    have hquot : 0 < |τ / ξ| := abs_pos.mpr (div_pos hτ_pos hξ).ne'
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    positivity
  intro a b hab
  obtain ha | ha := lt_or_ge a 0
  · obtain hb | hb := le_or_gt b 0
    · have hnb : 0 ≤ -b := by linarith
      have hna : 0 ≤ -a := by linarith
      have hlt : -b < -a := by linarith
      have hm := hIci hnb hna hlt
      have heq_a : viscoPlasticSlipRate γdot0 ξ n (-a) = -viscoPlasticSlipRate γdot0 ξ n a :=
        viscoPlasticSlipRate_neg γdot0 ξ n a
      have heq_b : viscoPlasticSlipRate γdot0 ξ n (-b) = -viscoPlasticSlipRate γdot0 ξ n b :=
        viscoPlasticSlipRate_neg γdot0 ξ n b
      linarith
    · have ha0 : viscoPlasticSlipRate γdot0 ξ n a < 0 := by
        have hm := hIci (le_refl (0 : ℝ)) (by linarith : 0 ≤ -a) (by linarith : 0 < -a)
        rw [viscoPlasticSlipRate_zero, viscoPlasticSlipRate_neg] at hm
        linarith
      have hb0 : 0 < viscoPlasticSlipRate γdot0 ξ n b := by
        have hm := hIci (le_refl (0 : ℝ)) hb.le hb
        rwa [viscoPlasticSlipRate_zero] at hm
      linarith
  · exact hIci ha (ha.trans hab.le) hab

/-- Backward-Euler Kröner–Lee elastic deformation-gradient update
$\boldsymbol{F}_s^e = \boldsymbol{F}_s (\boldsymbol{F}_{s-1}^p)^{-1}
(\boldsymbol{I} - \sum_{\alpha=1}^{12} \Delta\gamma^\alpha\,
\boldsymbol{m}_\alpha \otimes \boldsymbol{n}_\alpha)$. -/
noncomputable def kronerLeeElasticStep (F FpPrev : Matrix (Fin 3) (Fin 3) ℝ)
    (m n : Fin 12 → (Fin 3 → ℝ)) (Δγ : Fin 12 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  F * FpPrev⁻¹ * (1 - ∑ α, Δγ α • schmidTensor (m α) (n α))

theorem kronerLeeElasticStep_def (F FpPrev : Matrix (Fin 3) (Fin 3) ℝ)
    (m n : Fin 12 → (Fin 3 → ℝ)) (Δγ : Fin 12 → ℝ) :
    kronerLeeElasticStep F FpPrev m n Δγ =
      F * FpPrev⁻¹ * (1 - ∑ α, Δγ α • schmidTensor (m α) (n α)) := by
  rfl

/-- Elastic push-forward $\boldsymbol{m}^\star = \boldsymbol{F}^e \boldsymbol{m}$ of a lattice
plane normal into the deformed configuration. -/
def rotatedNormal (Fe : Matrix (Fin 3) (Fin 3) ℝ) (m : Fin 3 → ℝ) : Fin 3 → ℝ :=
  Fe.mulVec m

theorem rotatedNormal_def (Fe : Matrix (Fin 3) (Fin 3) ℝ) (m : Fin 3 → ℝ) :
    rotatedNormal Fe m = Fe.mulVec m := by
  rfl

@[simp, grind =]
theorem rotatedNormal_apply (Fe : Matrix (Fin 3) (Fin 3) ℝ) (m : Fin 3 → ℝ) (i : Fin 3) :
    rotatedNormal Fe m i = dotProduct (Fe i) m := by
  rfl

/-- At zero plastic slip increments $\Delta\gamma = 0$, the Kröner–Lee elastic update reduces to
$\boldsymbol{F} (\boldsymbol{F}_{s-1}^p)^{-1}$. -/
@[simp, grind =]
theorem kronerLeeElasticStep_zero (F FpPrev : Matrix (Fin 3) (Fin 3) ℝ)
    (m n : Fin 12 → (Fin 3 → ℝ)) :
    kronerLeeElasticStep F FpPrev m n 0 = F * FpPrev⁻¹ := by
  simp [kronerLeeElasticStep]

/-- At zero plastic slip increments $\Delta\gamma = 0$ with invertible prior plastic deformation
gradient $\boldsymbol{F}_{s-1}^p$, the multiplicative decomposition
$\boldsymbol{F}^e \boldsymbol{F}_{s-1}^p = \boldsymbol{F}$ holds identically. -/
theorem kronerLeeElasticStep_zero_mul (F FpPrev : Matrix (Fin 3) (Fin 3) ℝ)
    (m n : Fin 12 → (Fin 3 → ℝ)) (hFp : IsUnit FpPrev.det) :
    kronerLeeElasticStep F FpPrev m n 0 * FpPrev = F := by
  rw [kronerLeeElasticStep_zero, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hFp, Matrix.mul_one]

/-- Isochoric incremental plastic velocity gradient: for any twelve orthogonal slip systems
($\boldsymbol{m}_\alpha \cdot \boldsymbol{n}_\alpha = 0$), the incremental plastic distortion
$\sum_{\alpha=1}^{12} \Delta\gamma^\alpha\, \boldsymbol{m}_\alpha \otimes \boldsymbol{n}_\alpha$
is traceless. -/
theorem trace_sum_smul_schmidTensor_eq_zero {m n : Fin 12 → (Fin 3 → ℝ)}
    (hmn : ∀ α, dotProduct (m α) (n α) = 0) (Δγ : Fin 12 → ℝ) :
    Matrix.trace (∑ α, Δγ α • schmidTensor (m α) (n α)) = 0 := by
  rw [Matrix.trace_sum]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  rw [Matrix.trace_smul, trace_schmidTensor, hmn α, smul_zero]

end Papers.arxiv_2401_15962.CrystalPlasticity
