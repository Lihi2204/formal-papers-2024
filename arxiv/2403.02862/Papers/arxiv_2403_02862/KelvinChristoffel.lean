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

public import Papers.arxiv_2403_02862.VoigtElasticity
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kelvin–Christoffel Matrix, Voigt Factorization, and Isotropic / VTI Examples

Subsections 2.4–2.5 of Ha Pham, Florian Faucher, and Hélène Barucq, *Numerical investigation of
stabilization in the Hybridizable Discontinuous Galerkin method for linear anisotropic elastic
equation* (`arXiv:2403.02862v2`).

Formalizes the $3 \times 3$ Kelvin–Christoffel acoustic matrix
$\boldsymbol{\Gamma}(\boldsymbol{\nu})$, the directional $3 \times 6$ Voigt operators
$\mathbb{A}(\boldsymbol{\xi})$ and $\mathbb{A}^\dagger(\boldsymbol{\xi})$, the exact Voigt
factorization $\boldsymbol{\Gamma}(\boldsymbol{\nu}) =
\mathbb{A}(\boldsymbol{\nu}) \, {}^\dagger\overset{=}{\mathbf{C}}{}^\dagger \,
\mathbb{A}^t(\boldsymbol{\nu})$, symmetry and strict positive definiteness on nonzero wave
directions, and explicit isotropic and vertical transverse isotropic (VTI) specializations.

## Main declarations

- `Papers.arxiv_2403_02862.kelvinChristoffel`, `Papers.arxiv_2403_02862.voigtMatAx`,
  `Papers.arxiv_2403_02862.voigtMatAy`, `Papers.arxiv_2403_02862.voigtMatAz`,
  `Papers.arxiv_2403_02862.voigtMatA`, `Papers.arxiv_2403_02862.voigtMatADagger`,
  `Papers.arxiv_2403_02862.voigtMatADagger_explicit`,
  `Papers.arxiv_2403_02862.voigtMatA_transpose_mulVec`,
  `Papers.arxiv_2403_02862.mulVec_eq_voigtMatADagger_mulVec`,
  `Papers.arxiv_2403_02862.kelvinChristoffel_eq_voigt`,
  `Papers.arxiv_2403_02862.dotProduct_kelvinChristoffel_mulVec`.
- `Papers.arxiv_2403_02862.IsHookePosDef`,
  `Papers.arxiv_2403_02862.isHookePosDef_iff_posDef_voigtMatrix`,
  `Papers.arxiv_2403_02862.posDef_kelvinChristoffel`.
- `Papers.arxiv_2403_02862.isoStiffnessVoigt`, `Papers.arxiv_2403_02862.isoStiffnessTensor`,
  `Papers.arxiv_2403_02862.isoStiffnessTensor_eq_isotropicElasticity`,
  `Papers.arxiv_2403_02862.youngModulus`, `Papers.arxiv_2403_02862.poissonRatio`,
  `Papers.arxiv_2403_02862.isoComplianceVoigt`,
  `Papers.arxiv_2403_02862.isoComplianceVoigt_mul_voigtDoubleDagger`,
  `Papers.arxiv_2403_02862.isHookePosDef_isoStiffnessTensor`,
  `Papers.arxiv_2403_02862.kelvinChristoffel_iso`,
  `Papers.arxiv_2403_02862.kelvinChristoffel_iso_wavespeed`,
  `Papers.arxiv_2403_02862.kelvinChristoffel_iso_mulVec_parallel`,
  `Papers.arxiv_2403_02862.kelvinChristoffel_iso_mulVec_perp`.
- `Papers.arxiv_2403_02862.vtiStiffnessVoigt`, `Papers.arxiv_2403_02862.vtiStiffnessTensor`,
  `Papers.arxiv_2403_02862.isHookePosDef_vtiStiffnessTensor`,
  `Papers.arxiv_2403_02862.vtiKelvinChristoffel`,
  `Papers.arxiv_2403_02862.kelvinChristoffel_vti`.

## Source correspondence

- `sections/02-gennotation.tex`:
  - `\label{subsection:KVmatrix}`,
    `\label{bbAmat::def}`: `kelvinChristoffel`, `posDef_kelvinChristoffel`, `voigtMatAx`,
    `voigtMatAy`, `voigtMatAz`, `voigtMatA`, `voigtMatADagger`, `kelvinChristoffel_eq_voigt`.
  - `\label{iso_stiffness_voigt}`, `\label{KC_iso}`: `isoStiffnessVoigt`, `isoStiffnessTensor`,
    `isoComplianceVoigt`, `youngModulus`, `poissonRatio`,
    `isoComplianceVoigt_mul_voigtDoubleDagger`, `kelvinChristoffel_iso`,
    `kelvinChristoffel_iso_wavespeed`, `kelvinChristoffel_iso_mulVec_parallel`,
    `kelvinChristoffel_iso_mulVec_perp`.
  - `\label{vti_stiffness_voigt}`, `\label{KC_vti}`: `vtiStiffnessVoigt`, `vtiStiffnessTensor`,
    `isHookePosDef_vtiStiffnessTensor`, `vtiKelvinChristoffel`, `kelvinChristoffel_vti`.
- `sections/04-discretization.tex`:
  - `\label{nu_v_tau_voigt}`: `mulVec_eq_voigtMatADagger_mulVec`.

## Formalization Notes

- `sections/02-gennotation.tex` (lines 370–373, following `\label{KC_iso}`): the simple
  longitudinal eigenvalue of $\boldsymbol{\Gamma}_{\mathrm{iso}}(\boldsymbol{\nu})$ on unit
  normals is $\lambda + 2\mu = \rho c_{\mathrm{P}}^2$ rather than $\lambda + \mu = \rho
  c_{\mathrm{P}}^2$, proved in `kelvinChristoffel_iso_mulVec_parallel`.
- `sections/02-gennotation.tex` (lines 396–403): entries $(1, 2)$ and $(2, 3)$
  of $\boldsymbol{\Gamma}_{\mathrm{VTI}}(\boldsymbol{\nu})$ are transposed in the displayed
  matrix; `kelvinChristoffel_vti` proves the exact entries $(C_{11} - C_{66})\nu_x\nu_y$ at
  $(1, 2)$ and $(C_{13} + C_{44})\nu_y\nu_z$ at $(2, 3)$.
-/

public section

namespace Papers.arxiv_2403_02862

open Matrix Elasticity
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Kelvin–Christoffel Matrix and Voigt Factorization -/

/-- The $3 \times 3$ Kelvin–Christoffel matrix
$\boldsymbol{\Gamma}(\boldsymbol{\nu})_{jk} = \sum_{i,l=1}^3 \nu_i c_{ijkl} \nu_l$. -/
def kelvinChristoffel {R : Type*} [CommSemiring R] (C : FourthOrderGen R)
    (ν : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun j k ↦ ∑ i : Fin 3, ∑ l : Fin 3, ν i * C i j k l * ν l

theorem kelvinChristoffel_def {R : Type*} [CommSemiring R] (C : FourthOrderGen R)
    (ν : Fin 3 → R) :
    kelvinChristoffel C ν =
      Matrix.of fun j k ↦ ∑ i : Fin 3, ∑ l : Fin 3, ν i * C i j k l * ν l := by rfl

@[simp, grind =]
theorem kelvinChristoffel_apply {R : Type*} [CommSemiring R] (C : FourthOrderGen R)
    (ν : Fin 3 → R) (j k : Fin 3) :
    kelvinChristoffel C ν j k = ∑ i : Fin 3, ∑ l : Fin 3, ν i * C i j k l * ν l := by rfl

/-- Evenness $\boldsymbol{\Gamma}(-\boldsymbol{\nu}) = \boldsymbol{\Gamma}(\boldsymbol{\nu})$. -/
@[simp]
theorem kelvinChristoffel_neg {R : Type*} [CommRing R] (C : FourthOrderGen R)
    (ν : Fin 3 → R) :
    kelvinChristoffel C (-ν) = kelvinChristoffel C ν := by
  ext j k
  simp only [kelvinChristoffel_apply, Pi.neg_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem cons_val_five {α : Type*} (x : α) (u : Fin 5 → α) :
    Matrix.vecCons x u 5 = u 4 := rfl

/-- Symmetry of $\boldsymbol{\Gamma}(\boldsymbol{\nu})$ when $\mathbf{C} \in \mathcal{S}_4(R)$. -/
theorem isSymm_kelvinChristoffel {R : Type*} [CommSemiring R] {C : FourthOrderGen R}
    (hC : IsElasticSymm C) (ν : Fin 3 → R) :
    (kelvinChristoffel C ν).IsSymm := by
  have hC' := isElasticSymm_iff.mp hC
  ext j k
  simp only [transpose_apply, kelvinChristoffel_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hsym : C i k j l = C l j k i := by
    calc C i k j l = C j l i k := (hC' j l i k).2.2
      _ = C l j i k := (hC' l j i k).1
      _ = C l j k i := (hC' l j k i).2.1
  rw [hsym]
  ring

/-- Elementary $3 \times 6$ Voigt operator matrix $\mathbb{A}_x$. -/
noncomputable def voigtMatAx (R : Type*) [CommRing R] [Invertible (2 : R)] :
    Matrix (Fin 3) (Fin 6) R :=
  Matrix.of ![![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, ⅟(2 : R)], ![0, 0, 0, 0, ⅟(2 : R), 0]]

theorem voigtMatAx_def (R : Type*) [CommRing R] [Invertible (2 : R)] :
    voigtMatAx R =
      Matrix.of ![![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, ⅟(2 : R)], ![0, 0, 0, 0, ⅟(2 : R), 0]] := by
  rfl

/-- Elementary $3 \times 6$ Voigt operator matrix $\mathbb{A}_y$. -/
noncomputable def voigtMatAy (R : Type*) [CommRing R] [Invertible (2 : R)] :
    Matrix (Fin 3) (Fin 6) R :=
  Matrix.of ![![0, 0, 0, 0, 0, ⅟(2 : R)], ![0, 1, 0, 0, 0, 0], ![0, 0, 0, ⅟(2 : R), 0, 0]]

theorem voigtMatAy_def (R : Type*) [CommRing R] [Invertible (2 : R)] :
    voigtMatAy R =
      Matrix.of ![![0, 0, 0, 0, 0, ⅟(2 : R)], ![0, 1, 0, 0, 0, 0], ![0, 0, 0, ⅟(2 : R), 0, 0]] := by
  rfl

/-- Elementary $3 \times 6$ Voigt operator matrix $\mathbb{A}_z$. -/
noncomputable def voigtMatAz (R : Type*) [CommRing R] [Invertible (2 : R)] :
    Matrix (Fin 3) (Fin 6) R :=
  Matrix.of ![![0, 0, 0, 0, ⅟(2 : R), 0], ![0, 0, 0, ⅟(2 : R), 0, 0], ![0, 0, 1, 0, 0, 0]]

theorem voigtMatAz_def (R : Type*) [CommRing R] [Invertible (2 : R)] :
    voigtMatAz R =
      Matrix.of ![![0, 0, 0, 0, ⅟(2 : R), 0], ![0, 0, 0, ⅟(2 : R), 0, 0], ![0, 0, 1, 0, 0, 0]] := by
  rfl

/-- Directional $3 \times 6$ Voigt matrix $\mathbb{A}(\boldsymbol{\xi}) =
\sum_{I=x,y,z} \xi_I \mathbb{A}_I$. -/
noncomputable def voigtMatA {R : Type*} [CommRing R] [Invertible (2 : R)] (ξ : Fin 3 → R) :
    Matrix (Fin 3) (Fin 6) R :=
  ξ 0 • voigtMatAx R + ξ 1 • voigtMatAy R + ξ 2 • voigtMatAz R

theorem voigtMatA_def {R : Type*} [CommRing R] [Invertible (2 : R)] (ξ : Fin 3 → R) :
    voigtMatA ξ = ξ 0 • voigtMatAx R + ξ 1 • voigtMatAy R + ξ 2 • voigtMatAz R := by rfl

/-- Scaled directional $3 \times 6$ Voigt matrix $\mathbb{A}^\dagger(\boldsymbol{\xi}) =
\mathbb{A}(\boldsymbol{\xi}) D^\dagger$. -/
noncomputable def voigtMatADagger {R : Type*} [CommRing R] [Invertible (2 : R)]
    (ξ : Fin 3 → R) : Matrix (Fin 3) (Fin 6) R :=
  voigtMatA ξ * voigtDaggerDiag R

theorem voigtMatADagger_def {R : Type*} [CommRing R] [Invertible (2 : R)] (ξ : Fin 3 → R) :
    voigtMatADagger ξ = voigtMatA ξ * voigtDaggerDiag R := by rfl

/-- Linear expansion of $\mathbb{A}^\dagger(\boldsymbol{\xi})$ in the elementary scaled matrices
$\mathbb{A}_I^\dagger = \mathbb{A}_I D^\dagger$. -/
theorem voigtMatADagger_eq_sum {R : Type*} [CommRing R] [Invertible (2 : R)] (ξ : Fin 3 → R) :
    voigtMatADagger ξ =
      ξ 0 • (voigtMatAx R * voigtDaggerDiag R) +
      ξ 1 • (voigtMatAy R * voigtDaggerDiag R) +
      ξ 2 • (voigtMatAz R * voigtDaggerDiag R) := by
  rw [voigtMatADagger_def, voigtMatA_def, Matrix.add_mul, Matrix.add_mul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]

/-- Explicit fraction-free entries of $\mathbb{A}^\dagger(\boldsymbol{\xi})$. -/
theorem voigtMatADagger_explicit {R : Type*} [CommRing R] [Invertible (2 : R)] (ξ : Fin 3 → R) :
    voigtMatADagger ξ =
      Matrix.of ![![ξ 0, 0, 0, 0, ξ 2, ξ 1],
                  ![0, ξ 1, 0, ξ 2, 0, ξ 0],
                  ![0, 0, ξ 2, ξ 1, ξ 0, 0]] := by
  have htwo : ⅟(2 : R) * 2 = 1 := invOf_mul_self (2 : R)
  ext i J
  fin_cases i <;> fin_cases J <;>
    simp [voigtMatADagger_def, voigtMatA_def, voigtMatAx_def, voigtMatAy_def, voigtMatAz_def,
      voigtDaggerDiag_def, cons_val_five, mul_assoc, htwo]

/-- Transpose action identity $\mathbb{A}^t(\boldsymbol{\nu}) \mathbf{w} =
\overrightarrow{\boldsymbol{\nu} \odot \mathbf{w}}$. -/
theorem voigtMatA_transpose_mulVec {R : Type*} [CommRing R] [Invertible (2 : R)]
    (ν w : Fin 3 → R) :
    (voigtMatA ν)ᵀ *ᵥ w = voigtVecGen (symOuterProd ν w) := by
  have htwo : (⅟(2 : R) : R) * 2 = 1 := invOf_mul_self (2 : R)
  ext J
  fin_cases J <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, mulVec, dotProduct,
      Fin.sum_univ_three, transpose_apply, voigtMatA_def, voigtMatAx_def, voigtMatAy_def,
      voigtMatAz_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, of_apply,
      cons_val_zero, cons_val_one, cons_val_two, cons_val_three, cons_val_four, cons_val_five,
      head_cons, tail_cons, voigtVecGen_apply, Elasticity.voigtIdx_zero,
      Elasticity.voigtIdx_one, Elasticity.voigtIdx_two, Elasticity.voigtIdx_three,
      Elasticity.voigtIdx_four, Elasticity.voigtIdx_five, symOuterProd_apply]
  · linear_combination -(ν 0 * w 0) * htwo
  · linear_combination -(ν 1 * w 1) * htwo
  · linear_combination -(ν 2 * w 2) * htwo
  · ring
  · ring
  · ring

/-- Traction identity in Voigt notation: for symmetric $\boldsymbol{\sigma} \in \mathcal{S}_2(R)$,
$\boldsymbol{\sigma} \boldsymbol{\nu} =
\mathbb{A}^\dagger(\boldsymbol{\nu}) \overrightarrow{\boldsymbol{\sigma}}$. -/
theorem mulVec_eq_voigtMatADagger_mulVec {R : Type*} [CommRing R] [Invertible (2 : R)]
    {σ : Matrix (Fin 3) (Fin 3) R} (hσ : σ.IsSymm) (ν : Fin 3 → R) :
    σ *ᵥ ν = voigtMatADagger ν *ᵥ voigtVecGen σ := by
  rw [voigtMatADagger_explicit]
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, mulVec, dotProduct,
      Fin.sum_univ_three, Fin.sum_univ_six, of_apply, cons_val_zero, cons_val_one, cons_val_two,
      cons_val_three, cons_val_four, cons_val_five, head_cons, tail_cons, voigtVecGen_apply,
      Elasticity.voigtIdx_zero, Elasticity.voigtIdx_one, Elasticity.voigtIdx_two,
      Elasticity.voigtIdx_three, Elasticity.voigtIdx_four, Elasticity.voigtIdx_five]
  · ring
  · rw [hσ.apply 1 0]; ring
  · rw [hσ.apply 2 0, hσ.apply 2 1]; ring

/-- Voigt factorization of the Kelvin–Christoffel matrix:
$\boldsymbol{\Gamma}(\boldsymbol{\nu}) =
\mathbb{A}(\boldsymbol{\nu}) \, {}^\dagger\overset{=}{\mathbf{C}}{}^\dagger \,
\mathbb{A}^t(\boldsymbol{\nu}) =
\mathbb{A}^\dagger(\boldsymbol{\nu}) \, \overset{=}{\mathbf{C}} \,
(\mathbb{A}^\dagger(\boldsymbol{\nu}))^t$. -/
theorem kelvinChristoffel_eq_voigt {R : Type*} [CommRing R] [Invertible (2 : R)]
    {C : FourthOrderGen R} (hC : IsElasticSymm C) (ν : Fin 3 → R) :
    kelvinChristoffel C ν = voigtMatA ν * voigtDoubleDagger C * (voigtMatA ν)ᵀ ∧
      voigtMatA ν * voigtDoubleDagger C * (voigtMatA ν)ᵀ =
        voigtMatADagger ν * voigtTensorMat C * (voigtMatADagger ν)ᵀ := by
  have hC' := isElasticSymm_iff.mp hC
  have h10 : ∀ c d, C 1 0 c d = C 0 1 c d := fun c d ↦ (hC' 0 1 c d).1
  have h20 : ∀ c d, C 2 0 c d = C 0 2 c d := fun c d ↦ (hC' 0 2 c d).1
  have h21 : ∀ c d, C 2 1 c d = C 1 2 c d := fun c d ↦ (hC' 1 2 c d).1
  have hr10 : ∀ a b, C a b 1 0 = C a b 0 1 := fun a b ↦ (hC' a b 0 1).2.1
  have hr20 : ∀ a b, C a b 2 0 = C a b 0 2 := fun a b ↦ (hC' a b 0 2).2.1
  have hr21 : ∀ a b, C a b 2 1 = C a b 1 2 := fun a b ↦ (hC' a b 1 2).2.1
  have hstep : voigtMatA ν * voigtDoubleDagger C * (voigtMatA ν)ᵀ =
      voigtMatADagger ν * voigtTensorMat C * (voigtMatADagger ν)ᵀ := by
    rw [voigtMatADagger_def, transpose_mul, (isSymm_voigtDaggerDiag R).eq, voigtDoubleDagger_def]
    simp only [Matrix.mul_assoc]
  refine ⟨?_, hstep⟩
  rw [hstep, voigtMatADagger_explicit]
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, kelvinChristoffel_apply,
      Matrix.mul_apply, transpose_apply, Fin.sum_univ_three, Fin.sum_univ_six, of_apply,
      cons_val_zero, cons_val_one, cons_val_two, cons_val_three, cons_val_four, cons_val_five,
      head_cons, tail_cons, voigtTensorMat_apply, Elasticity.voigtIdx_zero,
      Elasticity.voigtIdx_one, Elasticity.voigtIdx_two, Elasticity.voigtIdx_three,
      Elasticity.voigtIdx_four, Elasticity.voigtIdx_five, h10, h20, h21, hr10, hr20, hr21] <;>
    ring

/-- Quadratic form identity $\mathbf{w} \cdot \boldsymbol{\Gamma}(\boldsymbol{\nu}) \mathbf{w} =
(\boldsymbol{\nu} \odot \mathbf{w}) : \mathbf{C} : (\boldsymbol{\nu} \odot \mathbf{w})$. -/
theorem dotProduct_kelvinChristoffel_mulVec {R : Type*} [CommRing R] [Invertible (2 : R)]
    {C : FourthOrderGen R} (hC : IsElasticSymm C) (ν w : Fin 3 → R) :
    w ⬝ᵥ (kelvinChristoffel C ν *ᵥ w) =
      tensorBilin (symOuterProd ν w) C (symOuterProd ν w) := by
  rw [(kelvinChristoffel_eq_voigt hC ν).1, Matrix.mul_assoc, ← mulVec_mulVec,
    dotProduct_mulVec, ← mulVec_transpose, ← mulVec_mulVec, voigtMatA_transpose_mulVec,
    ← (voigtVecDagger_tensorAct hC (isSymm_symOuterProd ν w)).1,
    ← (matContract_eq_voigt (isSymm_symOuterProd ν w)
      (isSymm_tensorAct hC (symOuterProd ν w))).1,
    tensorBilin_def]

/-! ### 2. Positive Definiteness of the Kelvin–Christoffel Matrix -/

/-- Positive-definiteness predicate on a real fourth-order Hooke stiffness tensor $\mathbf{C}$:
full Hooke symmetry plus strict positivity $\langle \mathbf{C}\boldsymbol{\epsilon},
\boldsymbol{\epsilon}\rangle > 0$ on all nonzero symmetric strains. -/
def IsHookePosDef (C : Elasticity.FourthOrderTensor (Fin 3)) : Prop :=
  Elasticity.IsHookeTensor C ∧
    ∀ E : Matrix (Fin 3) (Fin 3) ℝ, E.IsSymm → E ≠ 0 → 0 < ⟪Elasticity.applyMatrix C E, E⟫_ℝ

theorem isHookePosDef_def (C : Elasticity.FourthOrderTensor (Fin 3)) :
    IsHookePosDef C = (Elasticity.IsHookeTensor C ∧
      ∀ E : Matrix (Fin 3) (Fin 3) ℝ, E.IsSymm → E ≠ 0 →
        0 < ⟪Elasticity.applyMatrix C E, E⟫_ℝ) := by rfl

/-- Equivalent characterization of `IsHookePosDef C` via positive definiteness of the $6 \times 6$
Voigt matrix $\overset{=}{\mathbf{C}}$. -/
theorem isHookePosDef_iff_posDef_voigtMatrix {C : Elasticity.FourthOrderTensor (Fin 3)}
    (hC : Elasticity.IsHookeTensor C) :
    IsHookePosDef C ↔ (Elasticity.voigtMatrixOfTensor C).PosDef := by
  obtain ⟨hmin, hmaj⟩ := Elasticity.isHookeTensor_iff.mp hC
  have hm_ne : ∀ k : Fin 6, Elasticity.voigtMult k ≠ 0 := fun k ↦ by
    fin_cases k <;>
      simp [Elasticity.voigtMult_zero, Elasticity.voigtMult_one, Elasticity.voigtMult_two,
        Elasticity.voigtMult_three, Elasticity.voigtMult_four, Elasticity.voigtMult_five]
  constructor
  · rintro ⟨_, hpos⟩
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Elasticity.voigtMatrixOfTensor_isSymm hmaj, fun x hx ↦ ?_⟩
    let Dinv : Fin 6 → ℝ := fun k ↦ (Elasticity.voigtMult k)⁻¹ * x k
    have hDinv_ne : Dinv ≠ 0 := by
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
      exact Function.ne_iff.mpr ⟨k, mul_ne_zero (inv_ne_zero (hm_ne k)) hk⟩
    let E := Elasticity.voigtToMatrix Dinv
    have hEsym : E.IsSymm := Elasticity.isSymm_voigtToMatrix Dinv
    have hEne : E ≠ 0 := fun h0 ↦ hDinv_ne (by
      have hv := congrArg Elasticity.voigtVec h0
      rwa [Elasticity.voigtVec_voigtToMatrix, Elasticity.voigtVec_zero] at hv)
    have hq := hpos E hEsym hEne
    have hquad := Elasticity.hookeStoredEnergy_eq_voigt_quad hmin hEsym
    rw [Elasticity.hookeStoredEnergy_def, Elasticity.voigtVec_voigtToMatrix] at hquad
    have hmul : ∀ k : Fin 6, Elasticity.voigtMult k * Dinv k = x k := fun k ↦
      mul_inv_cancel_left₀ (hm_ne k) (x k)
    simp_rw [hmul] at hquad
    have hdot : star x ⬝ᵥ (Elasticity.voigtMatrixOfTensor C *ᵥ x) =
        ∑ a : Fin 6, ∑ b : Fin 6, x a * Elasticity.voigtMatrixOfTensor C a b * x b := by
      simp [star_trivial, dotProduct, mulVec, Finset.mul_sum, mul_assoc]
    rw [hdot]
    linarith
  · intro hpd
    rw [Matrix.posDef_iff_dotProduct_mulVec] at hpd
    refine ⟨hC, fun E hEsym hEne ↦ ?_⟩
    let y : Fin 6 → ℝ := fun k ↦ Elasticity.voigtMult k * Elasticity.voigtVec E k
    have hy : y ≠ 0 := by
      have hvne : Elasticity.voigtVec E ≠ 0 := fun h0 ↦ hEne (by
        rw [← Elasticity.voigtToMatrix_voigtVec hEsym, h0, ← voigtMatGen_real_eq]
        ext i j; simp)
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hvne
      exact Function.ne_iff.mpr ⟨k, mul_ne_zero (hm_ne k) hk⟩
    have hpos := hpd.2 hy
    have hquad := Elasticity.hookeStoredEnergy_eq_voigt_quad hmin hEsym
    rw [Elasticity.hookeStoredEnergy_def] at hquad
    have hdot : star y ⬝ᵥ (Elasticity.voigtMatrixOfTensor C *ᵥ y) =
        ∑ a : Fin 6, ∑ b : Fin 6, y a * Elasticity.voigtMatrixOfTensor C a b * y b := by
      simp [star_trivial, dotProduct, mulVec, Finset.mul_sum, mul_assoc]
    rw [hdot] at hpos
    linarith

/-- For any positive-definite Hooke stiffness tensor $\mathbf{C}$ and nonzero wave normal
$\boldsymbol{\nu} \in \mathbb{R}^3 \setminus \{0\}$, the Kelvin–Christoffel matrix
$\boldsymbol{\Gamma}(\boldsymbol{\nu})$ is symmetric positive definite. -/
theorem posDef_kelvinChristoffel {C : Elasticity.FourthOrderTensor (Fin 3)}
    (hC : IsHookePosDef C) {ν : Fin 3 → ℝ} (hν : ν ≠ 0) :
    (kelvinChristoffel C ν).PosDef := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  have hsym : IsElasticSymm C := isElasticSymm_real_iff.mpr hC.1
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isSymm_kelvinChristoffel hsym ν, fun w hw ↦ ?_⟩
  rw [star_trivial, dotProduct_kelvinChristoffel_mulVec hsym ν w, tensorBilin_def,
    matContract_real_eq_frobenius, tensorAct_real_eq, real_inner_comm]
  exact hC.2 (symOuterProd ν w) (isSymm_symOuterProd ν w)
    ((symOuterProd_eq_zero_iff hν w).not.mpr hw)

/-! ### 3. Isotropic and Vertical Transverse Isotropic (VTI) Examples -/

/-- Voigt $6 \times 6$ stiffness matrix $\overset{=}{\mathbf{C}}_{\mathrm{iso}}$ of a
three-dimensional isotropic elastic material with Lamé parameters $\lambda, \mu$. -/
def isoStiffnessVoigt (lam mu : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of
    ![![lam + 2 * mu, lam, lam, 0, 0, 0],
      ![lam, lam + 2 * mu, lam, 0, 0, 0],
      ![lam, lam, lam + 2 * mu, 0, 0, 0],
      ![0, 0, 0, mu, 0, 0],
      ![0, 0, 0, 0, mu, 0],
      ![0, 0, 0, 0, 0, mu]]

theorem isoStiffnessVoigt_def (lam mu : ℝ) :
    isoStiffnessVoigt lam mu = Matrix.of
      ![![lam + 2 * mu, lam, lam, 0, 0, 0],
        ![lam, lam + 2 * mu, lam, 0, 0, 0],
        ![lam, lam, lam + 2 * mu, 0, 0, 0],
        ![0, 0, 0, mu, 0, 0],
        ![0, 0, 0, 0, mu, 0],
        ![0, 0, 0, 0, 0, mu]] := by rfl

/-- Symmetry of $\overset{=}{\mathbf{C}}_{\mathrm{iso}}$. -/
theorem isSymm_isoStiffnessVoigt (lam mu : ℝ) : (isoStiffnessVoigt lam mu).IsSymm := by
  ext a b; fin_cases a <;> fin_cases b <;> rfl

/-- Fourth-order isotropic stiffness tensor $\mathbf{C}_{\mathrm{iso}}(\lambda, \mu) \in
\mathcal{S}_4(\mathbb{R})$. -/
def isoStiffnessTensor (lam mu : ℝ) : Elasticity.FourthOrderTensor (Fin 3) :=
  voigtToTensorGen (isoStiffnessVoigt lam mu)

theorem isoStiffnessTensor_def (lam mu : ℝ) :
    isoStiffnessTensor lam mu = voigtToTensorGen (isoStiffnessVoigt lam mu) := by rfl

/-- Hooke symmetry of $\mathbf{C}_{\mathrm{iso}}(\lambda, \mu)$. -/
theorem isHookeTensor_isoStiffnessTensor (lam mu : ℝ) :
    Elasticity.IsHookeTensor (isoStiffnessTensor lam mu) :=
  isElasticSymm_real_iff.mp (isElasticSymm_voigtToTensorGen (isSymm_isoStiffnessVoigt lam mu))

/-- `isoStiffnessTensor lam mu` agrees with `Elasticity.isotropicElasticity (lam + 2/3 * mu) mu`. -/
theorem isoStiffnessTensor_eq_isotropicElasticity (lam mu : ℝ) :
    isoStiffnessTensor lam mu = Elasticity.isotropicElasticity (lam + (2 / 3 : ℝ) * mu) mu := by
  have hR : IsElasticSymm (Elasticity.isotropicElasticity (lam + (2 / 3 : ℝ) * mu) mu :
      Elasticity.FourthOrderTensor (Fin 3)) := by
    rw [isElasticSymm_real_iff, Elasticity.isHookeTensor_iff, Elasticity.isotropicElasticity_def]
    exact ⟨Elasticity.hasMinorSymm_isotropicTensor _ _,
      Elasticity.hasMajorSymm_isotropicTensor _ _⟩
  rw [← voigtToTensorGen_voigtTensorMat hR, isoStiffnessTensor_def]
  congr 1
  have hcard : (Fintype.card (Fin 3) : ℝ) = 3 := by norm_num
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, isoStiffnessVoigt_def,
      voigtTensorMat_apply, Elasticity.voigtIdx_zero, Elasticity.voigtIdx_one,
      Elasticity.voigtIdx_two, Elasticity.voigtIdx_three, Elasticity.voigtIdx_four,
      Elasticity.voigtIdx_five, Elasticity.isotropicElasticity_def,
      Elasticity.isotropicTensor_apply, Elasticity.deviatoricProjector_apply,
      Elasticity.sphericalProjector_apply, Elasticity.symmIdentity_apply, hcard, of_apply,
      cons_val_zero, cons_val_one, cons_val_two, cons_val_three, cons_val_four, cons_val_five,
      head_cons, tail_cons, Matrix.one_apply, Fin.reduceEq, ↓reduceIte] <;>
    ring

/-- Action of $\mathbf{C}_{\mathrm{iso}}(\lambda, \mu)$ on any symmetric $3 \times 3$ strain:
$\mathbf{C}_{\mathrm{iso}} \boldsymbol{\epsilon} = \lambda (\mathrm{tr}\,\boldsymbol{\epsilon})
\mathbb{Id} + 2 \mu \boldsymbol{\epsilon}$. -/
theorem applyMatrix_isoStiffnessTensor {lam mu : ℝ} {ε : Matrix (Fin 3) (Fin 3) ℝ}
    (hε : ε.IsSymm) :
    Elasticity.applyMatrix (isoStiffnessTensor lam mu) ε =
      lam • ε.trace • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (2 * mu) • ε := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Elasticity.applyMatrix_apply, isoStiffnessTensor_def, voigtToTensorGen_apply,
      ismMap_zero_zero, ismMap_one_one, ismMap_two_two, ismMap_one_two, ismMap_two_one,
      ismMap_zero_two, ismMap_two_zero, ismMap_zero_one, ismMap_one_zero,
      isoStiffnessVoigt_def, of_apply, cons_val_zero, cons_val_one, cons_val_two, cons_val_three,
      cons_val_four, cons_val_five, head_cons, tail_cons, Fin.sum_univ_three, Matrix.trace,
      Matrix.diag_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      Fin.reduceEq, ↓reduceIte, hε.apply 1 0, hε.apply 2 0, hε.apply 2 1] <;>
    ring

/-- Young modulus $E = \frac{(3\lambda + 2\mu)\mu}{\lambda + \mu}$. -/
noncomputable def youngModulus (lam mu : ℝ) : ℝ :=
  (3 * lam + 2 * mu) * mu / (lam + mu)

/-- Poisson ratio $\nu = \frac{\lambda}{2(\lambda + \mu)}$. -/
noncomputable def poissonRatio (lam mu : ℝ) : ℝ :=
  lam / (2 * (lam + mu))

/-- Non-vanishing of $E$ and exact ratio identity
$\frac{\nu}{E} = \frac{\lambda}{2\mu(3\lambda + 2\mu)}$. -/
theorem poissonRatio_div_youngModulus {lam mu : ℝ} (hmu : mu ≠ 0)
    (hbulk : 3 * lam + 2 * mu ≠ 0) (hlm : lam + mu ≠ 0) :
    youngModulus lam mu ≠ 0 ∧
      poissonRatio lam mu / youngModulus lam mu = lam / (2 * mu * (3 * lam + 2 * mu)) := by
  refine ⟨div_ne_zero (mul_ne_zero hbulk hmu) hlm, ?_⟩
  dsimp [poissonRatio, youngModulus]
  field_simp [hmu, hlm]

/-- Voigt $6 \times 6$ compliance matrix $\overset{=}{\mathbf{S}}_{\mathrm{iso}}$. -/
noncomputable def isoComplianceVoigt (E nu mu : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of
    ![![1 / E, -nu / E, -nu / E, 0, 0, 0],
      ![-nu / E, 1 / E, -nu / E, 0, 0, 0],
      ![-nu / E, -nu / E, 1 / E, 0, 0, 0],
      ![0, 0, 0, 1 / (4 * mu), 0, 0],
      ![0, 0, 0, 0, 1 / (4 * mu), 0],
      ![0, 0, 0, 0, 0, 1 / (4 * mu)]]

/-- Exact Voigt stiffness–compliance inversion for isotropic elasticity:
$\overset{=}{\mathbf{S}}_{\mathrm{iso}} \, {}^\dagger\overset{=}{\mathbf{C}}_{\mathrm{iso}}^\dagger
= I_6$ whenever $\mu > 0$ and $3\lambda + 2\mu > 0$ (which entail $\lambda + \mu > 0$ and
$E > 0$). -/
theorem isoComplianceVoigt_mul_voigtDoubleDagger {lam mu : ℝ} (hmu : 0 < mu)
    (hbulk : 0 < 3 * lam + 2 * mu) :
    isoComplianceVoigt (youngModulus lam mu) (poissonRatio lam mu) mu *
      voigtDoubleDagger (isoStiffnessTensor lam mu) = 1 := by
  have hlm : lam + mu ≠ 0 := by linarith
  have hmu' : mu ≠ 0 := hmu.ne'
  have hbulk' : 3 * lam + 2 * mu ≠ 0 := hbulk.ne'
  set E := youngModulus lam mu
  set nu := poissonRatio lam mu
  have hdiag : 1 / E * (lam + 2 * mu) + (-nu / E) * lam + (-nu / E) * lam = 1 := by
    dsimp [E, nu, youngModulus, poissonRatio]
    field_simp [hlm, hmu', hbulk']
    ring
  have hoff : 1 / E * lam + (-nu / E) * (lam + 2 * mu) + (-nu / E) * lam = 0 := by
    dsimp [E, nu, youngModulus, poissonRatio]
    field_simp [hlm, hmu', hbulk']
    ring
  have hshear : 1 / (4 * mu) * (2 * (mu * 2)) = 1 := by
    field_simp [hmu']
    ring
  have hvdd : voigtDoubleDagger (isoStiffnessTensor lam mu) =
      Matrix.of
        ![![lam + 2 * mu, lam, lam, 0, 0, 0],
          ![lam, lam + 2 * mu, lam, 0, 0, 0],
          ![lam, lam, lam + 2 * mu, 0, 0, 0],
          ![0, 0, 0, 2 * (mu * 2), 0, 0],
          ![0, 0, 0, 0, 2 * (mu * 2), 0],
          ![0, 0, 0, 0, 0, 2 * (mu * 2)]] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, voigtDoubleDagger_def,
        Matrix.mul_diagonal, Matrix.diagonal_mul, isoStiffnessTensor_def,
        voigtTensorMat_voigtToTensorGen, isoStiffnessVoigt_def, voigtDaggerDiag_def, of_apply,
        cons_val_zero, cons_val_one, cons_val_two, cons_val_three, cons_val_four, cons_val_five,
        head_cons, tail_cons] <;>
      ring
  rw [hvdd]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.mul_apply,
      Fin.sum_univ_six, isoComplianceVoigt, of_apply, cons_val_zero, cons_val_one, cons_val_two,
      cons_val_three, cons_val_four, cons_val_five, head_cons, tail_cons, Matrix.one_apply,
      Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add] <;>
    first
    | exact hdiag
    | exact hoff
    | exact hshear
    | linarith

/-- Positive definiteness of $\mathbf{C}_{\mathrm{iso}}(\lambda, \mu)$ under $\mu > 0$ and
$3\lambda + 2\mu > 0$. -/
theorem isHookePosDef_isoStiffnessTensor {lam mu : ℝ} (hmu : 0 < mu)
    (hbulk : 0 < 3 * lam + 2 * mu) :
    IsHookePosDef (isoStiffnessTensor lam mu) := by
  refine ⟨isHookeTensor_isoStiffnessTensor lam mu, fun E hEsym hEne ↦ ?_⟩
  rw [isoStiffnessTensor_eq_isotropicElasticity]
  have hdecomp := Elasticity.frobenius_norm_sq_eq_trace_add_deviatoric E
  have hact := Elasticity.applyMatrix_isotropicTensor_of_isSymm
    ((Fintype.card (Fin 3) : ℝ) * (lam + (2 / 3 : ℝ) * mu)) (2 * mu) hEsym
  rw [Elasticity.isotropicElasticity_def, hact, inner_add_left, frobenius_inner_smul_left,
    frobenius_inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
    Elasticity.frobenius_inner_deviatoric_left, real_inner_self_eq_norm_sq]
  have hone : ⟪(1 : Matrix (Fin 3) (Fin 3) ℝ), E⟫_ℝ = E.trace := by
    rw [frobenius_real_inner_eq_sum_mul, Matrix.trace]
    simp [Fin.sum_univ_three]
  rw [hone]
  have hcard : (Fintype.card (Fin 3) : ℝ) = 3 := by norm_num
  rw [hcard] at hdecomp ⊢
  have hnorm_pos : 0 < ‖E‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hEne)
  have hdev_nonneg : 0 ≤ ‖Elasticity.deviatoric E‖ ^ 2 := sq_nonneg _
  by_cases htr : E.trace = 0
  · rw [htr] at hdecomp ⊢
    have hdev_pos : 0 < ‖Elasticity.deviatoric E‖ ^ 2 := by linarith
    nlinarith
  · have htr_pos : 0 < E.trace ^ 2 := sq_pos_of_ne_zero htr
    nlinarith

/-- Isotropic Kelvin–Christoffel matrix:
$\boldsymbol{\Gamma}_{\mathrm{iso}}(\boldsymbol{\nu}) =
\mu (\boldsymbol{\nu} \cdot \boldsymbol{\nu}) \mathbb{Id} + (\lambda + \mu) \boldsymbol{\nu}
\otimes \boldsymbol{\nu}$. -/
theorem kelvinChristoffel_iso (lam mu : ℝ) (ν : Fin 3 → ℝ) :
    kelvinChristoffel (isoStiffnessTensor lam mu) ν =
      (mu * (ν ⬝ᵥ ν)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (lam + mu) • vecMulVec ν ν := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, kelvinChristoffel_apply,
      isoStiffnessTensor_def, voigtToTensorGen_apply, ismMap_zero_zero, ismMap_one_one,
      ismMap_two_two, ismMap_one_two, ismMap_two_one, ismMap_zero_two, ismMap_two_zero,
      ismMap_zero_one, ismMap_one_zero, isoStiffnessVoigt_def, of_apply, cons_val_zero,
      cons_val_one, cons_val_two, cons_val_three, cons_val_four, cons_val_five, head_cons,
      tail_cons, Fin.sum_univ_three, dotProduct, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, vecMulVec_apply, Fin.reduceEq, ↓reduceIte] <;>
    ring

/-- Wave-speed form of $\boldsymbol{\Gamma}_{\mathrm{iso}}(\boldsymbol{\nu})$ on unit normals
when $\mu = \rho c_{\mathrm{S}}^2$ and $\lambda + 2\mu = \rho c_{\mathrm{P}}^2$. -/
theorem kelvinChristoffel_iso_wavespeed {lam mu rho cp cs : ℝ} {ν : Fin 3 → ℝ}
    (hν : ν ⬝ᵥ ν = 1) (hcs : mu = rho * cs ^ 2) (hcp : lam + 2 * mu = rho * cp ^ 2) :
    kelvinChristoffel (isoStiffnessTensor lam mu) ν =
      rho • (cs ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (cp ^ 2 - cs ^ 2) • vecMulVec ν ν) := by
  rw [kelvinChristoffel_iso, hν, mul_one]
  ext j k
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (1 : Matrix (Fin 3) (Fin 3) ℝ) j k * hcs +
    vecMulVec ν ν j k * (hcp - hcs)

/-- Sharp longitudinal eigenpair of $\boldsymbol{\Gamma}_{\mathrm{iso}}(\boldsymbol{\nu})$ for a
unit normal $\boldsymbol{\nu} \cdot \boldsymbol{\nu} = 1$: the eigenvalue along $\boldsymbol{\nu}$
is $\lambda + 2\mu$. -/
theorem kelvinChristoffel_iso_mulVec_parallel (lam mu : ℝ) {ν : Fin 3 → ℝ} (hν : ν ⬝ᵥ ν = 1) :
    kelvinChristoffel (isoStiffnessTensor lam mu) ν *ᵥ ν = (lam + 2 * mu) • ν := by
  have hv : vecMulVec ν ν *ᵥ ν = (ν ⬝ᵥ ν) • ν := by
    ext i
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    ring
  rw [kelvinChristoffel_iso, hν, mul_one, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec,
    hv, hν, one_smul]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Transverse shear eigenpairs of $\boldsymbol{\Gamma}_{\mathrm{iso}}(\boldsymbol{\nu})$ for a
unit normal $\boldsymbol{\nu} \cdot \boldsymbol{\nu} = 1$: any vector $\mathbf{w}$ orthogonal to
$\boldsymbol{\nu}$ has eigenvalue $\mu$. -/
theorem kelvinChristoffel_iso_mulVec_perp (lam mu : ℝ) {ν w : Fin 3 → ℝ} (hν : ν ⬝ᵥ ν = 1)
    (hw : ν ⬝ᵥ w = 0) :
    kelvinChristoffel (isoStiffnessTensor lam mu) ν *ᵥ w = mu • w := by
  have hv : vecMulVec ν ν *ᵥ w = (ν ⬝ᵥ w) • ν := by
    ext i
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    ring
  rw [kelvinChristoffel_iso, hν, mul_one, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec,
    hv, hw, zero_smul, smul_zero, add_zero]

/-- Voigt $6 \times 6$ stiffness matrix $\overline{\overline{\mathbf{C}}}_{\mathrm{VTI}}$ of a
vertical transverse isotropic (VTI) elastic medium. -/
def vtiStiffnessVoigt (c11 c13 c33 c44 c66 : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of
    ![![c11, c11 - 2 * c66, c13, 0, 0, 0],
      ![c11 - 2 * c66, c11, c13, 0, 0, 0],
      ![c13, c13, c33, 0, 0, 0],
      ![0, 0, 0, c44, 0, 0],
      ![0, 0, 0, 0, c44, 0],
      ![0, 0, 0, 0, 0, c66]]

theorem vtiStiffnessVoigt_def (c11 c13 c33 c44 c66 : ℝ) :
    vtiStiffnessVoigt c11 c13 c33 c44 c66 = Matrix.of
      ![![c11, c11 - 2 * c66, c13, 0, 0, 0],
        ![c11 - 2 * c66, c11, c13, 0, 0, 0],
        ![c13, c13, c33, 0, 0, 0],
        ![0, 0, 0, c44, 0, 0],
        ![0, 0, 0, 0, c44, 0],
        ![0, 0, 0, 0, 0, c66]] := by rfl

/-- Symmetry of $\overline{\overline{\mathbf{C}}}_{\mathrm{VTI}}$. -/
theorem isSymm_vtiStiffnessVoigt (c11 c13 c33 c44 c66 : ℝ) :
    (vtiStiffnessVoigt c11 c13 c33 c44 c66).IsSymm := by
  ext a b; fin_cases a <;> fin_cases b <;> rfl

/-- Fourth-order VTI stiffness tensor $\mathbf{C}_{\mathrm{VTI}} \in \mathcal{S}_4(\mathbb{R})$. -/
def vtiStiffnessTensor (c11 c13 c33 c44 c66 : ℝ) : Elasticity.FourthOrderTensor (Fin 3) :=
  voigtToTensorGen (vtiStiffnessVoigt c11 c13 c33 c44 c66)

theorem vtiStiffnessTensor_def (c11 c13 c33 c44 c66 : ℝ) :
    vtiStiffnessTensor c11 c13 c33 c44 c66 =
      voigtToTensorGen (vtiStiffnessVoigt c11 c13 c33 c44 c66) := by rfl

/-- Hooke symmetry of $\mathbf{C}_{\mathrm{VTI}}$. -/
theorem isHookeTensor_vtiStiffnessTensor (c11 c13 c33 c44 c66 : ℝ) :
    Elasticity.IsHookeTensor (vtiStiffnessTensor c11 c13 c33 c44 c66) :=
  isElasticSymm_real_iff.mp
    (isElasticSymm_voigtToTensorGen (isSymm_vtiStiffnessVoigt c11 c13 c33 c44 c66))

/-- Positive definiteness of $\mathbf{C}_{\mathrm{VTI}}$ under $C_{44} > 0$, $C_{66} > 0$,
$C_{11} > C_{66}$, and $(C_{11} - C_{66}) C_{33} > C_{13}^2$. -/
theorem isHookePosDef_vtiStiffnessTensor {c11 c13 c33 c44 c66 : ℝ}
    (hc44 : 0 < c44) (hc66 : 0 < c66) (hc11 : c66 < c11)
    (hdet : c13 ^ 2 < (c11 - c66) * c33) :
    IsHookePosDef (vtiStiffnessTensor c11 c13 c33 c44 c66) := by
  rw [isHookePosDef_iff_posDef_voigtMatrix
    (isHookeTensor_vtiStiffnessTensor c11 c13 c33 c44 c66)]
  have hmat : Elasticity.voigtMatrixOfTensor (vtiStiffnessTensor c11 c13 c33 c44 c66) =
      vtiStiffnessVoigt c11 c13 c33 c44 c66 := by
    rw [← voigtTensorMat_real_eq, vtiStiffnessTensor_def, voigtTensorMat_voigtToTensorGen]
  rw [hmat, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isSymm_vtiStiffnessVoigt c11 c13 c33 c44 c66, fun x hx ↦ ?_⟩
  have hq : star x ⬝ᵥ (vtiStiffnessVoigt c11 c13 c33 c44 c66 *ᵥ x) =
      c66 * (x 0 - x 1) ^ 2 +
        (c11 - c66) * (x 0 + x 1 + c13 / (c11 - c66) * x 2) ^ 2 +
        (c33 - c13 ^ 2 / (c11 - c66)) * x 2 ^ 2 +
        c44 * x 3 ^ 2 + c44 * x 4 ^ 2 + c66 * x 5 ^ 2 := by
    have hd : c11 - c66 ≠ 0 := sub_ne_zero.mpr hc11.ne'
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_six, vtiStiffnessVoigt_def,
      of_apply, cons_val_zero, cons_val_one, cons_val_two, cons_val_three, cons_val_four,
      cons_val_five, head_cons, tail_cons, Fin.isValue]
    field_simp [hd]
    ring
  rw [hq]
  have hd_pos : 0 < c11 - c66 := sub_pos.mpr hc11
  have hc33_pos : 0 < c33 - c13 ^ 2 / (c11 - c66) := by
    rw [sub_pos, div_lt_iff₀ hd_pos]
    linarith
  by_contra hle
  push Not at hle
  have hsq0 : 0 ≤ c66 * (x 0 - x 1) ^ 2 := mul_nonneg hc66.le (sq_nonneg _)
  have hsq1 : 0 ≤ (c11 - c66) * (x 0 + x 1 + c13 / (c11 - c66) * x 2) ^ 2 :=
    mul_nonneg hd_pos.le (sq_nonneg _)
  have hsq2 : 0 ≤ (c33 - c13 ^ 2 / (c11 - c66)) * x 2 ^ 2 := mul_nonneg hc33_pos.le (sq_nonneg _)
  have hsq3 : 0 ≤ c44 * x 3 ^ 2 := mul_nonneg hc44.le (sq_nonneg _)
  have hsq4 : 0 ≤ c44 * x 4 ^ 2 := mul_nonneg hc44.le (sq_nonneg _)
  have hsq5 : 0 ≤ c66 * x 5 ^ 2 := mul_nonneg hc66.le (sq_nonneg _)
  have hx5 : x 5 = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith : c66 * x 5 ^ 2 = 0)).resolve_left hc66.ne')
  have hx4 : x 4 = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith : c44 * x 4 ^ 2 = 0)).resolve_left hc44.ne')
  have hx3 : x 3 = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith : c44 * x 3 ^ 2 = 0)).resolve_left hc44.ne')
  have hx2 : x 2 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp
    (by linarith : (c33 - c13 ^ 2 / (c11 - c66)) * x 2 ^ 2 = 0)).resolve_left hc33_pos.ne')
  have hdiff : x 0 - x 1 = 0 := sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (by linarith : c66 * (x 0 - x 1) ^ 2 = 0)).resolve_left hc66.ne')
  have hsum : x 0 + x 1 + c13 / (c11 - c66) * x 2 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp
    (by linarith : (c11 - c66) * (x 0 + x 1 + c13 / (c11 - c66) * x 2) ^ 2 = 0)).resolve_left
    hd_pos.ne')
  rw [hx2, mul_zero, add_zero] at hsum
  have hx0 : x 0 = 0 := by linarith
  have hx1 : x 1 = 0 := by linarith
  apply hx
  ext k; fin_cases k <;> assumption

/-- Exact $3 \times 3$ Kelvin–Christoffel matrix
$\boldsymbol{\Gamma}_{\mathrm{VTI}}(\boldsymbol{\nu})$ of a VTI elastic medium. -/
def vtiKelvinChristoffel (c11 c13 c33 c44 c66 : ℝ) (ν : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![c11 * ν 0 ^ 2 + c66 * ν 1 ^ 2 + c44 * ν 2 ^ 2,
        (c11 - c66) * ν 0 * ν 1,
        (c13 + c44) * ν 0 * ν 2],
      ![(c11 - c66) * ν 0 * ν 1,
        c66 * ν 0 ^ 2 + c11 * ν 1 ^ 2 + c44 * ν 2 ^ 2,
        (c13 + c44) * ν 1 * ν 2],
      ![(c13 + c44) * ν 0 * ν 2,
        (c13 + c44) * ν 1 * ν 2,
        c44 * (ν 0 ^ 2 + ν 1 ^ 2) + c33 * ν 2 ^ 2]]

/-- Direct evaluation of $\boldsymbol{\Gamma}(\boldsymbol{\nu})$ on $\mathbf{C}_{\mathrm{VTI}}$
equals `vtiKelvinChristoffel`. -/
theorem kelvinChristoffel_vti (c11 c13 c33 c44 c66 : ℝ) (ν : Fin 3 → ℝ) :
    kelvinChristoffel (vtiStiffnessTensor c11 c13 c33 c44 c66) ν =
      vtiKelvinChristoffel c11 c13 c33 c44 c66 ν := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, kelvinChristoffel_apply,
      vtiStiffnessTensor_def, voigtToTensorGen_apply, ismMap_zero_zero, ismMap_one_one,
      ismMap_two_two, ismMap_one_two, ismMap_two_one, ismMap_zero_two, ismMap_two_zero,
      ismMap_zero_one, ismMap_one_zero, vtiStiffnessVoigt_def, vtiKelvinChristoffel, of_apply,
      cons_val_zero, cons_val_one, cons_val_two, cons_val_three, cons_val_four, cons_val_five,
      head_cons, tail_cons, Fin.sum_univ_three] <;>
    ring

end Papers.arxiv_2403_02862
