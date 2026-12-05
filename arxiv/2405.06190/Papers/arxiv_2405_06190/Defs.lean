module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Needham, Clayton Shonkwiler, "Geometric
   approaches to matrix normalization and graph balancing", arXiv:2405.06190,
   https://arxiv.org/abs/2405.06190, DOI: https://doi.org/10.1017/fms.2025.10105. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_06190/README.md.
-/

public import PaperLib.Analysis.Matrix.SchurTriangular
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Core Definitions for Matrix Normalization and Graph Balancing

This module collects the canonical matrix spaces, energy functionals, gradient vector fields, and
topological/optimization predicates used across the formalization of Needham and Shonkwiler,
*Geometric Approaches to Matrix Normalization and Graph Balancing* (`arXiv:2405.06190`).

## Main declarations

* Frobenius inner product bridge: `frobInner_eq_re_trace_conjTranspose_mul`,
  `frobInner_eq_re_trace_mul_conjTranspose`.
* Sets of matrices: `normalMatrices`, `unitSphereMatrices`, `unitNormalMatrices`,
  `realUnitSphereMatrices`, `realNormalMatrices`, `realUnitNormalMatrices`, `balancedMatrices`,
  `unitBalancedMatrices`, `realBalancedMatrices`, `realUnitBalancedMatrices`, `nilpotentMatrices`,
  `nonNilpotentMatrices`, `realNilpotentMatrices`, `realNonNilpotentMatrices`.
* Entrywise predicates and embedding: `IsRealMatrix`, `IsNonnegMatrix`, `realToComplexMatrix`.
* Energy functionals and eigenvalue-norm-square sum: `nonNormalEnergy`,
  `restrictedNonNormalEnergy`, `unbalancedEnergy`, `restrictedUnbalancedEnergy`, `eigNormSqSum`.
* Euclidean and Riemannian gradients: `gradEnergy`, `riemGradEnergy`, `gradBenergy`,
  `riemGradBenergy`.
* Optimization and homotopy predicates: `IsInvex`, `IsHomotopyKConnected` (quasiconvexity uses
  Mathlib's `QuasiconvexOn`).

## Source correspondence

* Introduction and §2–4 (`main.tex`): $\mathcal{N}_d$, $\mathcal{U}_d$,
  $\mathcal{U}\mathcal{N}_d$, $\mathcal{U}\mathcal{N}_d^\mathbb{R}$, $\mathcal{P}_d$,
  $\mathcal{M}_d$, $\mathcal{P}_d^\mathbb{R}$, $\mathcal{M}_d^\mathbb{R}$, $\mathcal{B}_d$,
  $\mathcal{U}\mathcal{B}_d$, $\mathcal{U}\mathcal{B}_d^\mathbb{R}$, $E$, $\overline{E}$, $B$,
  $\overline{B}$, $s$, $\nabla E$, $\mathrm{grad}\,\overline{E}$, $\nabla B$,
  $\mathrm{grad}\,\overline{B}$, quasiconvexity, invexity, and $k$-connectedness.

## Formalization Notes

None in this definitions module.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_06190

open Matrix
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Frobenius
open scoped RealInnerProductSpace Topology

/-! ### Frobenius Inner Product and Real Matrix Embedding -/

section FrobeniusBridge

/-- Real Frobenius inner product expressed as the real part of $\mathrm{tr}(B^{\mathrm{H}} A)$. -/
theorem frobInner_eq_re_trace_conjTranspose_mul {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℂ) :
    ⟪A, B⟫_ℝ = (Bᴴ * A).trace.re := by
  rw [Matrix.frobenius_inner_def, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.inner]
  simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Real Frobenius inner product expressed as $\mathrm{Re}\,\mathrm{tr}(A B^{\mathrm{H}})$. -/
theorem frobInner_eq_re_trace_mul_conjTranspose {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℂ) :
    ⟪A, B⟫_ℝ = (A * Bᴴ).trace.re := by
  rw [frobInner_eq_re_trace_conjTranspose_mul, Matrix.trace_mul_comm]

/-- Canonical linear isometric embedding of real matrices into complex matrices under the Frobenius
norm. -/
def realToComplexMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℝ →ₗᵢ[ℝ] Matrix (Fin d) (Fin d) ℂ where
  toFun A := A.map Complex.ofReal
  map_add' A B := by ext i j; simp
  map_smul' c A := by ext i j; simp
  norm_map' A := by
    have hlhs : ‖A.map Complex.ofReal‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, A i j ^ 2 := by
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Complex.normSq_ofReal, sq]
    have hrhs : ‖A‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, A i j ^ 2 := by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
      simp [Real.norm_eq_abs, sq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hlhs.trans hrhs.symm)

/-- Unfolded formula for `realToComplexMatrix`. -/
theorem realToComplexMatrix_def (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) :
    realToComplexMatrix d A = A.map Complex.ofReal := rfl

/-- Entry evaluation of `realToComplexMatrix`. -/
@[simp]
theorem realToComplexMatrix_apply (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    realToComplexMatrix d A i j = (A i j : ℂ) := rfl

/-- `realToComplexMatrix` commutes with matrix multiplication. -/
@[simp]
theorem realToComplexMatrix_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    realToComplexMatrix d (A * B) = realToComplexMatrix d A * realToComplexMatrix d B := by
  ext i j
  simp [Matrix.mul_apply]

/-- `realToComplexMatrix` maps transpose to conjugate transpose. -/
@[simp]
theorem realToComplexMatrix_conjTranspose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    (realToComplexMatrix d A)ᴴ = realToComplexMatrix d Aᵀ := by
  ext i j
  simp

/-- `realToComplexMatrix` preserves the identity matrix. -/
@[simp]
theorem realToComplexMatrix_one (d : ℕ) :
    realToComplexMatrix d 1 = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- `realToComplexMatrix` preserves matrix powers. -/
@[simp]
theorem realToComplexMatrix_pow {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    realToComplexMatrix d (A ^ k) = (realToComplexMatrix d A) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, realToComplexMatrix_mul, ih]

/-- Predicate that a complex matrix has purely real entries. -/
def IsRealMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ i j, (A i j).im = 0

/-- Definitional expansion of `IsRealMatrix`. -/
theorem isRealMatrix_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    IsRealMatrix A ↔ ∀ i j, (A i j).im = 0 := Iff.rfl

/-- Characterization of `IsRealMatrix` as the image of `realToComplexMatrix`. -/
theorem isRealMatrix_iff_exists {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    IsRealMatrix A ↔ ∃ R : Matrix (Fin d) (Fin d) ℝ, realToComplexMatrix d R = A := by
  constructor
  · intro h
    refine ⟨A.map Complex.re, ?_⟩
    ext i j
    apply Complex.ext
    · simp
    · simpa using (h i j).symm
  · rintro ⟨R, rfl⟩ i j
    simp

/-- Every `realToComplexMatrix R` satisfies `IsRealMatrix`. -/
@[simp]
theorem isRealMatrix_realToComplexMatrix {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) :
    IsRealMatrix (realToComplexMatrix d R) := fun i j ↦ by simp

/-- Predicate that a complex matrix has real, nonnegative entries. -/
def IsNonnegMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ i j, (A i j).im = 0 ∧ 0 ≤ (A i j).re

/-- Definitional expansion of `IsNonnegMatrix`. -/
theorem isNonnegMatrix_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    IsNonnegMatrix A ↔ ∀ i j, (A i j).im = 0 ∧ 0 ≤ (A i j).re := Iff.rfl

/-- Every nonnegative complex matrix is real. -/
theorem IsNonnegMatrix.isRealMatrix {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (h : IsNonnegMatrix A) : IsRealMatrix A :=
  fun i j ↦ (h i j).1

end FrobeniusBridge

/-! ### Subsets of Matrices: Normal, Unit-Norm, Balanced, and Nilpotent -/

section MatrixSets

/-- The set $\mathcal{N}_d$ of $d \times d$ complex normal matrices. -/
def normalMatrices (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  {A | IsStarNormal A}

/-- Definitional characterization of `normalMatrices`. -/
@[simp]
theorem mem_normalMatrices_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} :
    A ∈ normalMatrices d ↔ IsStarNormal A := Iff.rfl

/-- The unit Frobenius sphere $\mathcal{U}_d \subset \mathbb{C}^{d \times d}$. -/
def unitSphereMatrices (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  {A | ‖A‖ = 1}

/-- Membership characterization for `unitSphereMatrices`. -/
@[simp]
theorem mem_unitSphereMatrices_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} :
    A ∈ unitSphereMatrices d ↔ ‖A‖ = 1 := Iff.rfl

/-- `unitSphereMatrices d` coincides with the metric unit sphere around `0`. -/
theorem unitSphereMatrices_eq_sphere (d : ℕ) :
    unitSphereMatrices d = Metric.sphere (0 : Matrix (Fin d) (Fin d) ℂ) 1 := by
  ext A
  simp

/-- `unitSphereMatrices d` is closed in `Matrix (Fin d) (Fin d) ℂ`. -/
theorem isClosed_unitSphereMatrices (d : ℕ) : IsClosed (unitSphereMatrices d) := by
  rw [unitSphereMatrices_eq_sphere]
  exact Metric.isClosed_sphere

/-- `unitSphereMatrices d` is compact in `Matrix (Fin d) (Fin d) ℂ`. -/
theorem isCompact_unitSphereMatrices (d : ℕ) : IsCompact (unitSphereMatrices d) := by
  rw [unitSphereMatrices_eq_sphere]
  exact isCompact_sphere 0 1

/-- The space $\mathcal{U}\mathcal{N}_d = \mathcal{U}_d \cap \mathcal{N}_d$ of unit-norm complex
normal matrices. -/
def unitNormalMatrices (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  unitSphereMatrices d ∩ normalMatrices d

/-- Membership characterization for `unitNormalMatrices`. -/
@[simp]
theorem mem_unitNormalMatrices_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} :
    A ∈ unitNormalMatrices d ↔ ‖A‖ = 1 ∧ IsStarNormal A := Iff.rfl

/-- The unit Frobenius sphere $\mathcal{U}_d^\mathbb{R} \subset \mathbb{R}^{d \times d}$. -/
def realUnitSphereMatrices (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {A | ‖A‖ = 1}

/-- Membership characterization for `realUnitSphereMatrices`. -/
@[simp]
theorem mem_realUnitSphereMatrices_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} :
    A ∈ realUnitSphereMatrices d ↔ ‖A‖ = 1 := Iff.rfl

/-- `realUnitSphereMatrices d` is compact in `Matrix (Fin d) (Fin d) ℝ`. -/
theorem isCompact_realUnitSphereMatrices (d : ℕ) : IsCompact (realUnitSphereMatrices d) := by
  rw [show realUnitSphereMatrices d = Metric.sphere (0 : Matrix (Fin d) (Fin d) ℝ) 1 by
    ext A; simp]
  exact isCompact_sphere 0 1

/-- The set $\mathcal{N}_d^\mathbb{R}$ of real $d \times d$ normal matrices. -/
def realNormalMatrices (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {A | IsStarNormal A}

/-- Membership characterization for `realNormalMatrices`. -/
@[simp]
theorem mem_realNormalMatrices_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} :
    A ∈ realNormalMatrices d ↔ IsStarNormal A := Iff.rfl

/-- The space $\mathcal{U}\mathcal{N}_d^\mathbb{R}$ of real unit-norm normal matrices. -/
def realUnitNormalMatrices (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  realUnitSphereMatrices d ∩ realNormalMatrices d

/-- Membership characterization for `realUnitNormalMatrices`. -/
@[simp]
theorem mem_realUnitNormalMatrices_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} :
    A ∈ realUnitNormalMatrices d ↔ ‖A‖ = 1 ∧ IsStarNormal A := Iff.rfl

/-- A real matrix is normal iff its complexification is normal. -/
@[simp]
theorem isStarNormal_realToComplexMatrix_iff {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) :
    IsStarNormal (realToComplexMatrix d R) ↔ IsStarNormal R := by
  rw [isStarNormal_iff, commute_iff_eq, isStarNormal_iff, commute_iff_eq,
    star_eq_conjTranspose, star_eq_conjTranspose, realToComplexMatrix_conjTranspose,
    conjTranspose_eq_transpose_of_trivial (A := R), ← realToComplexMatrix_mul,
    ← realToComplexMatrix_mul]
  exact (realToComplexMatrix d).injective.eq_iff

/-- The set $\mathcal{P}_d$ of $d \times d$ complex nilpotent matrices. -/
def nilpotentMatrices (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  {A | IsNilpotent A}

/-- Membership characterization for `nilpotentMatrices`. -/
@[simp]
theorem mem_nilpotentMatrices_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} :
    A ∈ nilpotentMatrices d ↔ IsNilpotent A := Iff.rfl

/-- The set $\mathcal{M}_d = \mathbb{C}^{d \times d} \setminus \mathcal{P}_d$ of non-nilpotent
complex matrices. -/
def nonNilpotentMatrices (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  (nilpotentMatrices d)ᶜ

/-- Membership characterization for `nonNilpotentMatrices`. -/
@[simp]
theorem mem_nonNilpotentMatrices_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} :
    A ∈ nonNilpotentMatrices d ↔ ¬IsNilpotent A := Iff.rfl

/-- The set $\mathcal{P}_d^\mathbb{R}$ of $d \times d$ real nilpotent matrices. -/
def realNilpotentMatrices (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {A | IsNilpotent A}

/-- Membership characterization for `realNilpotentMatrices`. -/
@[simp]
theorem mem_realNilpotentMatrices_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} :
    A ∈ realNilpotentMatrices d ↔ IsNilpotent A := Iff.rfl

/-- The set $\mathcal{M}_d^\mathbb{R} = \mathbb{R}^{d \times d} \setminus \mathcal{P}_d^\mathbb{R}$
of non-nilpotent real matrices. -/
def realNonNilpotentMatrices (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  (realNilpotentMatrices d)ᶜ

/-- Membership characterization for `realNonNilpotentMatrices`. -/
@[simp]
theorem mem_realNonNilpotentMatrices_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} :
    A ∈ realNonNilpotentMatrices d ↔ ¬IsNilpotent A := Iff.rfl

/-- A real matrix is nilpotent iff its complexification is nilpotent. -/
@[simp]
theorem isNilpotent_realToComplexMatrix_iff {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) :
    IsNilpotent (realToComplexMatrix d R) ↔ IsNilpotent R := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, (realToComplexMatrix d).injective ?_⟩
    simpa [realToComplexMatrix_pow] using hk
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← realToComplexMatrix_pow, hk, map_zero]⟩

/-- A matrix over an arbitrary field `K` is nilpotent iff its `d`-th power vanishes. -/
theorem isNilpotent_iff_pow_eq_zero {K : Type*} [Field K] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) K) :
    IsNilpotent A ↔ A ^ d = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨d, h⟩⟩
  have hdvd : minpoly K A ∣ A.charpoly := Matrix.minpoly_dvd_charpoly A
  rcases h with ⟨m, hm⟩
  have hmin_dvd : minpoly K A ∣ Polynomial.X ^ m :=
    minpoly.dvd K A (by simpa using hm)
  obtain ⟨k, _, hmin_assoc⟩ := (dvd_prime_pow (Polynomial.prime_X (R := K)) m).1 hmin_dvd
  have hmin_eq : minpoly K A = Polynomial.X ^ k :=
    Polynomial.eq_of_monic_of_associated (minpoly.monic (Matrix.isIntegral A))
      (Polynomial.monic_X_pow k) hmin_assoc
  have hk_deg : k ≤ d := by
    have hdeg1 := Polynomial.natDegree_le_of_dvd hdvd (Matrix.charpoly_monic A).ne_zero
    rw [hmin_eq, Polynomial.natDegree_X_pow, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin] at hdeg1
    exact hdeg1
  have hAk : A ^ k = 0 := by
    have hae := minpoly.aeval K A
    rw [hmin_eq] at hae
    simpa using hae
  have hpow : A ^ d = A ^ (k + (d - k)) := by rw [Nat.add_sub_of_le hk_deg]
  rw [hpow, pow_add, hAk, zero_mul]

/-- A matrix over an arbitrary field `K` is nilpotent iff its characteristic polynomial equals
`X ^ d`. -/
theorem isNilpotent_iff_charpoly_eq_X_pow {K : Type*} [Field K] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) K) :
    IsNilpotent A ↔ A.charpoly = Polynomial.X ^ d := by
  constructor
  · intro h
    rw [isNilpotent_iff_pow_eq_zero] at h
    let E := AlgebraicClosure K
    let AE : Matrix (Fin d) (Fin d) E := A.map (algebraMap K E)
    have hAE_pow : AE ^ d = 0 := by
      rw [← Matrix.map_pow, h]
      ext i j
      simp
    have hcharE : AE.charpoly = Polynomial.X ^ d := by
      have hsplits : AE.charpoly.Splits := IsAlgClosed.splits AE.charpoly
      have hroots : ∀ z ∈ AE.charpoly.roots, z = 0 := fun z hz ↦ by
        have heval : AE.charpoly.eval z = 0 :=
          (Polynomial.mem_roots (Matrix.charpoly_monic AE).ne_zero).1 hz
        rw [Matrix.eval_charpoly] at heval
        have hneg : Matrix.scalar (Fin d) z - AE = -(AE - z • 1) := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [hneg, Matrix.det_neg, Fintype.card_fin, mul_eq_zero] at heval
        obtain ⟨v, hv_ne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
          (heval.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
        have hAv : AE *ᵥ v = z • v :=
          sub_eq_zero.mp (by simpa [sub_mulVec, smul_mulVec, one_mulVec] using hv)
        have hpow_v_gen : ∀ m : ℕ, (AE ^ m) *ᵥ v = z ^ m • v := by
          intro m
          induction m with
          | zero => simp
          | succ n ih =>
            rw [pow_succ, ← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_smul, ih, smul_smul,
              mul_comm, ← pow_succ]
        have hpow_v := hpow_v_gen d
        rw [hAE_pow, Matrix.zero_mulVec] at hpow_v
        by_contra hz0
        exact hv_ne (smul_eq_zero.mp hpow_v.symm |>.resolve_left (pow_ne_zero _ hz0))
      have hprod := hsplits.eq_prod_roots_of_monic (Matrix.charpoly_monic AE)
      rw [Multiset.eq_replicate_of_mem hroots, Multiset.map_replicate,
        Multiset.prod_replicate, ← Polynomial.Splits.natDegree_eq_card_roots hsplits,
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hprod
      · simpa using hprod
    have hmap : A.charpoly.map (algebraMap K E) = (Polynomial.X ^ d).map (algebraMap K E) := by
      rw [← Matrix.charpoly_map, hcharE, Polynomial.map_pow, Polynomial.map_X]
    exact Polynomial.map_injective (algebraMap K E) (FaithfulSMul.algebraMap_injective K E) hmap
  · intro h
    rw [isNilpotent_iff_pow_eq_zero]
    have hch := Matrix.aeval_self_charpoly A
    rw [h, map_pow, Polynomial.aeval_X] at hch
    exact hch

end MatrixSets

/-! ### Energies, Eigenvalue Norm-Square Sum, and Gradients -/

section Energies

/-- Non-normal energy $E(A) = \|A A^{\mathrm{H}} - A^{\mathrm{H}} A\|_{\mathrm{F}}^2$. -/
def nonNormalEnergy {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ‖A * Aᴴ - Aᴴ * A‖ ^ 2

/-- Definitional expansion of `nonNormalEnergy`. -/
theorem nonNormalEnergy_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    nonNormalEnergy A = ‖A * Aᴴ - Aᴴ * A‖ ^ 2 := rfl

/-- `nonNormalEnergy A` equals `‖A.selfCommutator‖ ^ 2`. -/
theorem nonNormalEnergy_eq_norm_sq_selfCommutator {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    nonNormalEnergy A = ‖A.selfCommutator‖ ^ 2 := by
  rw [nonNormalEnergy_def, Matrix.selfCommutator_def, ← norm_neg (A * Aᴴ - Aᴴ * A), neg_sub]

/-- `nonNormalEnergy` is everywhere nonnegative. -/
theorem nonNormalEnergy_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ nonNormalEnergy A :=
  sq_nonneg _

/-- `nonNormalEnergy A = 0` iff `A` is normal. -/
@[simp]
theorem nonNormalEnergy_eq_zero_iff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    nonNormalEnergy A = 0 ↔ IsStarNormal A := by
  rw [nonNormalEnergy_eq_norm_sq_selfCommutator, sq_eq_zero_iff, norm_eq_zero,
    Matrix.selfCommutator_eq_zero_iff_isStarNormal]

/-- `nonNormalEnergy` scales quartically under real scalar multiplication. -/
theorem nonNormalEnergy_smul_real {d : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    nonNormalEnergy (c • A) = c ^ 4 * nonNormalEnergy A := by
  rw [nonNormalEnergy_def, nonNormalEnergy_def]
  have hct : (c • A)ᴴ = c • Aᴴ := by
    ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul]
  have hcomm : (c • A) * (c • A)ᴴ - (c • A)ᴴ * (c • A) = (c ^ 2) • (A * Aᴴ - Aᴴ * A) := by
    rw [hct, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub,
      ← smul_sub, smul_smul]
    congr 1
    ring
  rw [hcomm, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- `nonNormalEnergy` is invariant under unitary conjugation. -/
theorem nonNormalEnergy_conj_unitary {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    nonNormalEnergy (star U * A * U) = nonNormalEnergy A := by
  rw [nonNormalEnergy_eq_norm_sq_selfCommutator, nonNormalEnergy_eq_norm_sq_selfCommutator,
    Matrix.selfCommutator_conj_unitary hU, star_eq_conjTranspose]
  exact Matrix.frobenius_norm_sq_conj_unitary U A.selfCommutator hU

/-- Restricted non-normal energy $\overline{E} : \mathcal{U}_d \to \mathbb{R}$. -/
def restrictedNonNormalEnergy {d : ℕ} (A : unitSphereMatrices d) : ℝ :=
  nonNormalEnergy A.1

/-- Definitional expansion of `restrictedNonNormalEnergy`. -/
@[simp]
theorem restrictedNonNormalEnergy_apply {d : ℕ} (A : unitSphereMatrices d) :
    restrictedNonNormalEnergy A = nonNormalEnergy A.1 := rfl

/-- Unbalanced energy
$B(A) = \|\mathrm{diag}(A A^{\mathrm{H}} - A^{\mathrm{H}} A)\|_{\mathrm{F}}^2$. -/
def unbalancedEnergy {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ‖Matrix.diagonal (A * Aᴴ - Aᴴ * A).diag‖ ^ 2

/-- Definitional expansion of `unbalancedEnergy`. -/
theorem unbalancedEnergy_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    unbalancedEnergy A = ‖Matrix.diagonal (A * Aᴴ - Aᴴ * A).diag‖ ^ 2 := rfl

/-- `unbalancedEnergy` is everywhere nonnegative. -/
theorem unbalancedEnergy_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ unbalancedEnergy A :=
  sq_nonneg _

/-- Entrywise row-norm minus column-norm formula for `unbalancedEnergy`. -/
theorem unbalancedEnergy_eq_sum {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    unbalancedEnergy A =
      ∑ i : Fin d, ((∑ j : Fin d, ‖A i j‖ ^ 2) - ∑ j : Fin d, ‖A j i‖ ^ 2) ^ 2 := by
  rw [unbalancedEnergy_def, Matrix.frobenius_norm_sq_eq_sum_normSq]
  have hdiag (i : Fin d) :
      ((A * Aᴴ - Aᴴ * A).diag i) =
        (((∑ j : Fin d, ‖A i j‖ ^ 2) - ∑ j : Fin d, ‖A j i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.diag_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    push_cast
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_conj']
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.conjTranspose_apply, RCLike.star_def, mul_comm, Complex.mul_conj']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq, hdiag, Complex.normSq_ofReal, sq]
  · intro j _ hij
    rw [Matrix.diagonal_apply_ne _ hij.symm, Complex.normSq_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- `unbalancedEnergy` scales quartically under real scalar multiplication. -/
theorem unbalancedEnergy_smul_real {d : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    unbalancedEnergy (c • A) = c ^ 4 * unbalancedEnergy A := by
  rw [unbalancedEnergy_eq_sum, unbalancedEnergy_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, ← Finset.mul_sum, ← mul_sub]
  ring

/-- Restricted unbalanced energy $\overline{B} : \mathcal{U}_d \to \mathbb{R}$. -/
def restrictedUnbalancedEnergy {d : ℕ} (A : unitSphereMatrices d) : ℝ :=
  unbalancedEnergy A.1

/-- Definitional expansion of `restrictedUnbalancedEnergy`. -/
@[simp]
theorem restrictedUnbalancedEnergy_apply {d : ℕ} (A : unitSphereMatrices d) :
    restrictedUnbalancedEnergy A = unbalancedEnergy A.1 := rfl

/-- The set $\mathcal{B}_d$ of $d \times d$ complex balanced matrices. -/
def balancedMatrices (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  {A | unbalancedEnergy A = 0}

/-- Membership characterization for `balancedMatrices`. -/
@[simp]
theorem mem_balancedMatrices_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} :
    A ∈ balancedMatrices d ↔ unbalancedEnergy A = 0 := Iff.rfl

/-- Row-sum / column-sum characterization of balanced matrices. -/
theorem mem_balancedMatrices_iff_forall {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} :
    A ∈ balancedMatrices d ↔
      ∀ i : Fin d, (∑ j : Fin d, ‖A i j‖ ^ 2) = ∑ j : Fin d, ‖A j i‖ ^ 2 := by
  rw [mem_balancedMatrices_iff, unbalancedEnergy_eq_sum,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp [sub_eq_zero]

/-- The space $\mathcal{U}\mathcal{B}_d$ of unit-norm complex balanced matrices. -/
def unitBalancedMatrices (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  unitSphereMatrices d ∩ balancedMatrices d

/-- Membership characterization for `unitBalancedMatrices`. -/
@[simp]
theorem mem_unitBalancedMatrices_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} :
    A ∈ unitBalancedMatrices d ↔ ‖A‖ = 1 ∧ unbalancedEnergy A = 0 := Iff.rfl

/-- The set $\mathcal{B}_d^\mathbb{R}$ of real $d \times d$ balanced matrices. -/
def realBalancedMatrices (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {A | unbalancedEnergy (realToComplexMatrix d A) = 0}

/-- Membership characterization for `realBalancedMatrices`. -/
@[simp]
theorem mem_realBalancedMatrices_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} :
    A ∈ realBalancedMatrices d ↔ unbalancedEnergy (realToComplexMatrix d A) = 0 := Iff.rfl

/-- The space $\mathcal{U}\mathcal{B}_d^\mathbb{R}$ of real unit-norm balanced matrices. -/
def realUnitBalancedMatrices (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  realUnitSphereMatrices d ∩ realBalancedMatrices d

/-- Membership characterization for `realUnitBalancedMatrices`. -/
@[simp]
theorem mem_realUnitBalancedMatrices_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} :
    A ∈ realUnitBalancedMatrices d ↔
      ‖A‖ = 1 ∧ unbalancedEnergy (realToComplexMatrix d A) = 0 := Iff.rfl

/-- The sum of squared moduli of eigenvalues $s(A) = \sum_{i=1}^d |\lambda_i|^2$. -/
def eigNormSqSum {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (A.charpoly.roots.map fun z : ℂ ↦ ‖z‖ ^ 2).sum

/-- Definitional expansion of `eigNormSqSum`. -/
theorem eigNormSqSum_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    eigNormSqSum A = (A.charpoly.roots.map fun z : ℂ ↦ ‖z‖ ^ 2).sum := rfl

/-- `eigNormSqSum A` equals `‖A‖ ^ 2 - A.normalityDepartureSq`. -/
theorem eigNormSqSum_eq_frobenius_norm_sq_sub_normalityDepartureSq {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) :
    eigNormSqSum A = ‖A‖ ^ 2 - A.normalityDepartureSq := by
  rw [eigNormSqSum_def, Matrix.normalityDepartureSq_eq_frobenius_norm_sq_sub]
  ring

/-- `eigNormSqSum` is everywhere nonnegative. -/
theorem eigNormSqSum_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ eigNormSqSum A :=
  Multiset.sum_nonneg fun r hr ↦ by
    obtain ⟨z, _, rfl⟩ := Multiset.mem_map.1 hr
    exact sq_nonneg _

/-- Schur's eigenvalue–Frobenius bound: `eigNormSqSum A ≤ ‖A‖ ^ 2`. -/
theorem eigNormSqSum_le_norm_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    eigNormSqSum A ≤ ‖A‖ ^ 2 :=
  Matrix.sum_norm_sq_roots_charpoly_le_frobenius_norm_sq A

/-- For a normal matrix, `eigNormSqSum A = ‖A‖ ^ 2`. -/
theorem eigNormSqSum_eq_norm_sq_of_isStarNormal {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsStarNormal A) :
    eigNormSqSum A = ‖A‖ ^ 2 := by
  rw [eigNormSqSum_eq_frobenius_norm_sq_sub_normalityDepartureSq,
    (Matrix.normalityDepartureSq_eq_zero_iff_isStarNormal A).mpr hA, sub_zero]

/-- `eigNormSqSum A` is invariant under similarity. -/
theorem eigNormSqSum_conj_isUnit {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ}
    (hP : IsUnit P) (A : Matrix (Fin d) (Fin d) ℂ) :
    eigNormSqSum (P * A * P⁻¹) = eigNormSqSum A := by
  rw [eigNormSqSum_def, eigNormSqSum_def]
  have hchar : (P * A * P⁻¹).charpoly = A.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP), Matrix.one_mul]
  rw [hchar]

/-- `eigNormSqSum` scales quadratically under complex scalar multiplication. -/
theorem eigNormSqSum_smul {d : ℕ} (c : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    eigNormSqSum (c • A) = ‖c‖ ^ 2 * eigNormSqSum A := by
  by_cases hc : c = 0
  · subst hc
    rw [zero_smul, norm_zero, zero_pow two_ne_zero, zero_mul, eigNormSqSum_def,
      Matrix.charpoly_zero, Polynomial.roots_X_pow]
    simp [Multiset.map_nsmul, Multiset.sum_nsmul]
  · obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular A
    let T := star U * A * U
    have hTU : star U * A * U = T := rfl
    have hT' : T.IsUpperTriangular := hT
    have hcT : (star U * (c • A) * U).IsUpperTriangular := by
      have heq : star U * (c • A) * U = c • T := by
        rw [Matrix.mul_smul, Matrix.smul_mul, hTU]
      rw [heq]
      exact fun i j hji ↦ by simp [hT' hji]
    rw [eigNormSqSum_def, eigNormSqSum_def,
      Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT',
      Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hcT]
    simp only [Multiset.map_map, Function.comp_def, ← Finset.sum_eq_multiset_sum]
    change ∑ i : Fin d, ‖(star U * (c • A) * U) i i‖ ^ 2 =
      ‖c‖ ^ 2 * ∑ i : Fin d, ‖(star U * A * U) i i‖ ^ 2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_pow]

private lemma multiset_eq_zero_of_sum_eq_zero {m : Multiset ℝ} (hm : ∀ x ∈ m, 0 ≤ x)
    (hsum : m.sum = 0) : ∀ x ∈ m, x = 0 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.sum_cons, Multiset.mem_cons] at hsum hm ⊢
    have ha : 0 ≤ a := hm a (Or.inl rfl)
    have hs : 0 ≤ s.sum := Multiset.sum_nonneg fun x hx ↦ hm x (Or.inr hx)
    have ha0 : a = 0 := by linarith
    have hs0 : s.sum = 0 := by linarith
    rintro x (rfl | hx)
    · exact ha0
    · exact ih (fun y hy ↦ hm y (Or.inr hy)) hs0 x hx

/-- `eigNormSqSum A = 0` iff `A` is nilpotent. -/
@[simp]
theorem eigNormSqSum_eq_zero_iff_isNilpotent {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    eigNormSqSum A = 0 ↔ IsNilpotent A := by
  rw [eigNormSqSum_def, isNilpotent_iff_charpoly_eq_X_pow]
  constructor
  · intro hsum
    have hmem_nn : ∀ r ∈ A.charpoly.roots.map (fun w : ℂ ↦ ‖w‖ ^ 2), 0 ≤ r := fun r hr ↦ by
      obtain ⟨w, _, rfl⟩ := Multiset.mem_map.1 hr
      exact sq_nonneg _
    have hall := multiset_eq_zero_of_sum_eq_zero hmem_nn hsum
    have hroots : ∀ z ∈ A.charpoly.roots, z = 0 := fun z hz ↦
      norm_eq_zero.1 (sq_eq_zero_iff.1 (hall _ (Multiset.mem_map.2 ⟨z, hz, rfl⟩)))
    have hsplits := IsAlgClosed.splits A.charpoly
    have hprod := hsplits.eq_prod_roots_of_monic (Matrix.charpoly_monic A)
    rw [Multiset.eq_replicate_of_mem hroots, Multiset.map_replicate,
      Multiset.prod_replicate, ← Polynomial.Splits.natDegree_eq_card_roots hsplits,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hprod
    simpa using hprod
  · intro hchar
    rw [hchar, Polynomial.roots_X_pow]
    simp [Multiset.map_nsmul, Multiset.sum_nsmul]

/-- A matrix is non-nilpotent iff `0 < eigNormSqSum A`. -/
theorem eigNormSqSum_pos_iff_not_isNilpotent {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    0 < eigNormSqSum A ↔ ¬IsNilpotent A := by
  rw [lt_iff_le_and_ne, and_iff_right (eigNormSqSum_nonneg A), ne_comm,
    ← eigNormSqSum_eq_zero_iff_isNilpotent]

/-- The Euclidean gradient $\nabla E(A) = -4[A, [A, A^{\mathrm{H}}]]$. -/
def gradEnergy {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  (-4 : ℝ) • (A * (A * Aᴴ - Aᴴ * A) - (A * Aᴴ - Aᴴ * A) * A)

/-- Definitional expansion of `gradEnergy`. -/
theorem gradEnergy_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    gradEnergy A = (-4 : ℝ) • (A * (A * Aᴴ - Aᴴ * A) - (A * Aᴴ - Aᴴ * A) * A) := rfl

/-- The intrinsic (Riemannian) gradient of $\overline{E}$ on $\mathcal{U}_d$, obtained by
orthogonally projecting $\nabla E(A)$ onto $T_A \mathcal{U}_d = \mathrm{span}(A)^\perp$. -/
def riemGradEnergy {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  gradEnergy A - ⟪gradEnergy A, A⟫_ℝ • A

/-- Definitional expansion of `riemGradEnergy`. -/
theorem riemGradEnergy_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    riemGradEnergy A = gradEnergy A - ⟪gradEnergy A, A⟫_ℝ • A := rfl

/-- The Euclidean gradient $\nabla B(A) = -4[A, \mathrm{diag}([A, A^{\mathrm{H}}])]$. -/
def gradBenergy {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  (-4 : ℝ) •
    (A * Matrix.diagonal (A * Aᴴ - Aᴴ * A).diag - Matrix.diagonal (A * Aᴴ - Aᴴ * A).diag * A)

/-- Definitional expansion of `gradBenergy`. -/
theorem gradBenergy_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    gradBenergy A =
      (-4 : ℝ) • (A * Matrix.diagonal (A * Aᴴ - Aᴴ * A).diag -
        Matrix.diagonal (A * Aᴴ - Aᴴ * A).diag * A) := rfl

/-- The intrinsic (Riemannian) gradient of $\overline{B}$ on $\mathcal{U}_d$. -/
def riemGradBenergy {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  gradBenergy A - ⟪gradBenergy A, A⟫_ℝ • A

/-- Definitional expansion of `riemGradBenergy`. -/
theorem riemGradBenergy_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    riemGradBenergy A = gradBenergy A - ⟪gradBenergy A, A⟫_ℝ • A := rfl

/-- `gradEnergy` preserves real matrices. -/
theorem isRealMatrix_gradEnergy {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsRealMatrix A) :
    IsRealMatrix (gradEnergy A) := by
  obtain ⟨R, rfl⟩ := (isRealMatrix_iff_exists A).1 hA
  rw [gradEnergy_def, realToComplexMatrix_conjTranspose, ← realToComplexMatrix_mul,
    ← realToComplexMatrix_mul, ← map_sub, ← realToComplexMatrix_mul, ← realToComplexMatrix_mul,
    ← map_sub, ← map_smul]
  exact isRealMatrix_realToComplexMatrix _

/-- `riemGradEnergy` preserves real matrices. -/
theorem isRealMatrix_riemGradEnergy {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsRealMatrix A) :
    IsRealMatrix (riemGradEnergy A) := by
  rw [riemGradEnergy_def]
  intro i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, Complex.sub_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  rw [isRealMatrix_gradEnergy hA i j, hA i j]
  ring

/-- `gradBenergy` preserves real matrices. -/
theorem isRealMatrix_gradBenergy {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsRealMatrix A) :
    IsRealMatrix (gradBenergy A) := by
  obtain ⟨R, rfl⟩ := (isRealMatrix_iff_exists A).1 hA
  have hdiag : Matrix.diagonal (realToComplexMatrix d R * (realToComplexMatrix d R)ᴴ -
      (realToComplexMatrix d R)ᴴ * realToComplexMatrix d R).diag =
      realToComplexMatrix d (Matrix.diagonal (R * Rᵀ - Rᵀ * R).diag) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [Matrix.diagonal_apply_eq, Matrix.mul_apply]
    · simp [Matrix.diagonal_apply_ne, h]
  rw [gradBenergy_def, hdiag, ← realToComplexMatrix_mul, ← realToComplexMatrix_mul, ← map_sub,
    ← map_smul]
  exact isRealMatrix_realToComplexMatrix _

/-- `riemGradBenergy` preserves real matrices. -/
theorem isRealMatrix_riemGradBenergy {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsRealMatrix A) :
    IsRealMatrix (riemGradBenergy A) := by
  rw [riemGradBenergy_def]
  intro i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, Complex.sub_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  rw [isRealMatrix_gradBenergy hA i j, hA i j]
  ring

end Energies

/-! ### Topological and Optimization Predicates -/

section Predicates

/-- Invexity of a differentiable function on a real Hilbert space: there exists $\eta$ such that
$f(x) - f(u) \ge \langle \eta(x, u), \nabla f(u) \rangle$ for all $x, u$. -/
def IsInvex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) : Prop :=
  Differentiable ℝ f ∧ ∃ η : E → E → E, ∀ x u : E, ⟪η x u, gradient f u⟫_ℝ ≤ f x - f u

/-- Unfolded characterization of `IsInvex`. -/
theorem isInvex_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) :
    IsInvex f ↔
      Differentiable ℝ f ∧ ∃ η : E → E → E, ∀ x u : E, ⟪η x u, gradient f u⟫_ℝ ≤ f x - f u :=
  Iff.rfl

/-- A topological space `X` is $k$-connected when it is path-connected (in particular nonempty)
and its homotopy groups $\pi_j(X, x)$ are trivial for all $j \le k$. -/
def IsHomotopyKConnected (k : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  PathConnectedSpace X ∧ ∀ j : ℕ, j ≤ k → ∀ x : X, Subsingleton (π_ j X x)

/-- Characterization of `IsHomotopyKConnected`. -/
theorem isHomotopyKConnected_iff (k : ℕ) (X : Type*) [TopologicalSpace X] :
    IsHomotopyKConnected k X ↔
      PathConnectedSpace X ∧ ∀ j : ℕ, j ≤ k → ∀ x : X, Subsingleton (π_ j X x) :=
  Iff.rfl

end Predicates

end Papers.arxiv_2405_06190
