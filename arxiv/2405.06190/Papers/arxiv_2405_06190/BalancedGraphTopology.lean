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

public import Papers.arxiv_2405_06190.ComplexBalancedTwo
public import Papers.arxiv_2405_06190.NilpotentTopology
public import Papers.arxiv_2405_06190.SphereGraphConvergence
public import Papers.arxiv_2405_06190.UnitSphereConvergence

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Basic
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv

/-!
# Topology of Unit-Norm Balanced Matrices, Non-Nilpotent Repair, and $d = 2$ Counterexamples

This module formalizes §4.3 (`thm:topology_balanced_graphs`) of Needham and Shonkwiler,
*Geometric Approaches to Matrix Normalization and Graph Balancing* (`arXiv:2405.06190`,
`main.tex:880-890`), proving the general-$d$ homotopy equivalences on the non-nilpotent locus,
the low-dimensional ($d \le 1$) coincidences, and both the complex and real $d = 2$ statement
counterexamples, under standard Lean axioms.

## Main declarations

* General-$d$ homotopy equivalences and $k$-connectedness on the non-nilpotent balanced locus:
  `unitNormalHomotopyEquivNonNilpotentUnitBalanced`,
  `realUnitNormalHomotopyEquivRealNonNilpotentUnitBalanced`,
  `nonNilpotentUnitBalancedMatrices_isHomotopyKConnected`,
  `realNonNilpotentUnitBalancedMatrices_isHomotopyKConnected`.
* Low-dimensional ($d \le 1$) equality and homotopy equivalence:
  `unitNormalMatrices_eq_unitBalancedMatrices_of_le_one`,
  `realUnitNormalMatrices_eq_realUnitBalancedMatrices_of_le_one`,
  `unitNormalHomotopyEquivUnitBalancedOfLeOne`,
  `realUnitNormalHomotopyEquivRealUnitBalancedOfLeOne`.
* $2 \times 2$ balanced loci and $d = 2$ complex and real statement counterexamples:
  `not_homotopyEquiv_unitNormal_unitBalanced_two`,
  `mem_realUnitBalancedMatrices_two_iff`,
  `simplyConnectedSpace_realUnitBalancedMatrices_two`,
  `not_homotopyEquiv_realUnitNormal_realUnitBalanced_two`.

## Source correspondence

* §4.3 (`thm:topology_balanced_graphs`, `main.tex:884-890`): homotopy equivalence between
  $\mathcal{U}\mathcal{N}_d$ and $\mathcal{U}\mathcal{B}_d \cap \mathcal{M}_d$ (and between
  $\mathcal{U}\mathcal{N}_d^{\mathbb{R}}$ and
  $\mathcal{U}\mathcal{B}_d^{\mathbb{R}} \cap \mathcal{M}_d^{\mathbb{R}}$) via spherical strong
  deformation retractions of $\mathcal{U}_d \cap \mathcal{M}_d$, coincidence for $d \le 1$, and
  $d = 2$ complex and real counterexamples on the unrestricted loci $\mathcal{U}\mathcal{B}_2$ and
  $\mathcal{U}\mathcal{B}_2^{\mathbb{R}}$.

## Formalization Notes

In `thm:topology_balanced_graphs` (`main.tex:884-890`), the proof asserts that both
$\mathcal{U}\mathcal{N}_d$ and $\mathcal{U}\mathcal{B}_d$ (and their real counterparts) are
deformation retracts of the space of non-nilpotent unit-norm matrices. Unlike nonzero normal
matrices, unit-norm balanced matrices can be nilpotent (`exists_nilpotent_mem_unitBalancedMatrices`
and `exists_nilpotent_mem_realUnitBalancedMatrices` for $d \ge 2$). Restricting to the
non-nilpotent balanced locus yields the homotopy equivalences
`unitNormalHomotopyEquivNonNilpotentUnitBalanced` and
`realUnitNormalHomotopyEquivRealNonNilpotentUnitBalanced` for every $d$. On the unrestricted loci
at $d = 2$, $\pi_3(\mathcal{U}\mathcal{N}_2)$ is nontrivial
(`nontrivial_pi3_unitNormalMatrices_two`) while $\pi_3(\mathcal{U}\mathcal{B}_2) = 0$
(`subsingleton_pi3_unitBalancedMatrices_two`), so
$\mathcal{U}\mathcal{N}_2 \not\simeq_{\mathrm{h}} \mathcal{U}\mathcal{B}_2$
(`not_homotopyEquiv_unitNormal_unitBalanced_two`); likewise,
$\mathcal{U}\mathcal{B}_2^{\mathbb{R}} \cong S^2 \cup_{S^1} S^2$ is simply connected
(`simplyConnectedSpace_realUnitBalancedMatrices_two`) whereas
$\mathcal{U}\mathcal{N}_2^{\mathbb{R}}$ is not simply connected
(`not_simplyConnectedSpace_realUnitNormalMatrices_two`), so
$\mathcal{U}\mathcal{N}_2^{\mathbb{R}} \not\simeq_{\mathrm{h}}
\mathcal{U}\mathcal{B}_2^{\mathbb{R}}$ (`not_homotopyEquiv_realUnitNormal_realUnitBalanced_two`).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06190

open Matrix
open scoped ContinuousMap Matrix.Norms.Frobenius Topology unitInterval

/-! ### Coincidence of Normal and Balanced Unit-Norm Matrices for $d \le 1$ -/

section LeOneEquivalence

private lemma fin_eq_of_le_one {d : ℕ} (hd : d ≤ 1) (i j : Fin d) : i = j :=
  Fin.ext (by omega)

private lemma isStarNormal_of_le_one {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (hd : d ≤ 1)
    (A : Matrix (Fin d) (Fin d) 𝕜) :
    IsStarNormal A := by
  rw [isStarNormal_iff, commute_iff_eq, star_eq_conjTranspose]
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain rfl := fin_eq_of_le_one hd i j
  obtain rfl := fin_eq_of_le_one hd i k
  simp [Matrix.conjTranspose_apply, mul_comm]

private lemma mem_balancedMatrices_of_le_one {d : ℕ} (hd : d ≤ 1)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    A ∈ balancedMatrices d := by
  rw [mem_balancedMatrices_iff_forall]
  intro i
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fin_eq_of_le_one hd i j]

/-- For $d \le 1$, complex unit-norm normal matrices coincide with complex unit-norm balanced
matrices: $\mathcal{U}\mathcal{N}_d = \mathcal{U}\mathcal{B}_d$. -/
theorem unitNormalMatrices_eq_unitBalancedMatrices_of_le_one {d : ℕ} (hd : d ≤ 1) :
    unitNormalMatrices d = unitBalancedMatrices d := by
  ext A
  simp only [mem_unitNormalMatrices_iff, mem_unitBalancedMatrices_iff, ← mem_balancedMatrices_iff]
  exact ⟨fun h ↦ ⟨h.1, mem_balancedMatrices_of_le_one hd A⟩,
    fun h ↦ ⟨h.1, isStarNormal_of_le_one hd A⟩⟩

/-- For $d \le 1$, real unit-norm normal matrices coincide with real unit-norm balanced matrices:
$\mathcal{U}\mathcal{N}_d^{\mathbb{R}} = \mathcal{U}\mathcal{B}_d^{\mathbb{R}}$. -/
theorem realUnitNormalMatrices_eq_realUnitBalancedMatrices_of_le_one {d : ℕ} (hd : d ≤ 1) :
    realUnitNormalMatrices d = realUnitBalancedMatrices d := by
  ext A
  simp only [mem_realUnitNormalMatrices_iff, mem_realUnitBalancedMatrices_iff,
    ← mem_balancedMatrices_iff]
  exact ⟨fun h ↦ ⟨h.1, mem_balancedMatrices_of_le_one hd (realToComplexMatrix d A)⟩,
    fun h ↦ ⟨h.1, isStarNormal_of_le_one hd A⟩⟩

/-- Canonical homotopy equivalence $\mathcal{U}\mathcal{N}_d \simeq_{\mathrm{h}}
\mathcal{U}\mathcal{B}_d$ when $d \le 1$. -/
def unitNormalHomotopyEquivUnitBalancedOfLeOne {d : ℕ} (hd : d ≤ 1) :
    ↥(unitNormalMatrices d) ≃ₕ ↥(unitBalancedMatrices d) :=
  (Homeomorph.setCongr (unitNormalMatrices_eq_unitBalancedMatrices_of_le_one hd)).toHomotopyEquiv

/-- Canonical homotopy equivalence $\mathcal{U}\mathcal{N}_d^{\mathbb{R}} \simeq_{\mathrm{h}}
\mathcal{U}\mathcal{B}_d^{\mathbb{R}}$ when $d \le 1$. -/
def realUnitNormalHomotopyEquivRealUnitBalancedOfLeOne {d : ℕ} (hd : d ≤ 1) :
    ↥(realUnitNormalMatrices d) ≃ₕ ↥(realUnitBalancedMatrices d) :=
  (Homeomorph.setCongr
    (realUnitNormalMatrices_eq_realUnitBalancedMatrices_of_le_one hd)).toHomotopyEquiv

end LeOneEquivalence

/-! ### Simple Connectivity of $\mathcal{U}\mathcal{B}_2^{\mathbb{R}}$ and $d = 2$ Discrepancy -/

section RealBalancedTwo

private lemma real_frobenius_norm_eq_one_iff_sum {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖A‖ = 1 ↔ ∑ i : Fin d, ∑ j : Fin d, A i j ^ 2 = 1 := by
  have hsq : ‖A‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, A i j ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp [Real.norm_eq_abs, sq_abs]
  rw [← hsq]
  exact ⟨fun h ↦ by rw [h, one_pow],
    fun h ↦ (sq_eq_sq₀ (norm_nonneg A) zero_le_one).mp (by simpa using h)⟩

/-- Algebraic characterization of $2 \times 2$ real unit-norm balanced matrices:
$A \in \mathcal{U}\mathcal{B}_2^{\mathbb{R}}$ iff its four entries have sum of squares $1$ and
$A_{0,1}^2 = A_{1,0}^2$. -/
theorem mem_realUnitBalancedMatrices_two_iff {A : Matrix (Fin 2) (Fin 2) ℝ} :
    A ∈ realUnitBalancedMatrices 2 ↔
      A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2 = 1 ∧ A 0 1 ^ 2 = A 1 0 ^ 2 := by
  rw [mem_realUnitBalancedMatrices_iff, ← mem_balancedMatrices_iff, mem_balancedMatrices_iff_forall,
    real_frobenius_norm_eq_one_iff_sum, Fin.forall_fin_two]
  simp only [Fin.sum_univ_two, realToComplexMatrix_apply, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]
  constructor
  · rintro ⟨hnorm, h0, _⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hnorm, hbc⟩
    exact ⟨by linarith, by linarith, by linarith⟩

private abbrev RUB2 : Type := ↥(realUnitBalancedMatrices 2)

private def mat2 (a b c e : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else e)

private lemma continuous_mat2 {α : Type*} [TopologicalSpace α] {fa fb fc fe : α → ℝ}
    (ha : Continuous fa) (hb : Continuous fb) (hc : Continuous fc) (he : Continuous fe) :
    Continuous fun x ↦ mat2 (fa x) (fb x) (fc x) (fe x) := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> dsimp [mat2]
  · exact ha
  · exact hb
  · exact hc
  · exact he

private def mat2FromCoords (a e η ζ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 a ((η + ζ) / 2) ((η - ζ) / 2) e

private lemma continuous_mat2FromCoords {α : Type*} [TopologicalSpace α] {fa fe fη fζ : α → ℝ}
    (ha : Continuous fa) (he : Continuous fe) (hη : Continuous fη) (hζ : Continuous fζ) :
    Continuous fun x ↦ mat2FromCoords (fa x) (fe x) (fη x) (fζ x) :=
  continuous_mat2 ha ((hη.add hζ).div_const 2) ((hη.sub hζ).div_const 2) he

private lemma mat2FromCoords_00 (a e η ζ : ℝ) : mat2FromCoords a e η ζ 0 0 = a := rfl

private lemma mat2FromCoords_11 (a e η ζ : ℝ) : mat2FromCoords a e η ζ 1 1 = e := rfl

private lemma mat2FromCoords_sum (a e η ζ : ℝ) :
    mat2FromCoords a e η ζ 0 1 + mat2FromCoords a e η ζ 1 0 = η := by
  simp only [mat2FromCoords, mat2, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  ring

private lemma mat2FromCoords_sub (a e η ζ : ℝ) :
    mat2FromCoords a e η ζ 0 1 - mat2FromCoords a e η ζ 1 0 = ζ := by
  simp only [mat2FromCoords, mat2, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  ring

private lemma mat2FromCoords_self (A : Matrix (Fin 2) (Fin 2) ℝ) :
    mat2FromCoords (A 0 0) (A 1 1) (A 0 1 + A 1 0) (A 0 1 - A 1 0) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat2FromCoords, mat2]

private lemma mat2FromCoords_mem_iff {a e η ζ : ℝ} :
    mat2FromCoords a e η ζ ∈ realUnitBalancedMatrices 2 ↔
      a ^ 2 + e ^ 2 + (η ^ 2 + ζ ^ 2) / 2 = 1 ∧ η * ζ = 0 := by
  rw [mem_realUnitBalancedMatrices_two_iff]
  simp only [mat2FromCoords, mat2, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linear_combination h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linear_combination h2⟩

private lemma eta_mul_zeta_eq_zero {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A ∈ realUnitBalancedMatrices 2) :
    (A 0 1 + A 1 0) * (A 0 1 - A 1 0) = 0 := by
  have h := (mem_realUnitBalancedMatrices_two_iff.mp hA).2
  linear_combination h

private lemma coords_sum_sq_eq_one {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A ∈ realUnitBalancedMatrices 2) :
    A 0 0 ^ 2 + A 1 1 ^ 2 + ((A 0 1 + A 1 0) ^ 2 + (A 0 1 - A 1 0) ^ 2) / 2 = 1 := by
  have h := (mem_realUnitBalancedMatrices_two_iff.mp hA).1
  linarith

private lemma continuous_entry_rub2 (i j : Fin 2) :
    Continuous fun x : RUB2 ↦ x.1 i j := by
  have hm : Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i j :=
    (continuous_apply j).comp (continuous_apply i)
  exact hm.comp continuous_subtype_val

private def uplusSet : Set RUB2 :=
  {x | |x.1 0 1 - x.1 1 0| < 1}

private def uminusSet : Set RUB2 :=
  {x | |x.1 0 1 + x.1 1 0| < 1}

private lemma isOpen_uplusSet : IsOpen uplusSet :=
  isOpen_lt (((continuous_entry_rub2 0 1).sub (continuous_entry_rub2 1 0)).abs) continuous_const

private lemma isOpen_uminusSet : IsOpen uminusSet :=
  isOpen_lt (((continuous_entry_rub2 0 1).add (continuous_entry_rub2 1 0)).abs) continuous_const

private lemma interior_uplus_union_uminus :
    interior uplusSet ∪ interior uminusSet = Set.univ := by
  rw [isOpen_uplusSet.interior_eq, isOpen_uminusSet.interior_eq]
  ext x
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  rcases mul_eq_zero.mp (eta_mul_zeta_eq_zero x.2) with hη | hζ
  · right
    change |x.1 0 1 + x.1 1 0| < 1
    rw [hη, abs_zero]
    exact zero_lt_one
  · left
    change |x.1 0 1 - x.1 1 0| < 1
    rw [hζ, abs_zero]
    exact zero_lt_one

private def flipOffDiagMat (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 (A 0 0) (A 0 1) (-A 1 0) (A 1 1)

private lemma flipOffDiagMat_mem {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A ∈ realUnitBalancedMatrices 2) :
    flipOffDiagMat A ∈ realUnitBalancedMatrices 2 := by
  obtain ⟨h1, h2⟩ := mem_realUnitBalancedMatrices_two_iff.mp hA
  rw [mem_realUnitBalancedMatrices_two_iff]
  simp only [flipOffDiagMat, mat2, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, neg_sq]
  exact ⟨h1, h2⟩

private lemma flipOffDiagMat_involutive (A : Matrix (Fin 2) (Fin 2) ℝ) :
    flipOffDiagMat (flipOffDiagMat A) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flipOffDiagMat, mat2]

private lemma flipOffDiag_mem_uminus_iff {x : RUB2} :
    (⟨flipOffDiagMat x.1, flipOffDiagMat_mem x.2⟩ : RUB2) ∈ uminusSet ↔ x ∈ uplusSet := by
  change |flipOffDiagMat x.1 0 1 + flipOffDiagMat x.1 1 0| < 1 ↔ |x.1 0 1 - x.1 1 0| < 1
  simp only [flipOffDiagMat, mat2, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
    ← sub_eq_add_neg]

private def uplusHomeoUminus : ↥uplusSet ≃ₜ ↥uminusSet where
  toFun y := ⟨⟨flipOffDiagMat y.1.1, flipOffDiagMat_mem y.1.2⟩,
    flipOffDiag_mem_uminus_iff.mpr y.2⟩
  invFun z := ⟨⟨flipOffDiagMat z.1.1, flipOffDiagMat_mem z.1.2⟩, by
    have h := flipOffDiag_mem_uminus_iff (x := ⟨flipOffDiagMat z.1.1, flipOffDiagMat_mem z.1.2⟩)
    simp only [flipOffDiagMat_involutive] at h
    exact h.mp z.2⟩
  left_inv y := Subtype.ext (Subtype.ext (flipOffDiagMat_involutive y.1.1))
  right_inv z := Subtype.ext (Subtype.ext (flipOffDiagMat_involutive z.1.1))
  continuous_toFun := by
    have hmat : Continuous fun y : ↥uplusSet ↦ flipOffDiagMat y.1.1 :=
      continuous_mat2
        ((continuous_entry_rub2 0 0).comp continuous_subtype_val)
        ((continuous_entry_rub2 0 1).comp continuous_subtype_val)
        ((continuous_entry_rub2 1 0).comp continuous_subtype_val).neg
        ((continuous_entry_rub2 1 1).comp continuous_subtype_val)
    exact (hmat.subtype_mk fun y ↦ flipOffDiagMat_mem y.1.2).subtype_mk
      fun y ↦ flipOffDiag_mem_uminus_iff.mpr y.2
  continuous_invFun := by
    have hmat : Continuous fun z : ↥uminusSet ↦ flipOffDiagMat z.1.1 :=
      continuous_mat2
        ((continuous_entry_rub2 0 0).comp continuous_subtype_val)
        ((continuous_entry_rub2 0 1).comp continuous_subtype_val)
        ((continuous_entry_rub2 1 0).comp continuous_subtype_val).neg
        ((continuous_entry_rub2 1 1).comp continuous_subtype_val)
    exact (hmat.subtype_mk fun z ↦ flipOffDiagMat_mem z.1.2).subtype_mk _

private def vec3 (u v w : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦ if i = 0 then u else if i = 1 then v else w

private lemma continuous_vec3 {α : Type*} [TopologicalSpace α] {fu fv fw : α → ℝ}
    (hu : Continuous fu) (hv : Continuous fv) (hw : Continuous fw) :
    Continuous fun x ↦ vec3 (fu x) (fv x) (fw x) :=
  (PiLp.continuous_toLp 2 fun _ : Fin 3 ↦ ℝ).comp <|
    continuous_pi fun i : Fin 3 ↦ by
      fin_cases i <;> dsimp
      · exact hu
      · exact hv
      · exact hw

private lemma vec3_mem_sphere_iff {u v w : ℝ} :
    vec3 u v w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔
      u ^ 2 + v ^ 2 + w ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hsq : ‖vec3 u v w‖ ^ 2 = u ^ 2 + v ^ 2 + w ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [vec3, WithLp.ofLp_toLp, Fin.isValue, ↓reduceIte, one_ne_zero,
      Real.norm_eq_abs, sq_abs]
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp only [h20, h21, ↓reduceIte]
  rw [← hsq]
  exact ⟨fun h ↦ by rw [h, one_pow],
    fun h ↦ (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h)⟩

private lemma sq_lt_one_of_abs_lt_one {r : ℝ} (hr : |r| < 1) : r ^ 2 < 1 := by
  rw [abs_lt] at hr
  nlinarith

private lemma continuous_entry_uplus (i j : Fin 2) :
    Continuous fun y : ↥uplusSet ↦ y.1.1 i j :=
  (continuous_entry_rub2 i j).comp continuous_subtype_val

private def radPlusSq (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  A 0 0 ^ 2 + A 1 1 ^ 2 + (A 0 1 + A 1 0) ^ 2 / 2

private def radPlus (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Real.sqrt (radPlusSq A)

private lemma radPlusSq_pos_of_mem_uplus (y : ↥uplusSet) :
    0 < radPlusSq y.1.1 := by
  have hzeta_lt : (y.1.1 0 1 - y.1.1 1 0) ^ 2 < 1 := sq_lt_one_of_abs_lt_one y.2
  have hsum := coords_sum_sq_eq_one y.1.2
  dsimp only [radPlusSq]
  linarith

private lemma radPlus_pos_of_mem_uplus (y : ↥uplusSet) :
    0 < radPlus y.1.1 :=
  Real.sqrt_pos.mpr (radPlusSq_pos_of_mem_uplus y)

private lemma continuous_radPlus_uplus : Continuous fun y : ↥uplusSet ↦ radPlus y.1.1 :=
  Real.continuous_sqrt.comp
    ((((continuous_entry_uplus 0 0).pow 2).add ((continuous_entry_uplus 1 1).pow 2)).add
      ((((continuous_entry_uplus 0 1).add (continuous_entry_uplus 1 0)).pow 2).div_const 2))

private def uplusToSphere :
    C(↥uplusSet, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hmem (y : ↥uplusSet) :
      vec3 (y.1.1 0 0 / radPlus y.1.1) (y.1.1 1 1 / radPlus y.1.1)
        (((y.1.1 0 1 + y.1.1 1 0) / Real.sqrt 2) / radPlus y.1.1) ∈
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [vec3_mem_sphere_iff]
    have hr_sq : radPlus y.1.1 ^ 2 = radPlusSq y.1.1 :=
      Real.sq_sqrt (radPlusSq_pos_of_mem_uplus y).le
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [div_pow, div_pow, div_pow, div_pow, hsq2, hr_sq, ← add_div, ← add_div,
      div_eq_one_iff_eq (radPlusSq_pos_of_mem_uplus y).ne']
    rfl
  refine ⟨fun y ↦ ⟨_, hmem y⟩, ?_⟩
  have hrad_ne : ∀ y : ↥uplusSet, radPlus y.1.1 ≠ 0 :=
    fun y ↦ (radPlus_pos_of_mem_uplus y).ne'
  exact (continuous_vec3 ((continuous_entry_uplus 0 0).div continuous_radPlus_uplus hrad_ne)
    ((continuous_entry_uplus 1 1).div continuous_radPlus_uplus hrad_ne)
    ((((continuous_entry_uplus 0 1).add (continuous_entry_uplus 1 0)).div_const _).div
      continuous_radPlus_uplus hrad_ne)).subtype_mk hmem

private def sphereToUplus :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ↥uplusSet) := by
  let c0 (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ := (WithLp.ofLp v.1) 0
  let c1 (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ := (WithLp.ofLp v.1) 1
  let c2 (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ := (WithLp.ofLp v.1) 2
  have hv_sq (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      c0 v ^ 2 + c1 v ^ 2 + c2 v ^ 2 = 1 := by
    have hn : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    have hsq : ‖v.1‖ ^ 2 = c0 v ^ 2 + c1 v ^ 2 + c2 v ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [c0, c1, c2, Real.norm_eq_abs, sq_abs]
    rw [hn, one_pow] at hsq
    exact hsq.symm
  have hmem_rub (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      mat2FromCoords (c0 v) (c1 v) (Real.sqrt 2 * c2 v) 0 ∈ realUnitBalancedMatrices 2 := by
    rw [mat2FromCoords_mem_iff]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    refine ⟨?_, mul_zero _⟩
    rw [mul_pow, hsq2]
    linarith [hv_sq v]
  have hmem_up (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      (⟨mat2FromCoords (c0 v) (c1 v) (Real.sqrt 2 * c2 v) 0, hmem_rub v⟩ : RUB2) ∈ uplusSet := by
    change |mat2FromCoords _ _ _ 0 0 1 - mat2FromCoords _ _ _ 0 1 0| < 1
    rw [mat2FromCoords_sub, abs_zero]
    exact zero_lt_one
  refine ⟨fun v ↦ ⟨⟨_, hmem_rub v⟩, hmem_up v⟩, ?_⟩
  have hlp : Continuous fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ WithLp.ofLp v.1 :=
    (PiLp.continuous_ofLp 2 fun _ : Fin 3 ↦ ℝ).comp continuous_subtype_val
  have hc0 : Continuous c0 := (continuous_apply 0).comp hlp
  have hc1 : Continuous c1 := (continuous_apply 1).comp hlp
  have hc2 : Continuous c2 := (continuous_apply 2).comp hlp
  exact ((continuous_mat2FromCoords hc0 hc1 (continuous_const.mul hc2)
    continuous_const).subtype_mk hmem_rub).subtype_mk hmem_up

private lemma uplusToSphere_comp_sphereToUplus :
    uplusToSphere.comp sphereToUplus =
      ContinuousMap.id (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  ext v i
  have hv_sq : ((WithLp.ofLp v.1) 0) ^ 2 + ((WithLp.ofLp v.1) 1) ^ 2 +
      ((WithLp.ofLp v.1) 2) ^ 2 = 1 := by
    have hn : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    have hsq : ‖v.1‖ ^ 2 = ((WithLp.ofLp v.1) 0) ^ 2 + ((WithLp.ofLp v.1) 1) ^ 2 +
        ((WithLp.ofLp v.1) 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
    rw [hn, one_pow] at hsq
    exact hsq.symm
  let M := mat2FromCoords ((WithLp.ofLp v.1) 0) ((WithLp.ofLp v.1) 1)
    (Real.sqrt 2 * (WithLp.ofLp v.1) 2) 0
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hrad : radPlus M = 1 := by
    have hrsq : radPlusSq M = 1 := by
      dsimp only [radPlusSq, M]
      rw [mat2FromCoords_00, mat2FromCoords_11, mat2FromCoords_sum, mul_pow, hsq2]
      linarith [hv_sq]
    rw [radPlus, hrsq, Real.sqrt_one]
  change (WithLp.ofLp (vec3 (M 0 0 / radPlus M) (M 1 1 / radPlus M)
    (((M 0 1 + M 1 0) / Real.sqrt 2) / radPlus M))) i = (WithLp.ofLp v.1) i
  rw [hrad, div_one, div_one, div_one]
  dsimp only [M]
  rw [mat2FromCoords_00, mat2FromCoords_11, mat2FromCoords_sum, mul_div_cancel_left₀ _ hne2]
  fin_cases i <;> simp [vec3]

private def sphereToUplus_comp_homotopy :
    (sphereToUplus.comp uplusToSphere).Homotopy (ContinuousMap.id ↥uplusSet) := by
  let scale (p : unitInterval × ↥uplusSet) : ℝ :=
    Real.sqrt (1 - ((p.1 : ℝ) * (p.2.1.1 0 1 - p.2.1.1 1 0)) ^ 2 / 2) / radPlus p.2.1.1
  let mapMat (p : unitInterval × ↥uplusSet) : Matrix (Fin 2) (Fin 2) ℝ :=
    mat2FromCoords (scale p * p.2.1.1 0 0) (scale p * p.2.1.1 1 1)
      (scale p * (p.2.1.1 0 1 + p.2.1.1 1 0)) ((p.1 : ℝ) * (p.2.1.1 0 1 - p.2.1.1 1 0))
  have hmem_rub (p : unitInterval × ↥uplusSet) : mapMat p ∈ realUnitBalancedMatrices 2 := by
    rw [mat2FromCoords_mem_iff]
    have hzeta_lt : (p.2.1.1 0 1 - p.2.1.1 1 0) ^ 2 < 1 := sq_lt_one_of_abs_lt_one p.2.2
    have hs_sq_le : (p.1 : ℝ) ^ 2 ≤ 1 := by
      nlinarith [p.1.2.1, p.1.2.2]
    have h1_nonneg : 0 ≤ 1 - ((p.1 : ℝ) * (p.2.1.1 0 1 - p.2.1.1 1 0)) ^ 2 / 2 := by
      rw [mul_pow]
      nlinarith [sq_nonneg (p.2.1.1 0 1 - p.2.1.1 1 0)]
    have hr_pos : 0 < radPlusSq p.2.1.1 := radPlusSq_pos_of_mem_uplus p.2
    have hscale_sq : scale p ^ 2 =
        (1 - ((p.1 : ℝ) * (p.2.1.1 0 1 - p.2.1.1 1 0)) ^ 2 / 2) / radPlusSq p.2.1.1 := by
      dsimp only [scale]
      rw [div_pow, Real.sq_sqrt h1_nonneg, radPlus, Real.sq_sqrt hr_pos.le]
    refine ⟨?_, ?_⟩
    · have halg : (scale p * p.2.1.1 0 0) ^ 2 + (scale p * p.2.1.1 1 1) ^ 2 +
          ((scale p * (p.2.1.1 0 1 + p.2.1.1 1 0)) ^ 2 +
            ((p.1 : ℝ) * (p.2.1.1 0 1 - p.2.1.1 1 0)) ^ 2) / 2 =
          scale p ^ 2 * radPlusSq p.2.1.1 +
            ((p.1 : ℝ) * (p.2.1.1 0 1 - p.2.1.1 1 0)) ^ 2 / 2 := by
        dsimp only [radPlusSq]
        ring
      rw [halg, hscale_sq, div_mul_cancel₀ _ hr_pos.ne']
      ring
    · calc (scale p * (p.2.1.1 0 1 + p.2.1.1 1 0)) *
          ((p.1 : ℝ) * (p.2.1.1 0 1 - p.2.1.1 1 0))
          = scale p * (p.1 : ℝ) * ((p.2.1.1 0 1 + p.2.1.1 1 0) *
              (p.2.1.1 0 1 - p.2.1.1 1 0)) := by ring
        _ = 0 := by rw [eta_mul_zeta_eq_zero p.2.1.2, mul_zero]
  have hmem_up (p : unitInterval × ↥uplusSet) :
      (⟨mapMat p, hmem_rub p⟩ : RUB2) ∈ uplusSet := by
    change |mapMat p 0 1 - mapMat p 1 0| < 1
    rw [mat2FromCoords_sub, abs_mul, abs_of_nonneg p.1.2.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) p.1.2.2).trans_lt p.2.2
  have hcont : Continuous fun p : unitInterval × ↥uplusSet ↦
      (⟨⟨mapMat p, hmem_rub p⟩, hmem_up p⟩ : ↥uplusSet) := by
    have hs : Continuous fun p : unitInterval × ↥uplusSet ↦ (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have h00 : Continuous fun p : unitInterval × ↥uplusSet ↦ p.2.1.1 0 0 :=
      ((continuous_entry_rub2 0 0).comp continuous_subtype_val).comp continuous_snd
    have h01 : Continuous fun p : unitInterval × ↥uplusSet ↦ p.2.1.1 0 1 :=
      ((continuous_entry_rub2 0 1).comp continuous_subtype_val).comp continuous_snd
    have h10 : Continuous fun p : unitInterval × ↥uplusSet ↦ p.2.1.1 1 0 :=
      ((continuous_entry_rub2 1 0).comp continuous_subtype_val).comp continuous_snd
    have h11 : Continuous fun p : unitInterval × ↥uplusSet ↦ p.2.1.1 1 1 :=
      ((continuous_entry_rub2 1 1).comp continuous_subtype_val).comp continuous_snd
    have hrad : Continuous fun p : unitInterval × ↥uplusSet ↦ radPlus p.2.1.1 :=
      continuous_radPlus_uplus.comp continuous_snd
    have hscale : Continuous scale :=
      (Real.continuous_sqrt.comp
        (continuous_const.sub (((hs.mul (h01.sub h10)).pow 2).div_const 2))).div hrad
        fun p ↦ (radPlus_pos_of_mem_uplus p.2).ne'
    exact ((continuous_mat2FromCoords (hscale.mul h00) (hscale.mul h11)
      (hscale.mul (h01.add h10)) (hs.mul (h01.sub h10))).subtype_mk hmem_rub).subtype_mk hmem_up
  refine
    { toFun := fun p ↦ ⟨⟨mapMat p, hmem_rub p⟩, hmem_up p⟩
      continuous_toFun := hcont
      map_zero_left := fun y ↦ ?_
      map_one_left := fun y ↦ ?_ }
  · apply Subtype.ext
    apply Subtype.ext
    have hne2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hsc0 : scale (0, y) = 1 / radPlus y.1.1 := by
      simp [scale]
    change mapMat (0, y) = mat2FromCoords (y.1.1 0 0 / radPlus y.1.1) (y.1.1 1 1 / radPlus y.1.1)
      (Real.sqrt 2 * (((y.1.1 0 1 + y.1.1 1 0) / Real.sqrt 2) / radPlus y.1.1)) 0
    simp only [mapMat, hsc0, Set.Icc.coe_zero, zero_mul, one_div_mul_eq_div]
    congr 1
    rw [mul_div_assoc', mul_div_cancel₀ _ hne2]
  · apply Subtype.ext
    apply Subtype.ext
    have hsum := coords_sum_sq_eq_one y.1.2
    have h1_eq : 1 - ((1 : ℝ) * (y.1.1 0 1 - y.1.1 1 0)) ^ 2 / 2 = radPlusSq y.1.1 := by
      dsimp only [radPlusSq]
      linarith
    have hsc1 : scale (1, y) = 1 := by
      dsimp only [scale, Set.Icc.coe_one]
      rw [h1_eq, ← radPlus, div_self (radPlus_pos_of_mem_uplus y).ne']
    change mapMat (1, y) = y.1.1
    dsimp only [mapMat, Set.Icc.coe_one]
    rw [hsc1, one_mul, one_mul, one_mul, one_mul, mat2FromCoords_self]

private def uplusHomotopyEquivSphereTwo :
    ↥uplusSet ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 where
  toFun := uplusToSphere
  invFun := sphereToUplus
  left_inv := ⟨sphereToUplus_comp_homotopy⟩
  right_inv := ⟨uplusToSphere_comp_sphereToUplus ▸ ContinuousMap.Homotopy.refl _⟩

private lemma simplyConnectedSpace_uplusSet : SimplyConnectedSpace ↥uplusSet := by
  have _ : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 2) le_rfl
  exact uplusHomotopyEquivSphereTwo.simplyConnectedSpace

private lemma simplyConnectedSpace_uminusSet : SimplyConnectedSpace ↥uminusSet := by
  have _ : SimplyConnectedSpace ↥uplusSet := simplyConnectedSpace_uplusSet
  exact uplusHomeoUminus.symm.toHomotopyEquiv.simplyConnectedSpace

private lemma diag_mat2FromCoords_mem_inter {p q : ℝ}
    (hmem : mat2FromCoords p q 0 0 ∈ realUnitBalancedMatrices 2) :
    (⟨mat2FromCoords p q 0 0, hmem⟩ : RUB2) ∈ uplusSet ∩ uminusSet := by
  refine ⟨?_, ?_⟩
  · change |mat2FromCoords p q 0 0 0 1 - mat2FromCoords p q 0 0 1 0| < 1
    rw [mat2FromCoords_sub, abs_zero]
    exact zero_lt_one
  · change |mat2FromCoords p q 0 0 0 1 + mat2FromCoords p q 0 0 1 0| < 1
    rw [mat2FromCoords_sum, abs_zero]
    exact zero_lt_one

private def rub2Base : RUB2 :=
  ⟨mat2FromCoords 1 0 0 0, by rw [mat2FromCoords_mem_iff]; norm_num⟩

private lemma rub2Base_mem_inter : rub2Base ∈ uplusSet ∩ uminusSet :=
  diag_mat2FromCoords_mem_inter rub2Base.2

private lemma diag_sq_pos_of_mem_inter {x : RUB2} (hx : x ∈ uplusSet ∩ uminusSet) :
    0 < x.1 0 0 ^ 2 + x.1 1 1 ^ 2 := by
  have hsum := coords_sum_sq_eq_one x.2
  rcases mul_eq_zero.mp (eta_mul_zeta_eq_zero x.2) with hη | hζ
  · have hζ_sq : (x.1 0 1 - x.1 1 0) ^ 2 < 1 := sq_lt_one_of_abs_lt_one hx.1
    rw [hη] at hsum
    linarith
  · have hη_sq : (x.1 0 1 + x.1 1 0) ^ 2 < 1 := sq_lt_one_of_abs_lt_one hx.2
    rw [hζ] at hsum
    linarith

private lemma joined_diag_to_base {p q : ℝ} (hpq : p ^ 2 + q ^ 2 = 1) :
    have hmem_pq : mat2FromCoords p q 0 0 ∈ realUnitBalancedMatrices 2 := by
      rw [mat2FromCoords_mem_iff]
      exact ⟨by linarith, by norm_num⟩
    Joined
      (⟨⟨mat2FromCoords p q 0 0, hmem_pq⟩, diag_mat2FromCoords_mem_inter hmem_pq⟩ :
        ↥(uplusSet ∩ uminusSet))
      ⟨rub2Base, rub2Base_mem_inter⟩ := by
  intro hmem_pq
  have hz_mem : (p : ℂ) + (q : ℂ) * Complex.I ∈ Submonoid.unitSphere ℂ := by
    change (p : ℂ) + (q : ℂ) * Complex.I ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm]
    have hnsq : Complex.normSq ((p : ℂ) + (q : ℂ) * Complex.I) = 1 := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        Complex.add_im, Complex.mul_im, zero_add]
      linear_combination hpq
    rw [Complex.normSq_eq_norm_sq] at hnsq
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hnsq)
  let z : Circle := ⟨(p : ℂ) + (q : ℂ) * Complex.I, hz_mem⟩
  let θ : ℝ := Complex.arg (z : ℂ)
  let w (t : unitInterval) : Circle := Circle.exp ((1 - (t : ℝ)) * θ)
  have hw_rub (t : unitInterval) :
      mat2FromCoords (w t : ℂ).re (w t : ℂ).im 0 0 ∈ realUnitBalancedMatrices 2 := by
    rw [mat2FromCoords_mem_iff]
    have hnsq := Circle.normSq_coe (w t)
    rw [Complex.normSq_apply] at hnsq
    exact ⟨by linarith, by norm_num⟩
  have hw_inter (t : unitInterval) :
      (⟨mat2FromCoords (w t : ℂ).re (w t : ℂ).im 0 0, hw_rub t⟩ : RUB2) ∈
        uplusSet ∩ uminusSet :=
    diag_mat2FromCoords_mem_inter (hw_rub t)
  have hw_cont : Continuous w :=
    Circle.exp.continuous.comp ((continuous_const.sub continuous_subtype_val).mul continuous_const)
  have hcw : Continuous fun t : unitInterval ↦ (w t : ℂ) :=
    continuous_subtype_val.comp hw_cont
  refine ⟨{
    toFun := fun t ↦ ⟨⟨mat2FromCoords (w t : ℂ).re (w t : ℂ).im 0 0, hw_rub t⟩, hw_inter t⟩
    continuous_toFun :=
      ((continuous_mat2FromCoords (Complex.continuous_re.comp hcw)
        (Complex.continuous_im.comp hcw) continuous_const continuous_const).subtype_mk
        hw_rub).subtype_mk hw_inter
    source' := by
      apply Subtype.ext
      apply Subtype.ext
      have hw0 : w 0 = z := by
        dsimp only [w, θ, Set.Icc.coe_zero]
        rw [sub_zero, one_mul, Circle.exp_arg]
      have hz_re : (z : ℂ).re = p := by simp [z]
      have hz_im : (z : ℂ).im = q := by simp [z]
      change mat2FromCoords (w 0 : ℂ).re (w 0 : ℂ).im 0 0 = mat2FromCoords p q 0 0
      rw [hw0, hz_re, hz_im]
    target' := by
      apply Subtype.ext
      apply Subtype.ext
      have hw1 : w 1 = 1 := by
        dsimp only [w, Set.Icc.coe_one]
        rw [sub_self, zero_mul, Circle.exp_zero]
      change mat2FromCoords (w 1 : ℂ).re (w 1 : ℂ).im 0 0 = mat2FromCoords 1 0 0 0
      rw [hw1, Circle.coe_one, Complex.one_re, Complex.one_im] }⟩

private lemma joined_inter_to_base (z : ↥(uplusSet ∩ uminusSet)) :
    Joined z ⟨rub2Base, rub2Base_mem_inter⟩ := by
  let A := z.1.1
  let η := A 0 1 + A 1 0
  let ζ := A 0 1 - A 1 0
  have hdiag_pos : 0 < A 0 0 ^ 2 + A 1 1 ^ 2 := diag_sq_pos_of_mem_inter z.2
  let ρ₀ : ℝ := Real.sqrt (A 0 0 ^ 2 + A 1 1 ^ 2)
  have hρ₀_pos : 0 < ρ₀ := Real.sqrt_pos.mpr hdiag_pos
  let β (t : unitInterval) : ℝ :=
    Real.sqrt (1 - (1 - (t : ℝ)) ^ 2 * (η ^ 2 + ζ ^ 2) / 2) / ρ₀
  let γMat (t : unitInterval) : Matrix (Fin 2) (Fin 2) ℝ :=
    mat2FromCoords (β t * A 0 0) (β t * A 1 1) ((1 - (t : ℝ)) * η) ((1 - (t : ℝ)) * ζ)
  have hsum := coords_sum_sq_eq_one z.1.2
  have hoff_lt : (η ^ 2 + ζ ^ 2) / 2 < 1 := by linarith
  have hγ_rub (t : unitInterval) : γMat t ∈ realUnitBalancedMatrices 2 := by
    rw [mat2FromCoords_mem_iff]
    have h1m_le : (1 - (t : ℝ)) ^ 2 ≤ 1 := by
      nlinarith [t.2.1, t.2.2]
    have h1_nn : 0 ≤ 1 - (1 - (t : ℝ)) ^ 2 * (η ^ 2 + ζ ^ 2) / 2 := by
      nlinarith [sq_nonneg η, sq_nonneg ζ]
    have hβ_sq : β t ^ 2 =
        (1 - (1 - (t : ℝ)) ^ 2 * (η ^ 2 + ζ ^ 2) / 2) / (A 0 0 ^ 2 + A 1 1 ^ 2) := by
      dsimp only [β, ρ₀]
      rw [div_pow, Real.sq_sqrt h1_nn, Real.sq_sqrt hdiag_pos.le]
    refine ⟨?_, ?_⟩
    · have halg : (β t * A 0 0) ^ 2 + (β t * A 1 1) ^ 2 +
          (((1 - (t : ℝ)) * η) ^ 2 + ((1 - (t : ℝ)) * ζ) ^ 2) / 2 =
          β t ^ 2 * (A 0 0 ^ 2 + A 1 1 ^ 2) + (1 - (t : ℝ)) ^ 2 * (η ^ 2 + ζ ^ 2) / 2 := by ring
      rw [halg, hβ_sq, div_mul_cancel₀ _ hdiag_pos.ne']
      ring
    · calc ((1 - (t : ℝ)) * η) * ((1 - (t : ℝ)) * ζ)
          = (1 - (t : ℝ)) ^ 2 * (η * ζ) := by ring
        _ = 0 := by rw [eta_mul_zeta_eq_zero z.1.2, mul_zero]
  have hγ_inter (t : unitInterval) :
      (⟨γMat t, hγ_rub t⟩ : RUB2) ∈ uplusSet ∩ uminusSet := by
    have h1m_nn : 0 ≤ 1 - (t : ℝ) := unitInterval.one_sub_nonneg t
    have h1m_le : 1 - (t : ℝ) ≤ 1 := by linarith [t.2.1]
    refine ⟨?_, ?_⟩
    · change |γMat t 0 1 - γMat t 1 0| < 1
      rw [mat2FromCoords_sub, abs_mul, abs_of_nonneg h1m_nn]
      exact (mul_le_of_le_one_left (abs_nonneg _) h1m_le).trans_lt z.2.1
    · change |γMat t 0 1 + γMat t 1 0| < 1
      rw [mat2FromCoords_sum, abs_mul, abs_of_nonneg h1m_nn]
      exact (mul_le_of_le_one_left (abs_nonneg _) h1m_le).trans_lt z.2.2
  have hpq : (A 0 0 / ρ₀) ^ 2 + (A 1 1 / ρ₀) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div]
    have hρ_sq : ρ₀ ^ 2 = A 0 0 ^ 2 + A 1 1 ^ 2 := Real.sq_sqrt hdiag_pos.le
    rw [hρ_sq, div_self hdiag_pos.ne']
  have hmem_pq : mat2FromCoords (A 0 0 / ρ₀) (A 1 1 / ρ₀) 0 0 ∈ realUnitBalancedMatrices 2 := by
    rw [mat2FromCoords_mem_iff]
    exact ⟨by linarith, by norm_num⟩
  have hstep1 : Joined z
      ⟨⟨mat2FromCoords (A 0 0 / ρ₀) (A 1 1 / ρ₀) 0 0, hmem_pq⟩,
        diag_mat2FromCoords_mem_inter hmem_pq⟩ := by
    have h1m_cont : Continuous fun t : unitInterval ↦ 1 - (t : ℝ) :=
      continuous_const.sub continuous_subtype_val
    have hβ_cont : Continuous β :=
      (Real.continuous_sqrt.comp
        (continuous_const.sub (((h1m_cont.pow 2).mul continuous_const).div_const 2))).div_const ρ₀
    refine ⟨{
      toFun := fun t ↦ ⟨⟨γMat t, hγ_rub t⟩, hγ_inter t⟩
      continuous_toFun :=
        ((continuous_mat2FromCoords (hβ_cont.mul continuous_const) (hβ_cont.mul continuous_const)
          (h1m_cont.mul continuous_const) (h1m_cont.mul continuous_const)).subtype_mk
          hγ_rub).subtype_mk hγ_inter
      source' := by
        apply Subtype.ext
        apply Subtype.ext
        have hβ0 : β 0 = 1 := by
          dsimp only [β, ρ₀, Set.Icc.coe_zero]
          have h1 : 1 - (1 - (0 : ℝ)) ^ 2 * (η ^ 2 + ζ ^ 2) / 2 = A 0 0 ^ 2 + A 1 1 ^ 2 := by
            linarith [hsum]
          rw [h1, div_self hρ₀_pos.ne']
        change γMat 0 = A
        dsimp only [γMat, Set.Icc.coe_zero]
        rw [hβ0, sub_zero, one_mul, one_mul, one_mul, one_mul, mat2FromCoords_self]
      target' := by
        apply Subtype.ext
        apply Subtype.ext
        have hβ1 : β 1 = 1 / ρ₀ := by
          simp [β]
        change γMat 1 = mat2FromCoords (A 0 0 / ρ₀) (A 1 1 / ρ₀) 0 0
        simp only [γMat, hβ1, Set.Icc.coe_one, sub_self, zero_mul, one_div_mul_eq_div] }⟩
  exact hstep1.trans (joined_diag_to_base hpq)

private lemma isPathConnected_uplus_inter_uminus :
    IsPathConnected (uplusSet ∩ uminusSet) := by
  rw [isPathConnected_iff_pathConnectedSpace]
  refine @PathConnectedSpace.mk ↥(uplusSet ∩ uminusSet) _ ⟨⟨rub2Base, rub2Base_mem_inter⟩⟩
    fun x y ↦ ?_
  exact (joined_inter_to_base x).trans (joined_inter_to_base y).symm

/-- **Simple connectivity of $\mathcal{U}\mathcal{B}_2^{\mathbb{R}}$**: the space of $2 \times 2$
real unit-norm balanced matrices is simply connected (`S^2 ∪_{S^1} S^2`). -/
theorem simplyConnectedSpace_realUnitBalancedMatrices_two :
    SimplyConnectedSpace ↥(realUnitBalancedMatrices 2) := by
  have _ : SimplyConnectedSpace ↥uplusSet := simplyConnectedSpace_uplusSet
  have _ : SimplyConnectedSpace ↥uminusSet := simplyConnectedSpace_uminusSet
  exact TauCeti.simplyConnectedSpace_of_interior_union
    interior_uplus_union_uminus isPathConnected_uplus_inter_uminus

/-- **Discrepancy at $d = 2$ in the real case of `thm:topology_balanced_graphs`**: there is no
homotopy equivalence between $\mathcal{U}\mathcal{N}_2^{\mathbb{R}}$ and
$\mathcal{U}\mathcal{B}_2^{\mathbb{R}}$, because $\mathcal{U}\mathcal{B}_2^{\mathbb{R}}$ is simply
connected whereas $\mathcal{U}\mathcal{N}_2^{\mathbb{R}}$ is not simply connected. -/
theorem not_homotopyEquiv_realUnitNormal_realUnitBalanced_two :
    IsEmpty (↥(realUnitNormalMatrices 2) ≃ₕ ↥(realUnitBalancedMatrices 2)) :=
  ⟨fun e ↦ not_simplyConnectedSpace_realUnitNormalMatrices_two
    (e.simplyConnectedSpace_iff.mpr simplyConnectedSpace_realUnitBalancedMatrices_two)⟩

/-- **Discrepancy at $d = 2$ in the complex case of `thm:topology_balanced_graphs`**: there is no
homotopy equivalence between $\mathcal{U}\mathcal{N}_2$ and $\mathcal{U}\mathcal{B}_2$, because
$\pi_3(\mathcal{U}\mathcal{N}_2, x_0)$ is nontrivial whereas $\pi_3(\mathcal{U}\mathcal{B}_2, y)$
is trivial for every basepoint. -/
theorem not_homotopyEquiv_unitNormal_unitBalanced_two :
    IsEmpty (↥(unitNormalMatrices 2) ≃ₕ ↥(unitBalancedMatrices 2)) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := exists_nontrivial_pi3_unitNormalMatrices_two
  have hnt : Nontrivial (HomotopyGroup (Fin 3) ↥(unitNormalMatrices 2) x₀) := hx₀
  have hsub : Subsingleton (HomotopyGroup (Fin 3) ↥(unitBalancedMatrices 2) (e.toFun x₀)) :=
    subsingleton_pi3_unitBalancedMatrices_two (e.toFun x₀)
  have hsub' : Subsingleton (HomotopyGroup (Fin 3) ↥(unitNormalMatrices 2) x₀) :=
    @Equiv.subsingleton _ _ (HomotopyGroup.equivOfHomotopyEquiv (N := Fin 3) e x₀) hsub
  exact @false_of_nontrivial_of_subsingleton _ hnt hsub'

end RealBalancedTwo

/-! ### Non-Nilpotent Unit-Norm Balanced Homotopy Equivalences (`thm:topology_balanced_graphs`) -/

section NonNilpotentBalancedEquivalence

/-- **Repaired complex case of `thm:topology_balanced_graphs` (`main.tex:884-890`)**: for every
dimension $d$, the space $\mathcal{U}\mathcal{N}_d$ of complex unit-norm normal matrices is
homotopy equivalent to the space $\mathcal{U}\mathcal{B}_d \cap \mathcal{M}_d$ of non-nilpotent
complex unit-norm balanced matrices, since both are strong deformation retracts of
$\mathcal{U}_d \cap \mathcal{M}_d$. -/
def unitNormalHomotopyEquivNonNilpotentUnitBalanced (d : ℕ) :
    ↥(unitNormalMatrices d) ≃ₕ ↥(unitBalancedMatrices d ∩ nonNilpotentMatrices d) :=
  (unitNormalHomotopyEquivUnitSphereNonNilpotent d).trans
    (nonNilpotentUnitBalancedHomotopyEquivUnitSphereNonNilpotent d).symm

/-- **Repaired real case of `thm:topology_balanced_graphs` (`main.tex:884-890`)**: for every
dimension $d$, the space $\mathcal{U}\mathcal{N}_d^{\mathbb{R}}$ of real unit-norm normal matrices
is homotopy equivalent to the space
$\mathcal{U}\mathcal{B}_d^{\mathbb{R}} \cap \mathcal{M}_d^{\mathbb{R}}$ of non-nilpotent real
unit-norm balanced matrices, since both are strong deformation retracts of
$\mathcal{U}_d^{\mathbb{R}} \cap \mathcal{M}_d^{\mathbb{R}}$. -/
def realUnitNormalHomotopyEquivRealNonNilpotentUnitBalanced (d : ℕ) :
    ↥(realUnitNormalMatrices d) ≃ₕ ↥(realUnitBalancedMatrices d ∩ realNonNilpotentMatrices d) :=
  (realUnitNormalHomotopyEquivRealUnitSphereNonNilpotent d).trans
    (realNonNilpotentUnitBalancedHomotopyEquivRealUnitSphereNonNilpotent d).symm

/-- The space $\mathcal{U}\mathcal{B}_d \cap \mathcal{M}_d$ of non-nilpotent complex unit-norm
balanced matrices is homotopy $k$-connected whenever $k + 2 \le 2 d$. -/
theorem nonNilpotentUnitBalancedMatrices_isHomotopyKConnected {d k : ℕ} (hk : k + 2 ≤ 2 * d) :
    IsHomotopyKConnected k ↥(unitBalancedMatrices d ∩ nonNilpotentMatrices d) :=
  (unitNormalMatrices_isHomotopyKConnected hk).of_homotopyEquiv
    (unitNormalHomotopyEquivNonNilpotentUnitBalanced d)

/-- The space $\mathcal{U}\mathcal{B}_d^{\mathbb{R}} \cap \mathcal{M}_d^{\mathbb{R}}$ of
non-nilpotent real unit-norm balanced matrices is homotopy $k$-connected whenever $k + 2 \le d$. -/
theorem realNonNilpotentUnitBalancedMatrices_isHomotopyKConnected {d k : ℕ} (hk : k + 2 ≤ d) :
    IsHomotopyKConnected k ↥(realUnitBalancedMatrices d ∩ realNonNilpotentMatrices d) :=
  (realUnitNormalMatrices_isHomotopyKConnected hk).of_homotopyEquiv
    (realUnitNormalHomotopyEquivRealNonNilpotentUnitBalanced d)

end NonNilpotentBalancedEquivalence

end Papers.arxiv_2405_06190

end
