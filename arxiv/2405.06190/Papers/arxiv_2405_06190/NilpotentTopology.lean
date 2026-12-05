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

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Papers.arxiv_2405_06190.DeformationRetract

import Papers.arxiv_2405_06190.ComplementHomotopy
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.Topology.Homotopy.HomotopyEquiv
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv

/-!
# Homotopy Connectivity of Complex and Real Unit-Norm Normal Matrices

This module formalizes the topological connectivity theorems and sharpness counterexamples for the
spaces $\mathcal{U}\mathcal{N}_d$ and $\mathcal{U}\mathcal{N}_d^{\mathbb{R}}$ of complex and real
unit-norm normal matrices in §3.2 and §3.3 of Needham and Shonkwiler, *Geometric Approaches to
Matrix Normalization and Graph Balancing* (`arXiv:2405.06190`), under standard Lean axioms.

## Main declarations

* Homotopy invariance of $k$-connectedness and simple-connectivity bridge:
  `IsHomotopyKConnected.of_homotopyEquiv`, `IsHomotopyKConnected.simplyConnectedSpace`.
* Topology of complex unit-norm normal matrices $\mathcal{U}\mathcal{N}_d$:
  `unitNormalMatrices_isHomotopyKConnected`, `unitNormalMatrices_nonempty`,
  `unitNormalMatrices_pathConnectedSpace`, `unitNormalMatrices_connectedSpace`,
  `unitNormalMatrices_simplyConnectedSpace`.
* Topology of real unit-norm normal matrices $\mathcal{U}\mathcal{N}_d^{\mathbb{R}}$ and sharpness:
  `realUnitNormalMatrices_isHomotopyKConnected`, `realUnitNormalMatrices_nonempty`,
  `realUnitNormalMatrices_pathConnectedSpace`, `realUnitNormalMatrices_connectedSpace`,
  `realUnitNormalMatrices_simplyConnectedSpace`,
  `not_pathConnectedSpace_realUnitNormalMatrices_one`,
  `exists_nontrivial_fundamentalGroup_realUnitNormalMatrices_two`,
  `not_simplyConnectedSpace_realUnitNormalMatrices_two`.

## Source correspondence

* §3.2 (`thm:topology_unit_normal` and remark, `main.tex:579-585`, `611-617`):
  `unitNormalMatrices_isHomotopyKConnected`, `unitNormalMatrices_nonempty`,
  `unitNormalMatrices_pathConnectedSpace`, `unitNormalMatrices_connectedSpace`,
  `unitNormalMatrices_simplyConnectedSpace`.
* §3.3 (`thm:topology_unit_normal_real` and tightness remark, `main.tex:625-642`, `670-672`):
  `realUnitNormalMatrices_isHomotopyKConnected`, `realUnitNormalMatrices_nonempty`,
  `realUnitNormalMatrices_pathConnectedSpace`, `realUnitNormalMatrices_connectedSpace`,
  `realUnitNormalMatrices_simplyConnectedSpace`,
  `not_pathConnectedSpace_realUnitNormalMatrices_one`,
  `exists_nontrivial_fundamentalGroup_realUnitNormalMatrices_two`,
  `not_simplyConnectedSpace_realUnitNormalMatrices_two`.

## Formalization Notes

None. Note that in the remark following `thm:topology_unit_normal` (`main.tex:583-585`), matrix
dimensions satisfy the paper's standing convention $d \ge 1$ (since $\mathcal{U}\mathcal{N}_0 =
\emptyset$ is vacuously preconnected rather than a nonempty `ConnectedSpace`).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06190

open Matrix
open scoped ContinuousMap Matrix.Norms.Frobenius Topology unitInterval

/-! ### Transporting Homotopy $k$-Connectedness Across Homotopy Equivalences -/

section HomotopyInvariance

/-- Homotopy $k$-connectedness is invariant under homotopy equivalence: if $X \simeq_{\mathrm{h}} Y$
and $X$ is $k$-connected, then $Y$ is $k$-connected. -/
theorem IsHomotopyKConnected.of_homotopyEquiv {k : ℕ} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y) (hX : IsHomotopyKConnected k X) :
    IsHomotopyKConnected k Y := by
  rw [isHomotopyKConnected_iff] at hX ⊢
  obtain ⟨hPCX, hπX⟩ := hX
  have _ : PathConnectedSpace X := hPCX
  refine ⟨e.pathConnectedSpace, fun j hj y ↦ ?_⟩
  have _ : Subsingleton (π_ j X (e.symm y)) := hπX j hj (e.symm y)
  exact (HomotopyGroup.equivOfHomotopyEquiv (N := Fin j) e.symm y).subsingleton

/-- Any homotopy $1$-connected space is simply connected (`SimplyConnectedSpace`). -/
theorem IsHomotopyKConnected.simplyConnectedSpace {X : Type*} [TopologicalSpace X]
    (hX : IsHomotopyKConnected 1 X) :
    SimplyConnectedSpace X := by
  rw [isHomotopyKConnected_iff] at hX
  obtain ⟨hPC, hπ⟩ := hX
  have _ : PathConnectedSpace X := hPC
  obtain ⟨x₀⟩ := hPC.nonempty
  have _ : Subsingleton (π_ 1 X x₀) := hπ 1 le_rfl x₀
  have _ : Subsingleton (FundamentalGroup X x₀) :=
    (HomotopyGroup.pi1EquivFundamentalGroup (X := X) (x := x₀)).symm.subsingleton
  exact TauCeti.simplyConnectedSpace_of_subsingleton_fundamentalGroup x₀

end HomotopyInvariance

/-! ### Homotopy Connectivity of Complex Unit-Norm Normal Matrices -/

section ComplexUnitNormalTopology

/-- **Homotopy connectivity of complex unit-norm normal matrices**: the space
$\mathcal{U}\mathcal{N}_d$ is homotopy $k$-connected for all $k$ with $k + 2 \le 2 d$. -/
theorem unitNormalMatrices_isHomotopyKConnected {d k : ℕ} (hk : k + 2 ≤ 2 * d) :
    IsHomotopyKConnected k ↥(unitNormalMatrices d) :=
  IsHomotopyKConnected.of_homotopyEquiv (unitNormalHomotopyEquivNonNilpotent d).symm
    (nonNilpotentMatrices_isHomotopyKConnected hk)

/-- For every $d \ge 1$, the space $\mathcal{U}\mathcal{N}_d$ of complex unit-norm normal matrices
is path-connected. -/
theorem unitNormalMatrices_pathConnectedSpace {d : ℕ} (hd : 1 ≤ d) :
    PathConnectedSpace ↥(unitNormalMatrices d) :=
  (unitNormalMatrices_isHomotopyKConnected (d := d) (k := 0) (by omega)).1

/-- For every $d \ge 1$, the space $\mathcal{U}\mathcal{N}_d$ of complex unit-norm normal matrices
is nonempty. -/
theorem unitNormalMatrices_nonempty {d : ℕ} (hd : 1 ≤ d) :
    Nonempty ↥(unitNormalMatrices d) :=
  (unitNormalMatrices_pathConnectedSpace hd).nonempty

/-- For every $d \ge 1$, the space $\mathcal{U}\mathcal{N}_d$ of complex unit-norm normal matrices
is connected. -/
theorem unitNormalMatrices_connectedSpace {d : ℕ} (hd : 1 ≤ d) :
    ConnectedSpace ↥(unitNormalMatrices d) := by
  have _ := unitNormalMatrices_pathConnectedSpace hd
  infer_instance

/-- For every $d \ge 2$, the space $\mathcal{U}\mathcal{N}_d$ of complex unit-norm normal matrices
is simply connected. -/
theorem unitNormalMatrices_simplyConnectedSpace {d : ℕ} (hd : 2 ≤ d) :
    SimplyConnectedSpace ↥(unitNormalMatrices d) :=
  (unitNormalMatrices_isHomotopyKConnected (d := d) (k := 1) (by omega)).simplyConnectedSpace

end ComplexUnitNormalTopology

/-! ### Homotopy Connectivity of Real Unit-Norm Normal Matrices -/

section RealUnitNormalTopology

/-- **Homotopy connectivity of real unit-norm normal matrices**: the space
$\mathcal{U}\mathcal{N}_d^{\mathbb{R}}$ is homotopy $k$-connected for all $k$ with $k + 2 \le d$. -/
theorem realUnitNormalMatrices_isHomotopyKConnected {d k : ℕ} (hk : k + 2 ≤ d) :
    IsHomotopyKConnected k ↥(realUnitNormalMatrices d) :=
  IsHomotopyKConnected.of_homotopyEquiv (realUnitNormalHomotopyEquivRealNonNilpotent d).symm
    (realNonNilpotentMatrices_isHomotopyKConnected hk)

/-- For every $d \ge 1$, the space $\mathcal{U}\mathcal{N}_d^{\mathbb{R}}$ of real unit-norm normal
matrices is nonempty. -/
theorem realUnitNormalMatrices_nonempty {d : ℕ} (hd : 1 ≤ d) :
    Nonempty ↥(realUnitNormalMatrices d) := by
  obtain ⟨x⟩ := realNonNilpotentMatrices_nonempty hd
  exact ⟨(realUnitNormalHomotopyEquivRealNonNilpotent d).symm x⟩

/-- For every $d \ge 2$, the space $\mathcal{U}\mathcal{N}_d^{\mathbb{R}}$ of real unit-norm normal
matrices is path-connected. -/
theorem realUnitNormalMatrices_pathConnectedSpace {d : ℕ} (hd : 2 ≤ d) :
    PathConnectedSpace ↥(realUnitNormalMatrices d) :=
  (realUnitNormalMatrices_isHomotopyKConnected (d := d) (k := 0) (by omega)).1

/-- For every $d \ge 2$, the space $\mathcal{U}\mathcal{N}_d^{\mathbb{R}}$ of real unit-norm normal
matrices is connected. -/
theorem realUnitNormalMatrices_connectedSpace {d : ℕ} (hd : 2 ≤ d) :
    ConnectedSpace ↥(realUnitNormalMatrices d) := by
  have _ := realUnitNormalMatrices_pathConnectedSpace hd
  infer_instance

/-- For every $d \ge 3$, the space $\mathcal{U}\mathcal{N}_d^{\mathbb{R}}$ of real unit-norm normal
matrices is simply connected. -/
theorem realUnitNormalMatrices_simplyConnectedSpace {d : ℕ} (hd : 3 ≤ d) :
    SimplyConnectedSpace ↥(realUnitNormalMatrices d) :=
  (realUnitNormalMatrices_isHomotopyKConnected (d := d) (k := 1) (by omega)).simplyConnectedSpace

end RealUnitNormalTopology

/-! ### Sharpness at $d = 1$ and $d = 2$ for Real Unit-Norm Normal Matrices -/

section RealTightness

private lemma real_frobenius_norm_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

private lemma real_frobenius_norm_eq_one_iff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖A‖ = 1 ↔ ∑ i : Fin d, ∑ j : Fin d, A i j ^ 2 = 1 := by
  rw [← real_frobenius_norm_sq]
  exact ⟨fun h ↦ by rw [h, one_pow],
    fun h ↦ (sq_eq_sq₀ (norm_nonneg A) zero_le_one).mp (by simpa using h)⟩

private lemma entry_sq_eq_one_of_mem_realUnitNormal_one {A : Matrix (Fin 1) (Fin 1) ℝ}
    (hA : A ∈ realUnitNormalMatrices 1) :
    A 0 0 ^ 2 = 1 := by
  have h1 := (real_frobenius_norm_eq_one_iff A).mp hA.1
  simpa [Fin.sum_univ_one] using h1

private lemma const_one_mem_realUnitNormal_one :
    (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ)) ∈ realUnitNormalMatrices 1 := by
  refine ⟨?_, ?_⟩
  · rw [mem_realUnitSphereMatrices_iff, real_frobenius_norm_eq_one_iff]
    simp
  · rw [mem_realNormalMatrices_iff, isStarNormal_iff, commute_iff_eq, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial]
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply]

private lemma const_neg_one_mem_realUnitNormal_one :
    (Matrix.of fun _ _ : Fin 1 ↦ (-1 : ℝ)) ∈ realUnitNormalMatrices 1 := by
  refine ⟨?_, ?_⟩
  · rw [mem_realUnitSphereMatrices_iff, real_frobenius_norm_eq_one_iff]
    simp
  · rw [mem_realNormalMatrices_iff, isStarNormal_iff, commute_iff_eq, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial]
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply]

/-- **Sharpness at $d = 1$**: the space $\mathcal{U}\mathcal{N}_1^{\mathbb{R}} \cong \{\pm 1\}$ of
$1 \times 1$ real unit-norm normal matrices is not path-connected. -/
theorem not_pathConnectedSpace_realUnitNormalMatrices_one :
    ¬PathConnectedSpace ↥(realUnitNormalMatrices 1) := by
  intro hPC
  let xNeg : ↥(realUnitNormalMatrices 1) :=
    ⟨Matrix.of fun _ _ ↦ -1, const_neg_one_mem_realUnitNormal_one⟩
  let xPos : ↥(realUnitNormalMatrices 1) :=
    ⟨Matrix.of fun _ _ ↦ 1, const_one_mem_realUnitNormal_one⟩
  let γ : Path xNeg xPos := (hPC.joined xNeg xPos).somePath
  let g : ℝ → ℝ := fun t ↦ (γ (Set.projIcc 0 1 zero_le_one t)).1 0 0
  have hentry : Continuous fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0 :=
    (continuous_apply 0).comp (continuous_apply 0)
  have hg_cont : Continuous g :=
    hentry.comp (continuous_subtype_val.comp (γ.continuous.comp continuous_projIcc))
  have hg0 : g 0 = -1 := by
    have hp0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : unitInterval) := by
      ext
      simp
    change (γ (Set.projIcc 0 1 zero_le_one 0)).1 0 0 = -1
    rw [hp0, γ.source]
    rfl
  have hg1 : g 1 = 1 := by
    have hp1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : unitInterval) := by
      ext
      simp
    change (γ (Set.projIcc 0 1 zero_le_one 1)).1 0 0 = 1
    rw [hp1, γ.target]
    rfl
  have hmem0 : (0 : ℝ) ∈ Set.Icc (g 0) (g 1) := ⟨by linarith, by linarith⟩
  obtain ⟨t, _, hgt⟩ := intermediate_value_Icc zero_le_one hg_cont.continuousOn hmem0
  have hsq : g t ^ 2 = 1 :=
    entry_sq_eq_one_of_mem_realUnitNormal_one (γ (Set.projIcc 0 1 zero_le_one t)).2
  rw [hgt] at hsq
  norm_num at hsq

private def circleSectionMat (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then
      if j = 0 then z.re / Real.sqrt 2 else z.im / Real.sqrt 2
    else
      if j = 0 then -z.im / Real.sqrt 2 else z.re / Real.sqrt 2

private lemma continuous_circleSectionMat : Continuous circleSectionMat := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> dsimp [circleSectionMat]
  · exact Complex.continuous_re.div_const _
  · exact Complex.continuous_im.div_const _
  · exact Complex.continuous_im.neg.div_const _
  · exact Complex.continuous_re.div_const _

private lemma circleSectionMat_mem_realUnitNormal_of_normSq {w : ℂ} (hw : Complex.normSq w = 1) :
    circleSectionMat w ∈ realUnitNormalMatrices 2 := by
  have hnsq : w.re ^ 2 + w.im ^ 2 = 1 := by
    rw [Complex.normSq_apply] at hw
    linarith
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [mem_realUnitSphereMatrices_iff, real_frobenius_norm_eq_one_iff]
    simp only [Fin.sum_univ_two, circleSectionMat, Matrix.of_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero]
    rw [div_pow, div_pow, div_pow, neg_sq, hsq2]
    linarith
  · rw [mem_realNormalMatrices_iff, isStarNormal_iff, commute_iff_eq, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [circleSectionMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma circleSectionMat_mem_realUnitNormal (z : Circle) :
    circleSectionMat (z : ℂ) ∈ realUnitNormalMatrices 2 :=
  circleSectionMat_mem_realUnitNormal_of_normSq (Circle.normSq_coe z)

private def realUnitNormalTwoSection : C(Circle, ↥(realUnitNormalMatrices 2)) :=
  ⟨fun z ↦ ⟨circleSectionMat (z : ℂ), circleSectionMat_mem_realUnitNormal z⟩,
    (continuous_circleSectionMat.comp continuous_subtype_val).subtype_mk
      circleSectionMat_mem_realUnitNormal⟩

private def realNormalTwoCoordU (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (A 0 0 + A 1 1) / Real.sqrt 2

private def realNormalTwoCoordV (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (A 0 1 - A 1 0) / Real.sqrt 2

private def realNormalTwoCoordRho (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Real.sqrt (((A 0 0 - A 1 1) / Real.sqrt 2) ^ 2 + ((A 0 1 + A 1 0) / Real.sqrt 2) ^ 2)

private def realNormalTwoRetractVal (A : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  (realNormalTwoCoordU A : ℂ) + ((realNormalTwoCoordV A + realNormalTwoCoordRho A : ℝ) : ℂ) *
    Complex.I

private lemma continuous_realNormalTwoRetractVal : Continuous realNormalTwoRetractVal := by
  have h00 : Continuous fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0 :=
    (continuous_apply 0).comp (continuous_apply 0)
  have h01 : Continuous fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 1 :=
    (continuous_apply 1).comp (continuous_apply 0)
  have h10 : Continuous fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 1 0 :=
    (continuous_apply 0).comp (continuous_apply 1)
  have h11 : Continuous fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 1 1 :=
    (continuous_apply 1).comp (continuous_apply 1)
  have hu : Continuous realNormalTwoCoordU := (h00.add h11).div_const _
  have hv : Continuous realNormalTwoCoordV := (h01.sub h10).div_const _
  have hrho : Continuous realNormalTwoCoordRho :=
    Real.continuous_sqrt.comp
      ((((h00.sub h11).div_const _).pow 2).add (((h01.add h10).div_const _).pow 2))
  exact (Complex.continuous_ofReal.comp hu).add
    ((Complex.continuous_ofReal.comp (hv.add hrho)).mul continuous_const)

private lemma realNormalTwoRetractVal_mem_unitSphere {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A ∈ realUnitNormalMatrices 2) :
    realNormalTwoRetractVal A ∈ Submonoid.unitSphere ℂ := by
  have hnorm_entries : A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2 = 1 := by
    have h := (real_frobenius_norm_eq_one_iff A).mp hA.1
    simp only [Fin.sum_univ_two] at h
    linarith
  have hcomm : Aᵀ * A = A * Aᵀ := by
    have h := hA.2
    rwa [mem_realNormalMatrices_iff, isStarNormal_iff, commute_iff_eq, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at h
  have h00 : (Aᵀ * A) 0 0 = (A * Aᵀ) 0 0 := congr_fun (congr_fun hcomm 0) 0
  have h01 : (Aᵀ * A) 0 1 = (A * Aᵀ) 0 1 := congr_fun (congr_fun hcomm 0) 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] at h00 h01
  have hbc : (A 0 1 - A 1 0) * (A 0 1 + A 1 0) = 0 := by linear_combination -h00
  have hae : (A 0 1 - A 1 0) * (A 0 0 - A 1 1) = 0 := by linear_combination h01
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set w₁ : ℝ := (A 0 0 - A 1 1) / Real.sqrt 2
  set w₂ : ℝ := (A 0 1 + A 1 0) / Real.sqrt 2
  have hrho_sq : realNormalTwoCoordRho A ^ 2 = w₁ ^ 2 + w₂ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hv_rho_sq : (realNormalTwoCoordV A * realNormalTwoCoordRho A) ^ 2 = 0 := by
    rw [mul_pow, hrho_sq]
    dsimp only [realNormalTwoCoordV, w₁, w₂]
    have h4 : 4 * (((A 0 1 - A 1 0) / Real.sqrt 2) ^ 2 *
        (((A 0 0 - A 1 1) / Real.sqrt 2) ^ 2 + ((A 0 1 + A 1 0) / Real.sqrt 2) ^ 2)) =
        ((A 0 1 - A 1 0) * (A 0 0 - A 1 1)) ^ 2 +
          ((A 0 1 - A 1 0) * (A 0 1 + A 1 0)) ^ 2 := by
      rw [div_pow, div_pow, div_pow, hsq2]
      ring
    linarith [
      show ((A 0 1 - A 1 0) * (A 0 0 - A 1 1)) ^ 2 = 0 by rw [hae]; norm_num,
      show ((A 0 1 - A 1 0) * (A 0 1 + A 1 0)) ^ 2 = 0 by rw [hbc]; norm_num]
  have hv_rho : realNormalTwoCoordV A * realNormalTwoCoordRho A = 0 :=
    sq_eq_zero_iff.mp hv_rho_sq
  have hsum_sq : realNormalTwoCoordU A ^ 2 +
      (realNormalTwoCoordV A + realNormalTwoCoordRho A) ^ 2 = 1 := by
    have horth : realNormalTwoCoordU A ^ 2 + realNormalTwoCoordV A ^ 2 + w₁ ^ 2 + w₂ ^ 2 =
        A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2 := by
      dsimp only [realNormalTwoCoordU, realNormalTwoCoordV, w₁, w₂]
      rw [div_pow, div_pow, div_pow, div_pow, hsq2]
      ring
    nlinarith [hrho_sq, hv_rho, horth, hnorm_entries]
  change realNormalTwoRetractVal A ∈ Metric.sphere (0 : ℂ) 1
  rw [mem_sphere_zero_iff_norm]
  have hnsq : Complex.normSq (realNormalTwoRetractVal A) = 1 := by
    dsimp only [realNormalTwoRetractVal]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
      Complex.add_im, Complex.mul_im, zero_add]
    linear_combination hsum_sq
  rw [Complex.normSq_eq_norm_sq] at hnsq
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hnsq)

private def realUnitNormalTwoRetraction : C(↥(realUnitNormalMatrices 2), Circle) :=
  ⟨fun x ↦ ⟨realNormalTwoRetractVal x.1, realNormalTwoRetractVal_mem_unitSphere x.2⟩,
    (continuous_realNormalTwoRetractVal.comp continuous_subtype_val).subtype_mk fun x ↦
      realNormalTwoRetractVal_mem_unitSphere x.2⟩

private lemma realNormalTwoRetractVal_circleSectionMat (w : ℂ) :
    realNormalTwoRetractVal (circleSectionMat w) = w := by
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hu : realNormalTwoCoordU (circleSectionMat w) = w.re := by
    simp only [realNormalTwoCoordU, circleSectionMat, Matrix.of_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero]
    rw [← add_div, div_div, hsq2]
    ring
  have hv : realNormalTwoCoordV (circleSectionMat w) = w.im := by
    simp only [realNormalTwoCoordV, circleSectionMat, Matrix.of_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero]
    rw [sub_eq_add_neg, neg_div, neg_neg, ← add_div, div_div, hsq2]
    ring
  have hrho : realNormalTwoCoordRho (circleSectionMat w) = 0 := by
    simp only [realNormalTwoCoordRho, circleSectionMat, Matrix.of_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero]
    have h1 : (w.re / Real.sqrt 2 - w.re / Real.sqrt 2) / Real.sqrt 2 = 0 := by ring
    have h2 : (w.im / Real.sqrt 2 + -w.im / Real.sqrt 2) / Real.sqrt 2 = 0 := by ring
    rw [h1, h2]
    simp
  rw [realNormalTwoRetractVal, hu, hv, hrho, add_zero, Complex.re_add_im]

private lemma realUnitNormalTwoRetraction_comp_section :
    realUnitNormalTwoRetraction.comp realUnitNormalTwoSection = ContinuousMap.id Circle := by
  ext z
  exact realNormalTwoRetractVal_circleSectionMat (z : ℂ)

/-- **Nontriviality of $\pi_1(\mathcal{U}\mathcal{N}_2^{\mathbb{R}})$**: there exists a basepoint in
$\mathcal{U}\mathcal{N}_2^{\mathbb{R}}$ at which the fundamental group $\pi_1$ is nontrivial. -/
theorem exists_nontrivial_fundamentalGroup_realUnitNormalMatrices_two :
    ∃ x₀ : ↥(realUnitNormalMatrices 2), Nontrivial (π_ 1 ↥(realUnitNormalMatrices 2) x₀) := by
  let x₀ : ↥(realUnitNormalMatrices 2) := realUnitNormalTwoSection 1
  have hr : realUnitNormalTwoRetraction x₀ = 1 :=
    ContinuousMap.congr_fun realUnitNormalTwoRetraction_comp_section 1
  have hleft : Function.LeftInverse
      (FundamentalGroup.mapOfEq realUnitNormalTwoRetraction hr)
      (FundamentalGroup.mapOfEq realUnitNormalTwoSection rfl) :=
    FundamentalGroup.mapOfEq_mapOfEq_of_comp_eq_id
      realUnitNormalTwoRetraction realUnitNormalTwoSection rfl hr
      realUnitNormalTwoRetraction_comp_section
  have _ : Nontrivial (FundamentalGroup Circle 1) := Circle.nontrivial_fundamentalGroup 1
  have _ : Nontrivial (FundamentalGroup ↥(realUnitNormalMatrices 2) x₀) :=
    hleft.injective.nontrivial
  exact ⟨x₀, (HomotopyGroup.pi1EquivFundamentalGroup
    (X := ↥(realUnitNormalMatrices 2)) (x := x₀)).symm.injective.nontrivial⟩

/-- **Sharpness at $d = 2$**: the space $\mathcal{U}\mathcal{N}_2^{\mathbb{R}}$ of $2 \times 2$ real
unit-norm normal matrices is not simply connected. -/
theorem not_simplyConnectedSpace_realUnitNormalMatrices_two :
    ¬SimplyConnectedSpace ↥(realUnitNormalMatrices 2) := by
  intro hSC
  obtain ⟨x₀, hnt⟩ := exists_nontrivial_fundamentalGroup_realUnitNormalMatrices_two
  have _ : Nontrivial (π_ 1 ↥(realUnitNormalMatrices 2) x₀) := hnt
  have hloops := (simply_connected_iff_loops_nullhomotopic.mp hSC).2 x₀
  have _ : Subsingleton (FundamentalGroup ↥(realUnitNormalMatrices 2) x₀) :=
    TauCeti.subsingleton_fundamentalGroup_iff.mpr hloops
  have _ : Subsingleton (π_ 1 ↥(realUnitNormalMatrices 2) x₀) :=
    (HomotopyGroup.pi1EquivFundamentalGroup
      (X := ↥(realUnitNormalMatrices 2)) (x := x₀)).subsingleton
  exact false_of_nontrivial_of_subsingleton (π_ 1 ↥(realUnitNormalMatrices 2) x₀)

end RealTightness

end Papers.arxiv_2405_06190

end
