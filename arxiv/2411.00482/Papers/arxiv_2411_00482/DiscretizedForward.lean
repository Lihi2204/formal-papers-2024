module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Brojatsch, Bastian Harrach, "On the
   required number of electrodes for uniqueness and convex reformulation in an inverse
   coefficient problem", arXiv:2411.00482, https://arxiv.org/abs/2411.00482, DOI:
   https://doi.org/10.1088/1361-6420/ae1055. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00482.AbstractCriteria

import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Discretized Forward Operator and Semidefinite Programming Reformulation

For finite-dimensional Galerkin discretizations of the shunt electrode Robin problem given by
symmetric stiffness matrices `B₀ : Matrix (Fin D) (Fin D) ℝ`, Robin boundary matrices
`B : Fin n → Matrix (Fin D) (Fin D) ℝ`, and electrode load matrix `P : Matrix (Fin D) (Fin m) ℝ`,
this module formalizes the discretized system matrix `B₀ + ∑ i, γ i • B i`, the discretized
forward map `γ ↦ Pᵀ * (B₀ + ∑ i, γ i • B i)⁻¹ * P`, its infinite differentiability, exact
Fréchet derivative, Loewner antitonicity, and Loewner convexity on `posOrthant n`, the
Schur-complement block-matrix equivalence, the linear semidefinite programming reformulation on
coordinate boxes `box n a b`, and the resulting uniqueness, inverse Lipschitz stability, and
noiseless/noisy semidefinite reconstruction guarantees (`arXiv:2411.00482`).

## Main declarations

* Discretized system matrix and forward operator:
  `discretizedSystemMatrix`, `discretizedSystemMatrix_def`, `discretizedSystemMatrix_zero`,
  `discretizedSystemMatrix_one`, `discretizedSystemMatrix_sub`, `discretizedSystemMatrix_isSymm`,
  `discretizedSystemMatrix_posSemidef_of_nonneg`, `discretizedSystemMatrix_posDef_of_le`,
  `discretizedSystemMatrix_posDef_of_sum_posDef`, `discretizedForwardMap`,
  `discretizedForwardMap_def`, `discretizedForwardMap_isSymm`, `discretizedForwardMap_isSymmOn`,
  `discretizedForwardMap_posSemidef`, `discretizedForwardMap_posSemidef_of_nonneg`,
  `discretizedForwardMap_posDef`.
* Smoothness, Fréchet derivative, Loewner antitonicity, and Loewner convexity:
  `discretizedForwardDeriv`, `discretizedForwardDeriv_def`, `discretizedForwardDeriv_apply`,
  `discretizedForwardMap_contDiffOn`, `discretizedForwardMap_hasFDerivAt`,
  `discretizedForwardMap_fderiv`, `discretizedForwardMap_fderiv_nonpos`,
  `discretizedForwardMap_isLoewnerAntitoneOn`, `discretizedForwardMap_fderiv_le_sub`,
  `discretizedForwardMap_isLoewnerConvexOn`.
* Block matrices, Schur-complement SDP equivalence, and discretized inverse-problem theorems:
  `blockRobinMatrix`, `blockRobinMatrix_def`, `blockRobinMatrix_isSymm`, `blockDataMatrix`,
  `blockDataMatrix_def`, `blockDataMatrix_isSymm`,
  `discretizedForwardMap_le_iff_block_posSemidef`, `discretized_semidefinite_feasible_eq`,
  `discretized_uniqshunt`, `discretized_mainsemidefishunt_a`, `discretized_mainsemidefishunt_b`,
  `discretized_mainsemidefishunt`.

## Source correspondence

`requirednumberofelectrodes.tex` (`arXiv:2411.00482`), Section 3.1
(lines 555–568) and Section 3.4 (lines 638–691):
* Section 3.1 (lines 560–562): `discretizedSystemMatrix`, `discretizedForwardMap`,
  `discretizedForwardMap_isSymm`, `discretizedForwardMap_posDef`.
* Section 3.1 (lines 562–567): `discretizedForwardMap_contDiffOn`,
  `discretizedForwardMap_hasFDerivAt`, `discretizedForwardMap_fderiv`,
  `discretizedForwardMap_fderiv_nonpos`, `discretizedForwardMap_isLoewnerAntitoneOn`,
  `discretizedForwardMap_fderiv_le_sub`, `discretizedForwardMap_isLoewnerConvexOn`.
* `\label{discreteinverseproblem}` (lines 638–646): discretized inverse problem for
  `discretizedForwardMap`.
* Section 3.4 Schur-complement Lemma 4 (lines 648–666): `blockRobinMatrix`, `blockDataMatrix`,
  `discretizedForwardMap_le_iff_block_posSemidef`.
* `\label{lineareqn}` (lines 686–691): `discretized_semidefinite_feasible_eq`,
  `discretized_uniqshunt`, `discretized_mainsemidefishunt_a`, `discretized_mainsemidefishunt_b`,
  `discretized_mainsemidefishunt`.

## Formalization Notes

* `discretized_mainsemidefishunt*` use the repaired `convexStepBound` constant (`- 4 * n + 5`)
  from `AbstractCriteria`.
-/

public section

namespace Papers.arxiv_2411_00482

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### Discretized System Matrix and Forward Operator -/

section DiscretizedOperator

/-- The discretized Robin system matrix `A(γ) = B₀ + ∑ i, γ i • B i`. -/
def discretizedSystemMatrix {D n : ℕ} (B₀ : Matrix (Fin D) (Fin D) ℝ)
    (B : Fin n → Matrix (Fin D) (Fin D) ℝ) (γ : Fin n → ℝ) :
    Matrix (Fin D) (Fin D) ℝ :=
  B₀ + ∑ i : Fin n, γ i • B i

theorem discretizedSystemMatrix_def {D n : ℕ} (B₀ : Matrix (Fin D) (Fin D) ℝ)
    (B : Fin n → Matrix (Fin D) (Fin D) ℝ) (γ : Fin n → ℝ) :
    discretizedSystemMatrix B₀ B γ = B₀ + ∑ i : Fin n, γ i • B i := by rfl

/-- At `γ = 0`, `discretizedSystemMatrix B₀ B 0` reduces to `B₀`. -/
@[simp, grind =]
theorem discretizedSystemMatrix_zero {D n : ℕ} (B₀ : Matrix (Fin D) (Fin D) ℝ)
    (B : Fin n → Matrix (Fin D) (Fin D) ℝ) :
    discretizedSystemMatrix B₀ B 0 = B₀ := by
  simp [discretizedSystemMatrix_def]

/-- At `γ = 1`, `discretizedSystemMatrix B₀ B 1` equals `B₀ + ∑ i, B i`. -/
theorem discretizedSystemMatrix_one {D n : ℕ} (B₀ : Matrix (Fin D) (Fin D) ℝ)
    (B : Fin n → Matrix (Fin D) (Fin D) ℝ) :
    discretizedSystemMatrix B₀ B 1 = B₀ + ∑ i : Fin n, B i := by
  simp [discretizedSystemMatrix_def]

/-- Difference of discretized system matrices cancels `B₀`:
`A(γ) - A(γ₀) = ∑ i, (γ i - γ₀ i) • B i`. -/
theorem discretizedSystemMatrix_sub {D n : ℕ} (B₀ : Matrix (Fin D) (Fin D) ℝ)
    (B : Fin n → Matrix (Fin D) (Fin D) ℝ) (γ γ₀ : Fin n → ℝ) :
    discretizedSystemMatrix B₀ B γ - discretizedSystemMatrix B₀ B γ₀ =
      ∑ i : Fin n, (γ i - γ₀ i) • B i := by
  rw [discretizedSystemMatrix_def, discretizedSystemMatrix_def, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sub_smul]

/-- Symmetry of the discretized system matrix when `B₀` and every `B i` are symmetric. -/
theorem discretizedSystemMatrix_isSymm {D n : ℕ} {B₀ : Matrix (Fin D) (Fin D) ℝ}
    {B : Fin n → Matrix (Fin D) (Fin D) ℝ} (hB₀ : B₀.IsSymm) (hB : ∀ i, (B i).IsSymm)
    (γ : Fin n → ℝ) : (discretizedSystemMatrix B₀ B γ).IsSymm := by
  rw [discretizedSystemMatrix_def]
  refine hB₀.add ?_
  rw [Matrix.IsSymm, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_smul, (hB i).eq]

/-- Positive semidefiniteness of `discretizedSystemMatrix` when `B₀`, each `B i` are positive
semidefinite and `0 ≤ γ`. -/
theorem discretizedSystemMatrix_posSemidef_of_nonneg {D n : ℕ} {B₀ : Matrix (Fin D) (Fin D) ℝ}
    {B : Fin n → Matrix (Fin D) (Fin D) ℝ} (hB₀ : B₀.PosSemidef) (hB : ∀ i, (B i).PosSemidef)
    {γ : Fin n → ℝ} (hγ : 0 ≤ γ) : (discretizedSystemMatrix B₀ B γ).PosSemidef := by
  rw [discretizedSystemMatrix_def]
  exact hB₀.add (Matrix.posSemidef_sum Finset.univ fun i _ ↦ (hB i).smul (hγ i))

/-- Monotonicity of positive definiteness for `discretizedSystemMatrix` when every `B i` is positive
semidefinite and `γ₀ ≤ γ`. -/
theorem discretizedSystemMatrix_posDef_of_le {D n : ℕ} {B₀ : Matrix (Fin D) (Fin D) ℝ}
    {B : Fin n → Matrix (Fin D) (Fin D) ℝ} (hB : ∀ i, (B i).PosSemidef) {γ₀ γ : Fin n → ℝ}
    (hγ₀ : (discretizedSystemMatrix B₀ B γ₀).PosDef) (hle : γ₀ ≤ γ) :
    (discretizedSystemMatrix B₀ B γ).PosDef := by
  have heq : discretizedSystemMatrix B₀ B γ =
      discretizedSystemMatrix B₀ B γ₀ + ∑ i : Fin n, (γ i - γ₀ i) • B i := by
    rw [← discretizedSystemMatrix_sub B₀ B γ γ₀, add_sub_cancel]
  rw [heq]
  exact hγ₀.add_posSemidef
    (Matrix.posSemidef_sum Finset.univ fun i _ ↦ (hB i).smul (sub_nonneg.mpr (hle i)))

/-- Positive definiteness of `discretizedSystemMatrix` on `posOrthant n` whenever `B₀`, every `B i`
are positive semidefinite and `B₀ + ∑ i, B i` is positive definite. -/
theorem discretizedSystemMatrix_posDef_of_sum_posDef {D n : ℕ} {B₀ : Matrix (Fin D) (Fin D) ℝ}
    {B : Fin n → Matrix (Fin D) (Fin D) ℝ} (hB₀ : B₀.PosSemidef) (hB : ∀ i, (B i).PosSemidef)
    (hsum : (B₀ + ∑ i : Fin n, B i).PosDef) {γ : Fin n → ℝ} (hγ : γ ∈ posOrthant n) :
    (discretizedSystemMatrix B₀ B γ).PosDef := by
  rw [discretizedSystemMatrix_def]
  by_cases hn : n = 0
  · subst hn
    simpa using hsum
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
    set g : ℝ := Finset.univ.inf' Finset.univ_nonempty γ
    have hg_pos : 0 < g := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
      mem_posOrthant.mp hγ i
    set c : ℝ := min 1 g
    have hc_pos : 0 < c := lt_min zero_lt_one hg_pos
    have hc1 : 0 ≤ 1 - c := sub_nonneg.mpr (min_le_left 1 g)
    have hcg : ∀ i : Fin n, 0 ≤ γ i - c := fun i ↦
      sub_nonneg.mpr ((min_le_right 1 g).trans (Finset.inf'_le γ (Finset.mem_univ i)))
    have hsplit : B₀ + ∑ i : Fin n, γ i • B i =
        c • (B₀ + ∑ i : Fin n, B i) +
          ((1 - c) • B₀ + ∑ i : Fin n, (γ i - c) • B i) := by
      calc B₀ + ∑ i : Fin n, γ i • B i
          = (c • B₀ + (1 - c) • B₀) +
              (∑ i : Fin n, c • B i + ∑ i : Fin n, (γ i - c) • B i) := by
              rw [← add_smul, add_sub_cancel, one_smul, ← Finset.sum_add_distrib]
              congr 1
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← add_smul, add_sub_cancel]
        _ = c • (B₀ + ∑ i : Fin n, B i) +
              ((1 - c) • B₀ + ∑ i : Fin n, (γ i - c) • B i) := by
              rw [smul_add, Finset.smul_sum]
              abel
    rw [hsplit]
    exact (hsum.smul hc_pos).add_posSemidef
      ((hB₀.smul hc1).add (Matrix.posSemidef_sum Finset.univ fun i _ ↦ (hB i).smul (hcg i)))

/-- The discretized shunt electrode forward operator
`F(γ) = Pᵀ * (B₀ + ∑ i, γ i • B i)⁻¹ * P`. -/
noncomputable def discretizedForwardMap {D n m : ℕ} (B₀ : Matrix (Fin D) (Fin D) ℝ)
    (B : Fin n → Matrix (Fin D) (Fin D) ℝ) (P : Matrix (Fin D) (Fin m) ℝ)
    (γ : Fin n → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Pᵀ * (discretizedSystemMatrix B₀ B γ)⁻¹ * P

theorem discretizedForwardMap_def {D n m : ℕ} (B₀ : Matrix (Fin D) (Fin D) ℝ)
    (B : Fin n → Matrix (Fin D) (Fin D) ℝ) (P : Matrix (Fin D) (Fin m) ℝ)
    (γ : Fin n → ℝ) :
    discretizedForwardMap B₀ B P γ = Pᵀ * (discretizedSystemMatrix B₀ B γ)⁻¹ * P := by rfl

/-- Symmetry of `discretizedForwardMap B₀ B P γ` when `B₀` and every `B i` are symmetric. -/
theorem discretizedForwardMap_isSymm {D n m : ℕ} {B₀ : Matrix (Fin D) (Fin D) ℝ}
    {B : Fin n → Matrix (Fin D) (Fin D) ℝ} (P : Matrix (Fin D) (Fin m) ℝ)
    (hB₀ : B₀.IsSymm) (hB : ∀ i, (B i).IsSymm) (γ : Fin n → ℝ) :
    (discretizedForwardMap B₀ B P γ).IsSymm := by
  rw [discretizedForwardMap_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, (discretizedSystemMatrix_isSymm hB₀ hB γ).eq,
    Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Symmetry on `posOrthant n` of `discretizedForwardMap B₀ B P` whenever `discretizedSystemMatrix`
is positive definite on `posOrthant n`. -/
theorem discretizedForwardMap_isSymmOn {D n m : ℕ} (B₀ : Matrix (Fin D) (Fin D) ℝ)
    (B : Fin n → Matrix (Fin D) (Fin D) ℝ) (P : Matrix (Fin D) (Fin m) ℝ)
    (hpos : ∀ γ ∈ posOrthant n, (discretizedSystemMatrix B₀ B γ).PosDef) :
    IsSymmOn (posOrthant n) (discretizedForwardMap B₀ B P) := by
  intro γ hγ
  have hsymA : (discretizedSystemMatrix B₀ B γ).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (hpos γ hγ).isHermitian
  rw [discretizedForwardMap_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, hsymA.eq, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Positive semidefiniteness of `discretizedForwardMap B₀ B P γ` whenever
`discretizedSystemMatrix B₀ B γ` is positive semidefinite. -/
theorem discretizedForwardMap_posSemidef {D n m : ℕ} {B₀ : Matrix (Fin D) (Fin D) ℝ}
    {B : Fin n → Matrix (Fin D) (Fin D) ℝ} (P : Matrix (Fin D) (Fin m) ℝ) {γ : Fin n → ℝ}
    (hA : (discretizedSystemMatrix B₀ B γ).PosSemidef) :
    (discretizedForwardMap B₀ B P γ).PosSemidef := by
  rw [discretizedForwardMap_def, ← Matrix.conjTranspose_eq_transpose_of_trivial P]
  exact hA.inv.conjTranspose_mul_mul_same P

/-- Positive semidefiniteness of `discretizedForwardMap B₀ B P γ` when `B₀`, every `B i` are
positive semidefinite and `0 ≤ γ`. -/
theorem discretizedForwardMap_posSemidef_of_nonneg {D n m : ℕ} {B₀ : Matrix (Fin D) (Fin D) ℝ}
    {B : Fin n → Matrix (Fin D) (Fin D) ℝ} (P : Matrix (Fin D) (Fin m) ℝ)
    (hB₀ : B₀.PosSemidef) (hB : ∀ i, (B i).PosSemidef) {γ : Fin n → ℝ} (hγ : 0 ≤ γ) :
    (discretizedForwardMap B₀ B P γ).PosSemidef :=
  discretizedForwardMap_posSemidef P (discretizedSystemMatrix_posSemidef_of_nonneg hB₀ hB hγ)

/-- Positive definiteness of `discretizedForwardMap B₀ B P γ` when `discretizedSystemMatrix` is
positive definite and `P.mulVec` is injective. -/
theorem discretizedForwardMap_posDef {D n m : ℕ} {B₀ : Matrix (Fin D) (Fin D) ℝ}
    {B : Fin n → Matrix (Fin D) (Fin D) ℝ} {P : Matrix (Fin D) (Fin m) ℝ} {γ : Fin n → ℝ}
    (hA : (discretizedSystemMatrix B₀ B γ).PosDef) (hP : Function.Injective P.mulVec) :
    (discretizedForwardMap B₀ B P γ).PosDef := by
  rw [discretizedForwardMap_def, ← Matrix.conjTranspose_eq_transpose_of_trivial P]
  exact hA.inv.conjTranspose_mul_mul_same hP

end DiscretizedOperator

/-! ### Smoothness, Exact Fréchet Derivative, Loewner Antitonicity, and Convexity -/

section DiscretizedCalculus

private noncomputable def toEuclideanCLMEquiv (D : ℕ) :
    Matrix (Fin D) (Fin D) ℝ ≃L[ℝ]
      (EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D)) where
  toFun := Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℝ)
  invFun := (Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℝ)).symm
  left_inv := (Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℝ)).left_inv
  right_inv := (Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℝ)).right_inv
  map_add' := map_add _
  map_smul' := map_smul _
  continuous_toFun :=
    (AddMonoidHomClass.isometry_iff_norm
      (Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℝ))).mpr
      (fun M ↦ (Matrix.l2_opNorm_toEuclideanCLM M).symm) |>.continuous
  continuous_invFun :=
    (AddMonoidHomClass.isometry_iff_norm
      (Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℝ)).symm).mpr
      (fun L ↦ by
        rw [← Matrix.l2_opNorm_toEuclideanCLM, StarAlgEquiv.apply_symm_apply]) |>.continuous

@[simp]
private lemma toEuclideanCLMEquiv_apply {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ) :
    toEuclideanCLMEquiv D M = Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℝ) M := rfl

@[simp]
private lemma toEuclideanCLMEquiv_symm_apply {D : ℕ}
    (L : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D)) :
    (toEuclideanCLMEquiv D).symm L = (Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℝ)).symm L := rfl

private lemma toEuclideanCLM_isInvertible_of_isUnit {D : ℕ} {M : Matrix (Fin D) (Fin D) ℝ}
    (hM : IsUnit M) :
    (Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℝ) M).IsInvertible := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℝ) M⁻¹) ?_ ?_
  · rw [← ContinuousLinearMap.mul_def, ← map_mul, Matrix.mul_nonsing_inv M hdet, map_one,
      ← ContinuousLinearMap.one_def]
  · rw [← ContinuousLinearMap.mul_def, ← map_mul, Matrix.nonsing_inv_mul M hdet, map_one,
      ← ContinuousLinearMap.one_def]

private lemma toEuclideanCLM_inverse_eq_of_isUnit {D : ℕ} {M : Matrix (Fin D) (Fin D) ℝ}
    (hM : IsUnit M) :
    (Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℝ) M).inverse =
      Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℝ) M⁻¹ := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  refine ContinuousLinearMap.inverse_eq ?_ ?_
  · rw [← ContinuousLinearMap.mul_def, ← map_mul, Matrix.mul_nonsing_inv M hdet, map_one,
      ← ContinuousLinearMap.one_def]
  · rw [← ContinuousLinearMap.mul_def, ← map_mul, Matrix.nonsing_inv_mul M hdet, map_one,
      ← ContinuousLinearMap.one_def]

private lemma toEuclideanCLM_inverse_eq {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ) :
    (Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℝ) M).inverse =
      Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℝ) M⁻¹ := by
  by_cases hM : IsUnit M
  · exact toEuclideanCLM_inverse_eq_of_isUnit hM
  · have hnot : ¬ (Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℝ) M).IsInvertible := by
      rintro ⟨e, he⟩
      let L : Matrix (Fin D) (Fin D) ℝ :=
        (Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℝ)).symm (e.symm : _ →L[ℝ] _)
      have hML : M * L = 1 := by
        apply (Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℝ)).injective
        rw [map_mul, map_one]
        change Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℝ) M *
            Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℝ) L = 1
        rw [StarAlgEquiv.apply_symm_apply, ← he]
        ext x; simp [ContinuousLinearMap.mul_def]
      have hLM : L * M = 1 := by
        apply (Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℝ)).injective
        rw [map_mul, map_one]
        change Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℝ) L *
            Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℝ) M = 1
        rw [StarAlgEquiv.apply_symm_apply, ← he]
        ext x; simp [ContinuousLinearMap.mul_def]
      exact hM ⟨⟨M, L, hML, hLM⟩, rfl⟩
    rw [ContinuousLinearMap.inverse_of_not_isInvertible hnot,
      Matrix.nonsing_inv_apply_not_isUnit M ((mt (Matrix.isUnit_iff_isUnit_det M).mpr) hM),
      map_zero]

private noncomputable def systemMatrixLinearCLM {D n : ℕ}
    (B : Fin n → Matrix (Fin D) (Fin D) ℝ) :
    (Fin n → ℝ) →L[ℝ] Matrix (Fin D) (Fin D) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun δ ↦ ∑ i : Fin n, δ i • B i
      map_add' := fun δ₁ δ₂ ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c δ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }

@[simp]
private lemma systemMatrixLinearCLM_apply {D n : ℕ}
    (B : Fin n → Matrix (Fin D) (Fin D) ℝ) (δ : Fin n → ℝ) :
    systemMatrixLinearCLM B δ = ∑ i : Fin n, δ i • B i := rfl

private noncomputable def congMatrixCLM {D m : ℕ} (P : Matrix (Fin D) (Fin m) ℝ) :
    Matrix (Fin D) (Fin D) ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ Pᵀ * M * P
      map_add' := fun M N ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c M ↦ by
        simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }

@[simp]
private lemma congMatrixCLM_apply {D m : ℕ} (P : Matrix (Fin D) (Fin m) ℝ)
    (M : Matrix (Fin D) (Fin D) ℝ) :
    congMatrixCLM P M = Pᵀ * M * P := rfl

private noncomputable def systemOperatorCLM {D n : ℕ}
    (B : Fin n → Matrix (Fin D) (Fin D) ℝ) :
    (Fin n → ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D)) :=
  ((toEuclideanCLMEquiv D : Matrix (Fin D) (Fin D) ℝ →L[ℝ] _)).comp (systemMatrixLinearCLM B)

private noncomputable def postInvCLM {D m : ℕ} (P : Matrix (Fin D) (Fin m) ℝ) :
    (EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D)) →L[ℝ]
      Matrix (Fin m) (Fin m) ℝ :=
  (congMatrixCLM P).comp ((toEuclideanCLMEquiv D).symm : _ →L[ℝ] Matrix (Fin D) (Fin D) ℝ)

private lemma discretizedForwardMap_eq_post_inv {D n m : ℕ}
    (B₀ : Matrix (Fin D) (Fin D) ℝ) (B : Fin n → Matrix (Fin D) (Fin D) ℝ)
    (P : Matrix (Fin D) (Fin m) ℝ) (γ : Fin n → ℝ) :
    discretizedForwardMap B₀ B P γ =
      postInvCLM P
        (Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℝ) B₀ + systemOperatorCLM B γ).inverse := by
  have hsum : Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℝ) B₀ + systemOperatorCLM B γ =
      Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℝ) (discretizedSystemMatrix B₀ B γ) := by
    simp only [systemOperatorCLM, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, toEuclideanCLMEquiv_apply, systemMatrixLinearCLM_apply,
      ← map_add, discretizedSystemMatrix_def]
  rw [hsum, toEuclideanCLM_inverse_eq, postInvCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, toEuclideanCLMEquiv_symm_apply, StarAlgEquiv.symm_apply_apply,
    congMatrixCLM_apply, discretizedForwardMap_def]

/-- Fréchet derivative of `discretizedForwardMap B₀ B P` at `γ`:
`δ ↦ - ∑ i, δ i • (Pᵀ * (A γ)⁻¹ᵀ * B i * (A γ)⁻¹ * P)`. -/
noncomputable def discretizedForwardDeriv {D n m : ℕ} (B₀ : Matrix (Fin D) (Fin D) ℝ)
    (B : Fin n → Matrix (Fin D) (Fin D) ℝ) (P : Matrix (Fin D) (Fin m) ℝ)
    (γ : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun δ : Fin n → ℝ ↦ - ∑ i : Fin n, δ i •
          (Pᵀ * (discretizedSystemMatrix B₀ B γ)⁻¹ᵀ * B i *
            (discretizedSystemMatrix B₀ B γ)⁻¹ * P)
       map_add' := fun δ₁ δ₂ ↦ by
         simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, neg_add]
       map_smul' := fun c δ ↦ by
         simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul,
           smul_neg] } : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ)

theorem discretizedForwardDeriv_def {D n m : ℕ} (B₀ : Matrix (Fin D) (Fin D) ℝ)
    (B : Fin n → Matrix (Fin D) (Fin D) ℝ) (P : Matrix (Fin D) (Fin m) ℝ)
    (γ : Fin n → ℝ) :
    discretizedForwardDeriv B₀ B P γ =
      LinearMap.toContinuousLinearMap
        ({ toFun := fun δ : Fin n → ℝ ↦ - ∑ i : Fin n, δ i •
              (Pᵀ * (discretizedSystemMatrix B₀ B γ)⁻¹ᵀ * B i *
                (discretizedSystemMatrix B₀ B γ)⁻¹ * P)
           map_add' := fun δ₁ δ₂ ↦ by
             simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, neg_add]
           map_smul' := fun c δ ↦ by
             simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul,
               smul_neg] } : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ) := by rfl

/-- Evaluation formula for `discretizedForwardDeriv B₀ B P γ`. -/
@[simp, grind =]
theorem discretizedForwardDeriv_apply {D n m : ℕ} (B₀ : Matrix (Fin D) (Fin D) ℝ)
    (B : Fin n → Matrix (Fin D) (Fin D) ℝ) (P : Matrix (Fin D) (Fin m) ℝ)
    (γ δ : Fin n → ℝ) :
    discretizedForwardDeriv B₀ B P γ δ =
      - ∑ i : Fin n, δ i • (Pᵀ * (discretizedSystemMatrix B₀ B γ)⁻¹ᵀ * B i *
        (discretizedSystemMatrix B₀ B γ)⁻¹ * P) := by
  rw [discretizedForwardDeriv_def]; rfl

/-- **Smoothness of the discretized forward operator**: whenever
`discretizedSystemMatrix B₀ B γ` is positive definite on `posOrthant n`, `discretizedForwardMap` is
`C^∞` (`ContDiffOn ℝ ⊤`) on `posOrthant n`. -/
theorem discretizedForwardMap_contDiffOn {D n m : ℕ} (B₀ : Matrix (Fin D) (Fin D) ℝ)
    (B : Fin n → Matrix (Fin D) (Fin D) ℝ) (P : Matrix (Fin D) (Fin m) ℝ)
    (hpos : ∀ γ ∈ posOrthant n, (discretizedSystemMatrix B₀ B γ).PosDef) :
    ContDiffOn ℝ ⊤ (discretizedForwardMap B₀ B P) (posOrthant n) := by
  let f : (Fin n → ℝ) → (EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D)) :=
    fun γ ↦ Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℝ) B₀ + systemOperatorCLM B γ
  have hf_diff : ContDiffOn ℝ ⊤ f (posOrthant n) :=
    contDiffOn_const.add (systemOperatorCLM B).contDiff.contDiffOn
  have hinv : ∀ γ ∈ posOrthant n, (f γ).IsInvertible := fun γ hγ ↦ by
    have hsum : f γ =
        Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℝ) (discretizedSystemMatrix B₀ B γ) := by
      simp only [f, systemOperatorCLM, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, toEuclideanCLMEquiv_apply, systemMatrixLinearCLM_apply,
        ← map_add, discretizedSystemMatrix_def]
    rw [hsum]
    exact toEuclideanCLM_isInvertible_of_isUnit (hpos γ hγ).isUnit
  have hcomp : ContDiffOn ℝ ⊤ (fun γ ↦ postInvCLM P (f γ).inverse) (posOrthant n) :=
    (postInvCLM P).contDiff.comp_contDiffOn (hf_diff.clm_inverse hinv)
  exact hcomp.congr fun γ _ ↦ discretizedForwardMap_eq_post_inv B₀ B P γ

/-- **Exact Fréchet differentiability of the discretized forward operator**:
at any `γ` where `discretizedSystemMatrix B₀ B γ` is positive definite, `discretizedForwardMap` has
Fréchet derivative `discretizedForwardDeriv B₀ B P γ`. -/
theorem discretizedForwardMap_hasFDerivAt {D n m : ℕ} (B₀ : Matrix (Fin D) (Fin D) ℝ)
    (B : Fin n → Matrix (Fin D) (Fin D) ℝ) (P : Matrix (Fin D) (Fin m) ℝ)
    {γ : Fin n → ℝ} (hA : (discretizedSystemMatrix B₀ B γ).PosDef) :
    HasFDerivAt (discretizedForwardMap B₀ B P) (discretizedForwardDeriv B₀ B P γ) γ := by
  let f : (Fin n → ℝ) → (EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D)) :=
    fun γ' ↦ Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℝ) B₀ + systemOperatorCLM B γ'
  have hf_eq : f γ =
      Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℝ) (discretizedSystemMatrix B₀ B γ) := by
    simp only [f, systemOperatorCLM, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, toEuclideanCLMEquiv_apply, systemMatrixLinearCLM_apply,
      ← map_add, discretizedSystemMatrix_def]
  have hf_has : HasFDerivAt f (systemOperatorCLM B) γ :=
    ((hasFDerivAt_const _ γ).add (systemOperatorCLM B).hasFDerivAt).congr_fderiv (by simp)
  have hinv_γ : (f γ).IsInvertible := by
    rw [hf_eq]
    exact toEuclideanCLM_isInvertible_of_isUnit hA.isUnit
  have hinv_diff : DifferentiableAt ℝ (fun y ↦ (f y).inverse) γ :=
    hf_has.differentiableAt.clm_inverse_of_completeSpace hinv_γ
  have hcomp_has : HasFDerivAt (fun y ↦ postInvCLM P (f y).inverse)
      ((postInvCLM P).comp (fderiv ℝ (fun y ↦ (f y).inverse) γ)) γ :=
    (postInvCLM P).hasFDerivAt.comp γ hinv_diff.hasFDerivAt
  have hfun_eq : (fun y ↦ postInvCLM P (f y).inverse) = discretizedForwardMap B₀ B P := by
    funext y
    exact (discretizedForwardMap_eq_post_inv B₀ B P y).symm
  have hsymA : (discretizedSystemMatrix B₀ B γ).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hinvT : (discretizedSystemMatrix B₀ B γ)⁻¹ᵀ = (discretizedSystemMatrix B₀ B γ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hsymA.eq]
  have hderiv_eq : (postInvCLM P).comp (fderiv ℝ (fun y ↦ (f y).inverse) γ) =
      discretizedForwardDeriv B₀ B P γ := by
    ext1 δ
    rw [ContinuousLinearMap.comp_apply,
      hf_has.differentiableAt.fderiv_clm_inverse hinv_γ δ, hf_has.fderiv]
    have hinv_eq : (f γ).inverse =
        Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℝ) (discretizedSystemMatrix B₀ B γ)⁻¹ := by
      rw [hf_eq, toEuclideanCLM_inverse_eq]
    have hop_eq : (f γ).inverse.comp ((systemOperatorCLM B δ).comp (f γ).inverse) =
        Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℝ)
          ((discretizedSystemMatrix B₀ B γ)⁻¹ * (∑ i : Fin n, δ i • B i) *
            (discretizedSystemMatrix B₀ B γ)⁻¹) := by
      rw [hinv_eq]
      simp only [systemOperatorCLM, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, toEuclideanCLMEquiv_apply, systemMatrixLinearCLM_apply]
      rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, ← map_mul, ← map_mul,
        Matrix.mul_assoc]
    rw [hop_eq, map_neg, postInvCLM, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, toEuclideanCLMEquiv_symm_apply, StarAlgEquiv.symm_apply_apply,
      congMatrixCLM_apply, discretizedForwardDeriv_apply, hinvT]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [hfun_eq, hderiv_eq] at hcomp_has
  exact hcomp_has

/-- **Exact Fréchet derivative formula**:
`fderiv ℝ (discretizedForwardMap B₀ B P) γ δ = - ∑ i, δ i • (Pᵀ * A(γ)⁻¹ᵀ * B i * A(γ)⁻¹ * P)`. -/
theorem discretizedForwardMap_fderiv {D n m : ℕ} (B₀ : Matrix (Fin D) (Fin D) ℝ)
    (B : Fin n → Matrix (Fin D) (Fin D) ℝ) (P : Matrix (Fin D) (Fin m) ℝ)
    {γ : Fin n → ℝ} (hA : (discretizedSystemMatrix B₀ B γ).PosDef) (δ : Fin n → ℝ) :
    fderiv ℝ (discretizedForwardMap B₀ B P) γ δ =
      - ∑ i : Fin n, δ i • (Pᵀ * (discretizedSystemMatrix B₀ B γ)⁻¹ᵀ * B i *
        (discretizedSystemMatrix B₀ B γ)⁻¹ * P) := by
  rw [(discretizedForwardMap_hasFDerivAt B₀ B P hA).fderiv, discretizedForwardDeriv_apply]

/-- **Directional non-positivity of the Fréchet derivative**: for `γ ∈ posOrthant n` and `0 ≤ δ`,
`fderiv ℝ (discretizedForwardMap B₀ B P) γ δ ≤ 0`. -/
theorem discretizedForwardMap_fderiv_nonpos {D n m : ℕ} (B₀ : Matrix (Fin D) (Fin D) ℝ)
    (B : Fin n → Matrix (Fin D) (Fin D) ℝ) (P : Matrix (Fin D) (Fin m) ℝ)
    (hB_psd : ∀ i, (B i).PosSemidef)
    (hpos : ∀ γ ∈ posOrthant n, (discretizedSystemMatrix B₀ B γ).PosDef)
    {γ : Fin n → ℝ} (hγ : γ ∈ posOrthant n) {δ : Fin n → ℝ} (hδ : 0 ≤ δ) :
    fderiv ℝ (discretizedForwardMap B₀ B P) γ δ ≤ 0 := by
  have hA := hpos γ hγ
  rw [discretizedForwardMap_fderiv B₀ B P hA δ, Matrix.le_iff, zero_sub, neg_neg]
  refine Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_
  have hsymA : (discretizedSystemMatrix B₀ B γ).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hinvT : (discretizedSystemMatrix B₀ B γ)⁻¹ᵀ = (discretizedSystemMatrix B₀ B γ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hsymA.eq]
  have hterm : Pᵀ * (discretizedSystemMatrix B₀ B γ)⁻¹ᵀ * B i *
      (discretizedSystemMatrix B₀ B γ)⁻¹ * P =
      ((discretizedSystemMatrix B₀ B γ)⁻¹ * P)ᴴ * B i *
        ((discretizedSystemMatrix B₀ B γ)⁻¹ * P) := by
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hinvT,
      Matrix.mul_assoc]
  rw [hterm]
  exact ((hB_psd i).conjTranspose_mul_mul_same _).smul (hδ i)

/-- **Loewner antitonicity of the discretized forward operator**:
`discretizedForwardMap B₀ B P` is Loewner-antitone on `posOrthant n`. -/
theorem discretizedForwardMap_isLoewnerAntitoneOn {D n m : ℕ} (B₀ : Matrix (Fin D) (Fin D) ℝ)
    (B : Fin n → Matrix (Fin D) (Fin D) ℝ) (P : Matrix (Fin D) (Fin m) ℝ)
    (hB_psd : ∀ i, (B i).PosSemidef)
    (hpos : ∀ γ ∈ posOrthant n, (discretizedSystemMatrix B₀ B γ).PosDef) :
    IsLoewnerAntitoneOn (posOrthant n) (discretizedForwardMap B₀ B P) :=
  (isLoewnerAntitoneOn_iff_forall_fderiv_nonpos (isOpen_posOrthant n) (convex_posOrthant n)
    ((discretizedForwardMap_contDiffOn B₀ B P hpos).of_le le_top)
    (discretizedForwardMap_isSymmOn B₀ B P hpos)).mpr
    fun _ hγ _ hδ ↦ discretizedForwardMap_fderiv_nonpos B₀ B P hB_psd hpos hγ hδ

/-- **First-order Loewner convexity inequality**: for `γ, γ₀ ∈ posOrthant n`,
`fderiv ℝ (discretizedForwardMap B₀ B P) γ₀ (γ - γ₀) ≤ F(γ) - F(γ₀)`, proved directly from
`0 ≤ Wᴴ * A(γ) * W`. -/
theorem discretizedForwardMap_fderiv_le_sub {D n m : ℕ} (B₀ : Matrix (Fin D) (Fin D) ℝ)
    (B : Fin n → Matrix (Fin D) (Fin D) ℝ) (P : Matrix (Fin D) (Fin m) ℝ)
    (hpos : ∀ γ ∈ posOrthant n, (discretizedSystemMatrix B₀ B γ).PosDef)
    {γ γ₀ : Fin n → ℝ} (hγ : γ ∈ posOrthant n) (hγ₀ : γ₀ ∈ posOrthant n) :
    fderiv ℝ (discretizedForwardMap B₀ B P) γ₀ (γ - γ₀) ≤
      discretizedForwardMap B₀ B P γ - discretizedForwardMap B₀ B P γ₀ := by
  set A := discretizedSystemMatrix B₀ B γ
  set A₀ := discretizedSystemMatrix B₀ B γ₀
  have hA : A.PosDef := hpos γ hγ
  have hA₀ : A₀.PosDef := hpos γ₀ hγ₀
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hdetA₀ : IsUnit A₀.det := (Matrix.isUnit_iff_isUnit_det A₀).mp hA₀.isUnit
  have hsymA : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hsymA₀ : A₀.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA₀.isHermitian
  have hinvAT : A⁻¹ᵀ = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hsymA.eq]
  have hinvA₀T : A₀⁻¹ᵀ = A₀⁻¹ := by rw [Matrix.transpose_nonsing_inv, hsymA₀.eq]
  have hfderiv : fderiv ℝ (discretizedForwardMap B₀ B P) γ₀ (γ - γ₀) =
      -(Pᵀ * A₀⁻¹ * (A - A₀) * A₀⁻¹ * P) := by
    rw [discretizedForwardMap_fderiv B₀ B P hA₀ (γ - γ₀)]
    change - ∑ i : Fin n, (γ i - γ₀ i) • (Pᵀ * A₀⁻¹ᵀ * B i * A₀⁻¹ * P) =
      -(Pᵀ * A₀⁻¹ * (A - A₀) * A₀⁻¹ * P)
    rw [hinvA₀T, discretizedSystemMatrix_sub B₀ B γ γ₀]
    congr 1
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hdiff_id : (A⁻¹ - A₀⁻¹) * A * (A⁻¹ - A₀⁻¹) =
      (A⁻¹ - A₀⁻¹) - (-(A₀⁻¹ * (A - A₀) * A₀⁻¹)) := by
    have h1 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdetA
    have h2 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdetA
    have h3 : A₀⁻¹ * A₀ = 1 := Matrix.nonsing_inv_mul A₀ hdetA₀
    calc (A⁻¹ - A₀⁻¹) * A * (A⁻¹ - A₀⁻¹)
        = (A⁻¹ * A - A₀⁻¹ * A) * (A⁻¹ - A₀⁻¹) := by rw [Matrix.sub_mul]
      _ = (1 - A₀⁻¹ * A) * (A⁻¹ - A₀⁻¹) := by rw [h1]
      _ = (A⁻¹ - A₀⁻¹) - A₀⁻¹ * A * (A⁻¹ - A₀⁻¹) := by
          rw [Matrix.sub_mul, Matrix.one_mul]
      _ = (A⁻¹ - A₀⁻¹) - (A₀⁻¹ * (A * A⁻¹) - A₀⁻¹ * A * A₀⁻¹) := by
          rw [Matrix.mul_sub, Matrix.mul_assoc A₀⁻¹ A A⁻¹]
      _ = (A⁻¹ - A₀⁻¹) - (A₀⁻¹ - A₀⁻¹ * A * A₀⁻¹) := by rw [h2, Matrix.mul_one]
      _ = (A⁻¹ - A₀⁻¹) - (A₀⁻¹ * (A₀ * A₀⁻¹) - A₀⁻¹ * A * A₀⁻¹) := by
          rw [← Matrix.mul_assoc A₀⁻¹ A₀ A₀⁻¹, h3, Matrix.one_mul]
      _ = (A⁻¹ - A₀⁻¹) - (-(A₀⁻¹ * (A - A₀) * A₀⁻¹)) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, neg_sub]
  let W : Matrix (Fin D) (Fin m) ℝ := (A⁻¹ - A₀⁻¹) * P
  have hWT : Wᴴ = Pᵀ * (A⁻¹ - A₀⁻¹) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_sub, hinvAT, hinvA₀T]
  have hquad_eq : (discretizedForwardMap B₀ B P γ - discretizedForwardMap B₀ B P γ₀) -
      fderiv ℝ (discretizedForwardMap B₀ B P) γ₀ (γ - γ₀) = Wᴴ * A * W := by
    rw [hfderiv, discretizedForwardMap_def, discretizedForwardMap_def]
    change (Pᵀ * A⁻¹ * P - Pᵀ * A₀⁻¹ * P) - -(Pᵀ * A₀⁻¹ * (A - A₀) * A₀⁻¹ * P) = Wᴴ * A * W
    calc (Pᵀ * A⁻¹ * P - Pᵀ * A₀⁻¹ * P) - -(Pᵀ * A₀⁻¹ * (A - A₀) * A₀⁻¹ * P)
        = Pᵀ * ((A⁻¹ - A₀⁻¹) - -(A₀⁻¹ * (A - A₀) * A₀⁻¹)) * P := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul,
            Matrix.mul_assoc]
      _ = Pᵀ * ((A⁻¹ - A₀⁻¹) * A * (A⁻¹ - A₀⁻¹)) * P := by rw [← hdiff_id]
      _ = (Pᵀ * (A⁻¹ - A₀⁻¹)) * A * ((A⁻¹ - A₀⁻¹) * P) := by
          simp only [Matrix.mul_assoc]
      _ = Wᴴ * A * W := by rw [← hWT]
  rw [Matrix.le_iff, hquad_eq]
  exact hA.posSemidef.conjTranspose_mul_mul_same W

/-- **Loewner convexity of the discretized forward operator**:
`discretizedForwardMap B₀ B P` is Loewner-convex on `posOrthant n`. -/
theorem discretizedForwardMap_isLoewnerConvexOn {D n m : ℕ} (B₀ : Matrix (Fin D) (Fin D) ℝ)
    (B : Fin n → Matrix (Fin D) (Fin D) ℝ) (P : Matrix (Fin D) (Fin m) ℝ)
    (hpos : ∀ γ ∈ posOrthant n, (discretizedSystemMatrix B₀ B γ).PosDef) :
    IsLoewnerConvexOn (posOrthant n) (discretizedForwardMap B₀ B P) :=
  (isLoewnerConvexOn_iff_forall_fderiv_le (isOpen_posOrthant n) (convex_posOrthant n)
    ((discretizedForwardMap_contDiffOn B₀ B P hpos).of_le le_top)
    (discretizedForwardMap_isSymmOn B₀ B P hpos)).mpr
    fun _ hγ₀ _ hγ ↦ discretizedForwardMap_fderiv_le_sub B₀ B P hpos hγ hγ₀

end DiscretizedCalculus

/-! ### Schur-Complement Equivalence and Semidefinite Programming Reformulation -/

section SemidefiniteReformulation

/-- Block Robin matrix `B_j = diag(B_j, 0) : Matrix (Fin D ⊕ Fin m) (Fin D ⊕ Fin m) ℝ`. -/
def blockRobinMatrix {D m : ℕ} (B_j : Matrix (Fin D) (Fin D) ℝ) :
    Matrix (Fin D ⊕ Fin m) (Fin D ⊕ Fin m) ℝ :=
  Matrix.fromBlocks B_j 0 0 0

theorem blockRobinMatrix_def {D m : ℕ} (B_j : Matrix (Fin D) (Fin D) ℝ) :
    blockRobinMatrix (m := m) B_j = Matrix.fromBlocks B_j 0 0 0 := by rfl

/-- Symmetry of `blockRobinMatrix B_j` whenever `B_j` is symmetric. -/
theorem blockRobinMatrix_isSymm {D m : ℕ} {B_j : Matrix (Fin D) (Fin D) ℝ} (hB : B_j.IsSymm) :
    (blockRobinMatrix (m := m) B_j).IsSymm := by
  simp only [blockRobinMatrix_def, Matrix.IsSymm, Matrix.fromBlocks_transpose, hB.eq,
    Matrix.transpose_zero]

/-- Block data matrix `Y = [B₀ P; Pᵀ Yhat] : Matrix (Fin D ⊕ Fin m) (Fin D ⊕ Fin m) ℝ`. -/
def blockDataMatrix {D m : ℕ} (B₀ : Matrix (Fin D) (Fin D) ℝ)
    (P : Matrix (Fin D) (Fin m) ℝ) (Yhat : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin D ⊕ Fin m) (Fin D ⊕ Fin m) ℝ :=
  Matrix.fromBlocks B₀ P Pᵀ Yhat

theorem blockDataMatrix_def {D m : ℕ} (B₀ : Matrix (Fin D) (Fin D) ℝ)
    (P : Matrix (Fin D) (Fin m) ℝ) (Yhat : Matrix (Fin m) (Fin m) ℝ) :
    blockDataMatrix B₀ P Yhat = Matrix.fromBlocks B₀ P Pᵀ Yhat := by rfl

/-- Symmetry of `blockDataMatrix B₀ P Yhat` whenever `B₀` and `Yhat` are symmetric. -/
theorem blockDataMatrix_isSymm {D m : ℕ} {B₀ : Matrix (Fin D) (Fin D) ℝ}
    (P : Matrix (Fin D) (Fin m) ℝ) {Yhat : Matrix (Fin m) (Fin m) ℝ}
    (hB₀ : B₀.IsSymm) (hYhat : Yhat.IsSymm) :
    (blockDataMatrix B₀ P Yhat).IsSymm := by
  rw [blockDataMatrix_def, Matrix.IsSymm, Matrix.fromBlocks_transpose, hB₀.eq, hYhat.eq,
    Matrix.transpose_transpose]

private lemma sum_smul_blockRobinMatrix {D n m : ℕ} (B : Fin n → Matrix (Fin D) (Fin D) ℝ)
    (γ : Fin n → ℝ) :
    ∑ j : Fin n, γ j • blockRobinMatrix (m := m) (B j) =
      Matrix.fromBlocks (∑ j : Fin n, γ j • B j) 0 0 0 := by
  have hterm : ∀ j : Fin n, γ j • blockRobinMatrix (m := m) (B j) =
      Matrix.fromBlocks (γ j • B j) 0 0 0 := fun j ↦ by
    simp only [blockRobinMatrix_def, Matrix.fromBlocks_smul, smul_zero]
  simp_rw [hterm]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj, ih, Matrix.fromBlocks_add, add_zero]

/-- **Schur-complement Loewner equivalence**: whenever `discretizedSystemMatrix B₀ B γ` is positive
definite, `discretizedForwardMap B₀ B P γ ≤ Yhat` holds if and only if
`0 ≤ (∑ j, γ j • blockRobinMatrix (B j)) + blockDataMatrix B₀ P Yhat`. -/
theorem discretizedForwardMap_le_iff_block_posSemidef {D n m : ℕ}
    (B₀ : Matrix (Fin D) (Fin D) ℝ) (B : Fin n → Matrix (Fin D) (Fin D) ℝ)
    (P : Matrix (Fin D) (Fin m) ℝ) (Yhat : Matrix (Fin m) (Fin m) ℝ)
    {γ : Fin n → ℝ} (hA : (discretizedSystemMatrix B₀ B γ).PosDef) :
    discretizedForwardMap B₀ B P γ ≤ Yhat ↔
      0 ≤ (∑ j : Fin n, γ j • blockRobinMatrix (m := m) (B j)) + blockDataMatrix B₀ P Yhat := by
  have hblock : (∑ j : Fin n, γ j • blockRobinMatrix (m := m) (B j)) + blockDataMatrix B₀ P Yhat =
      Matrix.fromBlocks (discretizedSystemMatrix B₀ B γ) P Pᴴ Yhat := by
    rw [sum_smul_blockRobinMatrix, blockDataMatrix_def, Matrix.fromBlocks_add, zero_add, zero_add,
      zero_add, add_comm (∑ j : Fin n, γ j • B j) B₀, ← discretizedSystemMatrix_def,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hblock, Matrix.nonneg_iff_posSemidef, Matrix.le_iff, discretizedForwardMap_def,
    ← Matrix.conjTranspose_eq_transpose_of_trivial P]
  let _ : Invertible (discretizedSystemMatrix B₀ B γ) := hA.isUnit.invertible
  exact (Matrix.PosDef.fromBlocks₁₁ P Yhat hA).symm

/-- **Linear SDP feasible-set equivalence**: for `0 < a` and positive-definite system matrices on
`posOrthant n`, the nonlinear Loewner feasible set
`{γ ∈ box n a b | discretizedForwardMap B₀ B P γ ≤ Yhat}` equals the linear matrix inequality
feasible set `{γ ∈ box n a b | -(blockDataMatrix B₀ P Yhat) ≤ ∑ j, γ j • blockRobinMatrix (B j)}`.
-/
theorem discretized_semidefinite_feasible_eq {D n m : ℕ} {a b : ℝ} (ha : 0 < a)
    (B₀ : Matrix (Fin D) (Fin D) ℝ) (B : Fin n → Matrix (Fin D) (Fin D) ℝ)
    (P : Matrix (Fin D) (Fin m) ℝ) (Yhat : Matrix (Fin m) (Fin m) ℝ)
    (hpos : ∀ γ ∈ posOrthant n, (discretizedSystemMatrix B₀ B γ).PosDef) :
    {γ ∈ box n a b | discretizedForwardMap B₀ B P γ ≤ Yhat} =
      {γ ∈ box n a b | -(blockDataMatrix B₀ P Yhat) ≤
        ∑ j : Fin n, γ j • blockRobinMatrix (m := m) (B j)} := by
  refine Set.ext fun γ ↦ and_congr_right fun hγ ↦ ?_
  rw [discretizedForwardMap_le_iff_block_posSemidef B₀ B P Yhat
    (hpos γ (box_subset_posOrthant ha hγ)), neg_le_iff_add_nonneg', add_comm]

/-- **Discretized uniqueness and Lipschitz stability criterion**: under the `C = 1` finite-grid
test, the derivative is injective with uniform lower bound and `discretizedForwardMap` is injective
on `box n a b` with inverse Lipschitz constant `λ = uniqStabilityConst`. -/
theorem discretized_uniqshunt {D n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {a b : ℝ} (ha : 0 < a)
    (B₀ : Matrix (Fin D) (Fin D) ℝ) (B : Fin n → Matrix (Fin D) (Fin D) ℝ)
    (P : Matrix (Fin D) (Fin m) ℝ) (hB_psd : ∀ i, (B i).PosSemidef)
    (hpos : ∀ γ ∈ posOrthant n, (discretizedSystemMatrix B₀ B γ).PosDef)
    (hgrid : ∀ j : Fin n, ∀ k ∈ Finset.Icc 2 (uniqStepBound a b),
      ¬ (fderiv ℝ (discretizedForwardMap B₀ B P) (evalPoint n a 1 j k)
        (testDir n a b 1 j) ≤ 0)) :
    let lam := uniqStabilityConst (by omega) (by omega)
      (discretizedForwardMap_isSymmOn B₀ B P hpos) a b ha
    0 < lam ∧
      (∀ x ∈ box n a b, Function.Injective (fderiv ℝ (discretizedForwardMap B₀ B P) x) ∧
        ∀ d : Fin n → ℝ, lam * ‖d‖ ≤ ‖fderiv ℝ (discretizedForwardMap B₀ B P) x d‖) ∧
      Set.InjOn (discretizedForwardMap B₀ B P) (box n a b) ∧
      (∀ x₁ ∈ box n a b, ∀ x₂ ∈ box n a b,
        lam * ‖x₁ - x₂‖ ≤ ‖discretizedForwardMap B₀ B P x₁ - discretizedForwardMap B₀ B P x₂‖) :=
  uniqshunt2 hn hm ha
    ((discretizedForwardMap_contDiffOn B₀ B P hpos).of_le le_top)
    (discretizedForwardMap_isSymmOn B₀ B P hpos)
    (discretizedForwardMap_isLoewnerAntitoneOn B₀ B P hB_psd hpos)
    (discretizedForwardMap_isLoewnerConvexOn B₀ B P hpos)
    hgrid

/-- **Noiseless discretized linear SDP reconstruction**: under the `C = n - 1` finite-grid test,
every `γhat ∈ box n a b` is the unique minimizer of `∑ i, γ i` over the linear SDP feasible set
`{γ ∈ box n a b | -(blockDataMatrix B₀ P (F γhat)) ≤ ∑ j, γ j • blockRobinMatrix (B j)}`. -/
theorem discretized_mainsemidefishunt_a {D n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {a b : ℝ}
    (ha : 0 < a) (B₀ : Matrix (Fin D) (Fin D) ℝ) (B : Fin n → Matrix (Fin D) (Fin D) ℝ)
    (P : Matrix (Fin D) (Fin m) ℝ) (hB_psd : ∀ i, (B i).PosSemidef)
    (hpos : ∀ γ ∈ posOrthant n, (discretizedSystemMatrix B₀ B γ).PosDef)
    (hgrid : ∀ j : Fin n, ∀ k ∈ Finset.Icc 2 (convexStepBound n a b),
      ¬ (fderiv ℝ (discretizedForwardMap B₀ B P) (evalPoint n a ((n : ℝ) - 1) j k)
        (testDir n a b ((n : ℝ) - 1) j) ≤ 0))
    {γhat : Fin n → ℝ} (hγhat : γhat ∈ box n a b) :
    let Yhat := discretizedForwardMap B₀ B P γhat
    let S := {γ ∈ box n a b |
      -(blockDataMatrix B₀ P Yhat) ≤ ∑ j : Fin n, γ j • blockRobinMatrix (m := m) (B j)}
    IsMinOn (fun γ : Fin n → ℝ ↦ ∑ i, γ i) S γhat ∧
      ∀ γ ∈ S, IsMinOn (fun γ' : Fin n → ℝ ↦ ∑ i, γ' i) S γ → γ = γhat := by
  intro Yhat S
  have hS : {γ ∈ box n a b | discretizedForwardMap B₀ B P γ ≤ Yhat} = S :=
    discretized_semidefinite_feasible_eq ha B₀ B P Yhat hpos
  rw [← hS]
  exact mainsemidefishunt_a hn hm ha
    ((discretizedForwardMap_contDiffOn B₀ B P hpos).of_le le_top)
    (discretizedForwardMap_isSymmOn B₀ B P hpos)
    (discretizedForwardMap_isLoewnerAntitoneOn B₀ B P hB_psd hpos)
    (discretizedForwardMap_isLoewnerConvexOn B₀ B P hpos)
    hgrid hγhat

/-- **Noisy discretized linear SDP reconstruction**: for symmetric `Yδ` with `‖F γhat - Yδ‖ ≤ δ`,
the linear SDP feasible set
`{γ ∈ box n a b | -(blockDataMatrix B₀ P (Yδ + δ • 1)) ≤ ∑ j, γ j • blockRobinMatrix (B j)}`
attains a minimizer of `∑ i, γ i`, and every minimizer `γδ` satisfies
`‖γhat - γδ‖ ≤ 2 * δ * (n - 1) / λ`. -/
theorem discretized_mainsemidefishunt_b {D n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {a b : ℝ}
    (ha : 0 < a) (B₀ : Matrix (Fin D) (Fin D) ℝ) (B : Fin n → Matrix (Fin D) (Fin D) ℝ)
    (P : Matrix (Fin D) (Fin m) ℝ) (hB_psd : ∀ i, (B i).PosSemidef)
    (hpos : ∀ γ ∈ posOrthant n, (discretizedSystemMatrix B₀ B γ).PosDef)
    (hgrid : ∀ j : Fin n, ∀ k ∈ Finset.Icc 2 (convexStepBound n a b),
      ¬ (fderiv ℝ (discretizedForwardMap B₀ B P) (evalPoint n a ((n : ℝ) - 1) j k)
        (testDir n a b ((n : ℝ) - 1) j) ≤ 0))
    {γhat : Fin n → ℝ} (hγhat : γhat ∈ box n a b) {δ : ℝ}
    {Yδ : Matrix (Fin m) (Fin m) ℝ} (hYδ_symm : Yδ.IsSymm)
    (hnoise : ‖discretizedForwardMap B₀ B P γhat - Yδ‖ ≤ δ) :
    let Yupper := Yδ + δ • (1 : Matrix (Fin m) (Fin m) ℝ)
    let S := {γ ∈ box n a b |
      -(blockDataMatrix B₀ P Yupper) ≤ ∑ j : Fin n, γ j • blockRobinMatrix (m := m) (B j)}
    let lam := convexStabilityConst hn (by omega)
      (discretizedForwardMap_isSymmOn B₀ B P hpos) a b ha
    (∃ γδ ∈ S, IsMinOn (fun γ : Fin n → ℝ ↦ ∑ i, γ i) S γδ) ∧
      ∀ γδ ∈ S, IsMinOn (fun γ : Fin n → ℝ ↦ ∑ i, γ i) S γδ →
        ‖γhat - γδ‖ ≤ 2 * δ * ((n : ℝ) - 1) / lam := by
  intro Yupper S lam
  have hS : {γ ∈ box n a b | discretizedForwardMap B₀ B P γ ≤ Yupper} = S :=
    discretized_semidefinite_feasible_eq ha B₀ B P Yupper hpos
  rw [← hS]
  exact mainsemidefishunt_b hn hm ha
    ((discretizedForwardMap_contDiffOn B₀ B P hpos).of_le le_top)
    (discretizedForwardMap_isSymmOn B₀ B P hpos)
    (discretizedForwardMap_isLoewnerAntitoneOn B₀ B P hB_psd hpos)
    (discretizedForwardMap_isLoewnerConvexOn B₀ B P hpos)
    hgrid hγhat hYδ_symm hnoise

/-- **Combined discretized convex SDP reformulation and stability theorem**: under the `C = n - 1`
finite-grid test, `discretizedForwardMap` enjoys derivative injectivity, box injectivity, inverse
Lipschitz stability, exact noiseless recovery via the linear SDP, and explicit noisy recovery bounds
via the linear SDP. -/
theorem discretized_mainsemidefishunt {D n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {a b : ℝ}
    (ha : 0 < a) (B₀ : Matrix (Fin D) (Fin D) ℝ) (B : Fin n → Matrix (Fin D) (Fin D) ℝ)
    (P : Matrix (Fin D) (Fin m) ℝ) (hB_psd : ∀ i, (B i).PosSemidef)
    (hpos : ∀ γ ∈ posOrthant n, (discretizedSystemMatrix B₀ B γ).PosDef)
    (hgrid : ∀ j : Fin n, ∀ k ∈ Finset.Icc 2 (convexStepBound n a b),
      ¬ (fderiv ℝ (discretizedForwardMap B₀ B P) (evalPoint n a ((n : ℝ) - 1) j k)
        (testDir n a b ((n : ℝ) - 1) j) ≤ 0)) :
    let lam := convexStabilityConst hn (by omega)
      (discretizedForwardMap_isSymmOn B₀ B P hpos) a b ha
    (0 < lam ∧
      (∀ x ∈ box n a b, Function.Injective (fderiv ℝ (discretizedForwardMap B₀ B P) x) ∧
        ∀ d : Fin n → ℝ, lam * ‖d‖ ≤ ‖fderiv ℝ (discretizedForwardMap B₀ B P) x d‖) ∧
      Set.InjOn (discretizedForwardMap B₀ B P) (box n a b) ∧
      (∀ x₁ ∈ box n a b, ∀ x₂ ∈ box n a b,
        lam * ‖x₁ - x₂‖ ≤ ‖discretizedForwardMap B₀ B P x₁ - discretizedForwardMap B₀ B P x₂‖)) ∧
    (∀ γhat ∈ box n a b,
      let Yhat := discretizedForwardMap B₀ B P γhat
      let S := {γ ∈ box n a b |
        -(blockDataMatrix B₀ P Yhat) ≤ ∑ j : Fin n, γ j • blockRobinMatrix (m := m) (B j)}
      IsMinOn (fun γ : Fin n → ℝ ↦ ∑ i, γ i) S γhat ∧
        ∀ γ ∈ S, IsMinOn (fun γ' : Fin n → ℝ ↦ ∑ i, γ' i) S γ → γ = γhat) ∧
    (∀ γhat ∈ box n a b, ∀ {δ : ℝ} {Yδ : Matrix (Fin m) (Fin m) ℝ}, Yδ.IsSymm →
      ‖discretizedForwardMap B₀ B P γhat - Yδ‖ ≤ δ →
      let Yupper := Yδ + δ • (1 : Matrix (Fin m) (Fin m) ℝ)
      let S := {γ ∈ box n a b |
        -(blockDataMatrix B₀ P Yupper) ≤ ∑ j : Fin n, γ j • blockRobinMatrix (m := m) (B j)}
      (∃ γδ ∈ S, IsMinOn (fun γ : Fin n → ℝ ↦ ∑ i, γ i) S γδ) ∧
        ∀ γδ ∈ S, IsMinOn (fun γ : Fin n → ℝ ↦ ∑ i, γ i) S γδ →
          ‖γhat - γδ‖ ≤ 2 * δ * ((n : ℝ) - 1) / lam) := by
  refine ⟨?_, fun γhat hγhat ↦ ?_, fun γhat hγhat δ Yδ hYδ hnoise ↦ ?_⟩
  · exact convex_criterion_uniqshunt2 hn hm ha
      ((discretizedForwardMap_contDiffOn B₀ B P hpos).of_le le_top)
      (discretizedForwardMap_isSymmOn B₀ B P hpos)
      (discretizedForwardMap_isLoewnerAntitoneOn B₀ B P hB_psd hpos)
      (discretizedForwardMap_isLoewnerConvexOn B₀ B P hpos)
      hgrid
  · exact discretized_mainsemidefishunt_a hn hm ha B₀ B P hB_psd hpos hgrid hγhat
  · exact discretized_mainsemidefishunt_b hn hm ha B₀ B P hB_psd hpos hgrid hγhat hYδ hnoise

end SemidefiniteReformulation

end Papers.arxiv_2411_00482

