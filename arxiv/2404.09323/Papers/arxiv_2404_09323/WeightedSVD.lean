module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuejian Li, John R. Singler, Xiaoming He,
   "Incremental data compression for PDE-constrained optimization with a data assimilation
   application", arXiv:2404.09323, https://arxiv.org/abs/2404.09323. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2404_09323.HilbertSchmidtSVD

import Mathlib.Algebra.Order.Star.Real

/-!
# Weighted Euclidean Spaces, Gram Isometry, Core M-Weighted SVD, and Unsquared Counterexamples

Formalization of the weighted inner-product space `ℝ^m_M`, Gram isometry, core `M`-weighted
singular value decomposition (`WSVD`) from Section 2.1 of Xuejian Li, John R. Singler, and
Xiaoming He, "Incremental data compression for PDE-constrained optimization with a data assimilation
application" (`arXiv:2404.09323`), together with explicit finite-dimensional counterexamples for the
unsquared inequalities in `\label{PODproblem}`, `\label{H1}`, and `\label{H2}`.

## Main declarations

* `Papers.arxiv_2404_09323.WeightedEuclidean`: `M`-weighted Euclidean Hilbert space `ℝ^m_M`.
* `Papers.arxiv_2404_09323.weightedMatrixOp`, `adjoint_weightedMatrixOp_apply`,
  `weightedMatrixOp_eq_podOperator`, `sq_hilbertSchmidtNorm_weightedMatrixOp`,
  `sq_hilbertSchmidtNorm_weightedMatrixOp_eq_trace`: bounded matrix operators into `ℝ^m_M`.
* `Papers.arxiv_2404_09323.gramMatrix`, `posDef_gramMatrix`, `gramIsometry`: Gram matrix and
  isometry between `WeightedEuclidean (gramMatrix φ) _` and `Submodule.span ℝ (Set.range φ)`.
* `Papers.arxiv_2404_09323.IsCoreWeightedSVD`, `isCoreWeightedSVD_def`, `isCoreWeightedSVD_iff`,
  `exists_isCoreWeightedSVD`, `IsCoreWeightedSVD.orthonormal_cols_V`,
  `IsCoreWeightedSVD.hilbertSchmidtNorm_sq_eq`, `IsCoreWeightedSVD.singularValues_eq`,
  `IsCoreWeightedSVD.rank_eq`, `IsCoreWeightedSVD.proj_eq`: core `M`-weighted SVD API.
* `Papers.arxiv_2404_09323.exists_isCoreWeightedSVD_finTwo_witness`,
  `Papers.arxiv_2404_09323.counterexample_unsquared_pod_H1_H2`: concrete non-identity `2 × 2`
  weighted SVD witness and counterexample refuting the unsquared `\label{PODproblem}`,
  `\label{H1}`, and `\label{H2}` inequalities.

## Source correspondence

Section 2.1 ("POD and Hilbert-Schmidt operators") of `sn-article.tex`
(`WSVD`, Gram matrix identification, and `\label{PODproblem}`, `\label{H1}`, `\label{H2}`).

## Formalization notes

* `\label{PODproblem}` and `\label{H1}` print unsquared `‖u_j - P_r u_j‖` / `‖U - K‖_HS` norms,
  and `\label{H2}` prints the unsquared middle term `‖U - U_r‖_HS` alongside squared
  `∑ ‖u_j - P_r u_j‖^2` and `∑_{j ≥ r+1} σ_j^2`. Counterexample `counterexample_unsquared_pod_H1_H2`
  exhibits a 4-snapshot family in `EuclideanSpace ℝ (Fin 2)` where optimal rank-1 `X₁ = span{(1,0)}`
  satisfies `∑ ‖u_j - P₁ u_j‖ = 3 > 2` against `K = span{(0,1)}` and
  `‖U - P₁ U‖_HS = √3 ≠ 3 = ∑ ‖u_j - P₁ u_j‖ = ∑ ‖u_j - P₁ u_j‖^2 = ∑_{i ≥ 1} σ_i^2`.
-/

@[expose] public section

open scoped InnerProductSpace ENNReal Matrix

namespace Papers.arxiv_2404_09323

section WeightedSpace

/-- The `M`-weighted Euclidean space `ℝ^m_M` induced by `M.PosDef`, with inner product
`⟪x, y⟫_ℝ = x.toVec ⬝ᵥ M *ᵥ y.toVec`. -/
structure WeightedEuclidean {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (hM : M.PosDef) : Type where
  /-- Construct an element of the `M`-weighted Euclidean space from a coordinate vector. -/
  ofVec ::
  /-- The underlying coordinate vector in `Fin m → ℝ`. -/
  toVec : Fin m → ℝ

namespace WeightedEuclidean

section Instances
variable {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} {hM : M.PosDef}

@[ext] theorem ext {x y : WeightedEuclidean M hM} (h : x.toVec = y.toVec) : x = y := by
  cases x; cases y; cases h; rfl

instance : Zero (WeightedEuclidean M hM) := ⟨⟨0⟩⟩
instance : Add (WeightedEuclidean M hM) := ⟨fun x y ↦ ⟨x.toVec + y.toVec⟩⟩
instance : Neg (WeightedEuclidean M hM) := ⟨fun x ↦ ⟨-x.toVec⟩⟩
instance : Sub (WeightedEuclidean M hM) := ⟨fun x y ↦ ⟨x.toVec - y.toVec⟩⟩
instance : SMul ℕ (WeightedEuclidean M hM) := ⟨fun n x ↦ ⟨n • x.toVec⟩⟩
instance : SMul ℤ (WeightedEuclidean M hM) := ⟨fun n x ↦ ⟨n • x.toVec⟩⟩
instance : SMul ℝ (WeightedEuclidean M hM) := ⟨fun c x ↦ ⟨c • x.toVec⟩⟩

instance instAddCommGroup : AddCommGroup (WeightedEuclidean M hM) :=
  Function.Injective.addCommGroup toVec (fun _ _ h ↦ ext h) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instModuleReal : Module ℝ (WeightedEuclidean M hM) :=
  Function.Injective.module ℝ ⟨⟨toVec, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ h ↦ ext h) fun _ _ ↦ rfl

/-- Coordinatewise `ℝ`-linear equivalence `WeightedEuclidean M hM ≃ₗ[ℝ] (Fin m → ℝ)`. -/
def toLinearEquiv (M : Matrix (Fin m) (Fin m) ℝ) (hM : M.PosDef) :
    WeightedEuclidean M hM ≃ₗ[ℝ] (Fin m → ℝ) where
  toFun := toVec; invFun := ofVec; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp] theorem toVec_ofVec (v : Fin m → ℝ) : (ofVec v : WeightedEuclidean M hM).toVec = v := rfl
@[simp] theorem ofVec_toVec (x : WeightedEuclidean M hM) : ofVec x.toVec = x := rfl
@[simp] theorem toVec_zero : (0 : WeightedEuclidean M hM).toVec = 0 := rfl
@[simp] theorem toVec_add (x y : WeightedEuclidean M hM) : (x + y).toVec = x.toVec + y.toVec := rfl
@[simp] theorem toVec_neg (x : WeightedEuclidean M hM) : (-x).toVec = -x.toVec := rfl
@[simp] theorem toVec_sub (x y : WeightedEuclidean M hM) : (x - y).toVec = x.toVec - y.toVec := rfl
@[simp] theorem toVec_smul (c : ℝ) (x : WeightedEuclidean M hM) :
    (c • x).toVec = c • x.toVec := rfl

private theorem toVec_sum {ι : Type*} (s : Finset ι) (f : ι → WeightedEuclidean M hM)
    (i : Fin m) : (∑ j ∈ s, f j).toVec i = ∑ j ∈ s, (f j).toVec i := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert _ _ ha ih => simp [ha, ih]

/-- Pre-inner-product core structure on `WeightedEuclidean M hM` defined by `xᵀ M y`. -/
@[instance_reducible]
noncomputable def innerCore (M : Matrix (Fin m) (Fin m) ℝ) (hM : M.PosDef) :
    InnerProductSpace.Core ℝ (WeightedEuclidean M hM) where
  inner x y := x.toVec ⬝ᵥ M *ᵥ y.toVec
  conj_inner_symm x y := by
    simp only [starRingEnd_apply, star_trivial]
    calc y.toVec ⬝ᵥ M *ᵥ x.toVec = (x.toVec ᵥ* Mᵀ) ⬝ᵥ y.toVec := by
          rw [dotProduct_comm, Matrix.vecMul_transpose]
      _ = x.toVec ⬝ᵥ M *ᵥ y.toVec := by
          rw [hM.isHermitian.isSymm.eq, ← Matrix.dotProduct_mulVec]
  re_inner_nonneg x := by
    rw [RCLike.re_to_real]; simpa using hM.posSemidef.re_dotProduct_nonneg x.toVec
  definite x hx := by by_contra h; simpa [hx] using hM.re_dotProduct_pos (fun hv ↦ h (ext hv))
  add_left x y z := by change (x.toVec + y.toVec) ⬝ᵥ M *ᵥ z.toVec = _; rw [add_dotProduct]
  smul_left x y r := by change (r • x.toVec) ⬝ᵥ M *ᵥ y.toVec = _; simp [smul_dotProduct]

@[instance_reducible]
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (WeightedEuclidean M hM) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (WeightedEuclidean M hM) _ _ _ (innerCore M hM)

@[instance_reducible]
noncomputable instance instInnerProductSpace : InnerProductSpace ℝ (WeightedEuclidean M hM) where
  inner x y := x.toVec ⬝ᵥ M *ᵥ y.toVec
  norm_sq_eq_re_inner x := by
    change (√(RCLike.re (x.toVec ⬝ᵥ M *ᵥ x.toVec))) ^ 2 = RCLike.re (x.toVec ⬝ᵥ M *ᵥ x.toVec)
    rw [RCLike.re_to_real]; exact Real.sq_sqrt ((innerCore M hM).re_inner_nonneg x)
  conj_inner_symm := (innerCore M hM).conj_inner_symm
  add_left := (innerCore M hM).add_left
  smul_left := (innerCore M hM).smul_left
  norm_smul_le r x := by
    change √(RCLike.re ((r • x.toVec) ⬝ᵥ M *ᵥ (r • x.toVec))) ≤
      |r| * √(RCLike.re (x.toVec ⬝ᵥ M *ᵥ x.toVec))
    rw [RCLike.re_to_real, RCLike.re_to_real, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg r),
      Real.sqrt_sq_eq_abs]

instance instFiniteDimensional : FiniteDimensional ℝ (WeightedEuclidean M hM) :=
  (toLinearEquiv M hM).symm.finiteDimensional
instance instCompleteSpace : CompleteSpace (WeightedEuclidean M hM) :=
  FiniteDimensional.completeSpace ℝ (WeightedEuclidean M hM)

/-- The `M`-weighted inner product `⟪x, y⟫_ℝ = x.toVec ⬝ᵥ M *ᵥ y.toVec`. -/
theorem inner_def (x y : WeightedEuclidean M hM) : ⟪x, y⟫_ℝ = x.toVec ⬝ᵥ M *ᵥ y.toVec := rfl
/-- The squared `M`-weighted norm `‖x‖ ^ 2 = x.toVec ⬝ᵥ M *ᵥ x.toVec`. -/
theorem norm_sq_eq (x : WeightedEuclidean M hM) : ‖x‖ ^ 2 = x.toVec ⬝ᵥ M *ᵥ x.toVec := by
  rw [← real_inner_self_eq_norm_sq, inner_def]
/-- The `M`-weighted norm `‖x‖ = √(x.toVec ⬝ᵥ M *ᵥ x.toVec)`. -/
theorem norm_eq (x : WeightedEuclidean M hM) : ‖x‖ = √(x.toVec ⬝ᵥ M *ᵥ x.toVec) := by
  change √(RCLike.re (x.toVec ⬝ᵥ M *ᵥ x.toVec)) = _; rw [RCLike.re_to_real]
/-- The dimension of `WeightedEuclidean M hM` over `ℝ` is `m`. -/
theorem finrank_eq : Module.finrank ℝ (WeightedEuclidean M hM) = m := by
  rw [(toLinearEquiv M hM).finrank_eq, Module.finrank_fin_fun]

end Instances
end WeightedEuclidean

section WeightedMatrixOp
variable {m n : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef)

/-- Bounded linear operator `EuclideanSpace ℝ (Fin n) →L[ℝ] WeightedEuclidean M hM` induced by
`U : Matrix (Fin m) (Fin n) ℝ`. -/
noncomputable def weightedMatrixOp (U : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] WeightedEuclidean M hM :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WeightedEuclidean.ofVec (U *ᵥ z.ofLp)
      map_add' := fun _ _ ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun _ _ ↦ by ext i; simp [Matrix.mulVec_smul] }

theorem weightedMatrixOp_def (U : Matrix (Fin m) (Fin n) ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    weightedMatrixOp hM U z = WeightedEuclidean.ofVec (U *ᵥ z.ofLp) := rfl
@[simp, grind =] theorem weightedMatrixOp_apply (U : Matrix (Fin m) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    weightedMatrixOp hM U z = WeightedEuclidean.ofVec (U *ᵥ z.ofLp) := rfl

/-- Adjoint of `weightedMatrixOp hM U`: `U* x = Uᵀ M x`. -/
theorem adjoint_weightedMatrixOp_apply (U : Matrix (Fin m) (Fin n) ℝ)
    (x : WeightedEuclidean M hM) :
    (ContinuousLinearMap.adjoint (weightedMatrixOp hM U)) x =
      WithLp.toLp 2 (Uᵀ *ᵥ (M *ᵥ x.toVec)) := by
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, weightedMatrixOp_apply, WeightedEuclidean.inner_def,
    WeightedEuclidean.toVec_ofVec, EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp,
    star_trivial]
  have hMsym : x.toVec ᵥ* M = M *ᵥ x.toVec := by
    ext i; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, hM.isHermitian.isSymm.apply, mul_comm]
  calc x.toVec ⬝ᵥ M *ᵥ (U *ᵥ z.ofLp) = (M *ᵥ x.toVec) ⬝ᵥ (U *ᵥ z.ofLp) := by
        rw [Matrix.dotProduct_mulVec, hMsym]
    _ = (Uᵀ *ᵥ (M *ᵥ x.toVec)) ⬝ᵥ z.ofLp := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    _ = z.ofLp ⬝ᵥ (Uᵀ *ᵥ (M *ᵥ x.toVec)) := dotProduct_comm _ _

/-- `weightedMatrixOp hM U` coincides with the POD operator of the columns of `U`. -/
theorem weightedMatrixOp_eq_podOperator (U : Matrix (Fin m) (Fin n) ℝ) :
    weightedMatrixOp hM U =
      podOperator (fun j ↦ (WeightedEuclidean.ofVec (Uᵀ j) : WeightedEuclidean M hM)) := by
  ext z i; simp [weightedMatrixOp_apply, podOperator_apply, Matrix.mulVec, dotProduct,
    WeightedEuclidean.toVec_sum, mul_comm]

/-- `‖weightedMatrixOp hM U‖_HS ^ 2 = ∑ j, (Uᵀ j) ⬝ᵥ M *ᵥ (Uᵀ j)`. -/
theorem sq_hilbertSchmidtNorm_weightedMatrixOp (U : Matrix (Fin m) (Fin n) ℝ) :
    (weightedMatrixOp hM U).hilbertSchmidtNorm ^ 2 = ∑ j : Fin n, (Uᵀ j) ⬝ᵥ M *ᵥ (Uᵀ j) := by
  rw [weightedMatrixOp_eq_podOperator, sq_hilbertSchmidtNorm_podOperator]
  exact Finset.sum_congr rfl fun j _ ↦ WeightedEuclidean.norm_sq_eq _

/-- Trace formula: `‖weightedMatrixOp hM U‖_HS ^ 2 = trace (Uᵀ * M * U)`. -/
theorem sq_hilbertSchmidtNorm_weightedMatrixOp_eq_trace (U : Matrix (Fin m) (Fin n) ℝ) :
    (weightedMatrixOp hM U).hilbertSchmidtNorm ^ 2 = (Uᵀ * M * U).trace := by
  rw [sq_hilbertSchmidtNorm_weightedMatrixOp]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_assoc, Matrix.mul_apply,
    Matrix.transpose_apply, dotProduct, Matrix.mulVec]

end WeightedMatrixOp

section GramIsometry

/-- The Gram matrix `G_{ij} = ⟪φ i, φ j⟫_ℝ` of a finite family `φ : Fin m → X`. -/
def gramMatrix {m : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (φ : Fin m → X) : Matrix (Fin m) (Fin m) ℝ := Matrix.gram ℝ φ
theorem gramMatrix_def {m : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (φ : Fin m → X) : gramMatrix φ = Matrix.gram ℝ φ := rfl
@[simp, grind =] theorem gramMatrix_apply {m : ℕ} {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (φ : Fin m → X) (i j : Fin m) :
    gramMatrix φ i j = ⟪φ i, φ j⟫_ℝ := rfl

/-- The Gram matrix of a linearly independent family is positive definite. -/
theorem posDef_gramMatrix {m : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {φ : Fin m → X} (hφ : LinearIndependent ℝ φ) : (gramMatrix φ).PosDef :=
  Matrix.posDef_gram_of_linearIndependent hφ

/-- Canonical linear isometric equivalence between `WeightedEuclidean (gramMatrix φ) _` and
`Submodule.span ℝ (Set.range φ)` sending `ofVec c ↦ ∑ i, c i • φ i`. -/
noncomputable def gramIsometry {m : ℕ} {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {φ : Fin m → X} (hφ : LinearIndependent ℝ φ) :
    WeightedEuclidean (gramMatrix φ) (posDef_gramMatrix hφ) ≃ₗᵢ[ℝ]
      Submodule.span ℝ (Set.range φ) :=
  let b := Module.Basis.span hφ
  let e := (WeightedEuclidean.toLinearEquiv (gramMatrix φ) (posDef_gramMatrix hφ)).trans
    b.equivFun.symm
  e.isometryOfInner fun x y ↦ by
    have he_val (z : WeightedEuclidean (gramMatrix φ) (posDef_gramMatrix hφ)) :
        (e z : X) = ∑ i : Fin m, z.toVec i • φ i := by
      change (b.equivFun.symm z.toVec : X) = _
      rw [Module.Basis.equivFun_symm_apply]; simp [b, Module.Basis.span_apply]
    change ⟪(e x : X), (e y : X)⟫_ℝ = ⟪x, y⟫_ℝ
    rw [he_val x, he_val y, WeightedEuclidean.inner_def]
    change ⟪∑ i, x.toVec i • φ i, ∑ i, y.toVec i • φ i⟫_ℝ =
      x.toVec ⬝ᵥ Matrix.gram ℝ φ *ᵥ y.toVec
    simpa using (Matrix.star_dotProduct_gram_mulVec φ x.toVec y.toVec).symm

@[simp, grind =] theorem gramIsometry_apply {m : ℕ} {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {φ : Fin m → X} (hφ : LinearIndependent ℝ φ)
    (x : WeightedEuclidean (gramMatrix φ) (posDef_gramMatrix hφ)) :
    ((gramIsometry hφ x : Submodule.span ℝ (Set.range φ)) : X) =
      ∑ i : Fin m, x.toVec i • φ i := by
  change (((Module.Basis.span hφ).equivFun.symm x.toVec : Submodule.span ℝ (Set.range φ)) : X) = _
  rw [Module.Basis.equivFun_symm_apply]; simp [Module.Basis.span_apply]

end GramIsometry

section CoreWeightedSVD

/-- Core `M`-weighted singular value decomposition (`WSVD`):
`U = V * diagonal σ * Wᵀ` with `Vᵀ * M * V = 1`, `Wᵀ * W = 1`, `Antitone σ`, and `∀ i, 0 < σ i`. -/
def IsCoreWeightedSVD {m n s : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin m) (Fin s) ℝ)
    (σ : Fin s → ℝ) (W : Matrix (Fin n) (Fin s) ℝ) : Prop :=
  U = V * Matrix.diagonal σ * Wᵀ ∧ Vᵀ * M * V = 1 ∧ Wᵀ * W = 1 ∧ Antitone σ ∧ ∀ i : Fin s, 0 < σ i

theorem isCoreWeightedSVD_def {m n s : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin m) (Fin s) ℝ)
    (σ : Fin s → ℝ) (W : Matrix (Fin n) (Fin s) ℝ) :
    IsCoreWeightedSVD M U V σ W =
      (U = V * Matrix.diagonal σ * Wᵀ ∧ Vᵀ * M * V = 1 ∧ Wᵀ * W = 1 ∧
        Antitone σ ∧ ∀ i : Fin s, 0 < σ i) := rfl

@[simp, grind =] theorem isCoreWeightedSVD_iff {m n s : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin m) (Fin s) ℝ)
    (σ : Fin s → ℝ) (W : Matrix (Fin n) (Fin s) ℝ) :
    IsCoreWeightedSVD M U V σ W ↔
      U = V * Matrix.diagonal σ * Wᵀ ∧ Vᵀ * M * V = 1 ∧ Wᵀ * W = 1 ∧
        Antitone σ ∧ ∀ i : Fin s, 0 < σ i := Iff.rfl

/-- Unconditional existence of a core `M`-weighted SVD for any `U` and `M.PosDef`. -/
theorem exists_isCoreWeightedSVD {m n : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosDef) (U : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (s : ℕ) (V : Matrix (Fin m) (Fin s) ℝ) (σ : Fin s → ℝ) (W : Matrix (Fin n) (Fin s) ℝ),
      IsCoreWeightedSVD M U V σ W := by
  let T := weightedMatrixOp hM U; let A := T.toLinearMap
  let s := Module.finrank ℝ (LinearMap.range A)
  have hs : s ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := A.finrank_range_le
  let idx (k : Fin s) : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨k.1, k.2.trans_le hs⟩
  let V : Matrix (Fin m) (Fin s) ℝ := Matrix.of fun i k ↦ (A.leftSingularVector (idx k)).toVec i
  let σ : Fin s → ℝ := fun k ↦ A.singularValues k
  let W : Matrix (Fin n) (Fin s) ℝ := Matrix.of fun i k ↦ (A.rightSingularBasis (idx k)) i
  have hidx : ∀ k l, idx k = idx l ↔ k = l := fun k l ↦
    ⟨Fin.val_inj.mp ∘ congrArg Fin.val, congrArg idx⟩
  refine ⟨s, V, σ, W, ?_, ?_, ?_, fun _ _ hij ↦ A.singularValues_antitone hij,
    fun i ↦ A.singularValues_pos_iff_lt_finrank_range.mpr i.2⟩
  · ext i j
    have heval : T (EuclideanSpace.single j (1 : ℝ)) =
        ∑ k : Fin s, σ k • (W j k) • A.leftSingularVector (idx k) := by
      change A (EuclideanSpace.single j (1 : ℝ)) = _; rw [A.apply_eq_sum_singularValues_smul]
      let p : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) → Prop := fun k ↦ (k : ℕ) < s
      rw [← Finset.sum_subset (Finset.filter_subset p Finset.univ) fun k _ hk ↦ by
        rw [Finset.mem_filter, not_and, not_lt] at hk
        simp [A.singularValues_eq_zero_iff_le_finrank_range.mpr (hk (Finset.mem_univ k))]]
      refine (Finset.sum_bij (fun k _ ↦ idx k) (fun k _ ↦ by simp [idx])
        (fun _ _ _ _ hab ↦ (hidx _ _).mp hab)
        (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        fun k _ ↦ ?_).symm
      have hinner : ⟪A.rightSingularBasis (idx k), EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
          (A.rightSingularBasis (idx k)) j := by
        rw [EuclideanSpace.inner_single_right, one_mul]; simp
      simp only [σ, W, idx, hinner, Matrix.of_apply]; rfl
    have hlhs : (T (EuclideanSpace.single j (1 : ℝ))).toVec i = U i j := by
      simp [T, weightedMatrixOp_apply, EuclideanSpace.single]
    have hrhs : (∑ k : Fin s, σ k • W j k • A.leftSingularVector (idx k)).toVec i =
        (V * Matrix.diagonal σ * Wᵀ) i j := by
      rw [WeightedEuclidean.toVec_sum]
      simp only [WeightedEuclidean.toVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, reduceIte, V, Matrix.of_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    exact hlhs.symm.trans ((congrArg (fun x ↦ x.toVec i) heval).trans hrhs)
  · ext k l
    have hinner : ⟪A.leftSingularVector (idx k), A.leftSingularVector (idx l)⟫_ℝ =
        (Vᵀ * M * V) k l := by
      rw [WeightedEuclidean.inner_def, Matrix.mul_assoc]; simp only [V, Matrix.mul_apply,
        dotProduct, Matrix.mulVec, Matrix.transpose_apply, Matrix.of_apply]
    rw [← hinner, A.inner_leftSingularVector (idx k) (idx l), Matrix.one_apply]
    have hpos : A.singularValues (idx k).1 ≠ 0 :=
      (A.singularValues_pos_iff_lt_finrank_range.mpr k.2).ne'
    simp [hpos, hidx k l]
  · ext k l
    have hinner : ⟪A.rightSingularBasis (idx k), A.rightSingularBasis (idx l)⟫_ℝ =
        (Wᵀ * W) k l := by
      simp only [W, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [← hinner, A.rightSingularBasis.inner_eq_ite (idx k) (idx l), Matrix.one_apply]
    simp [hidx k l]

namespace IsCoreWeightedSVD
variable {m n s : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin m) (Fin n) ℝ}
  {V : Matrix (Fin m) (Fin s) ℝ} {σ : Fin s → ℝ} {W : Matrix (Fin n) (Fin s) ℝ}

private theorem utmu_eq (h : IsCoreWeightedSVD M U V σ W) :
    Uᵀ * M * U = W * Matrix.diagonal (fun i ↦ σ i ^ 2) * Wᵀ := by
  rw [h.1]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
  have hassoc : W * (Matrix.diagonal σ * Vᵀ) * M * (V * Matrix.diagonal σ * Wᵀ) =
      W * (Matrix.diagonal σ * ((Vᵀ * M * V) * Matrix.diagonal σ)) * Wᵀ := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, h.2.1, Matrix.one_mul, Matrix.diagonal_mul_diagonal]; simp_rw [sq]

/-- Columns of `V` are orthonormal in `WeightedEuclidean M hM`. -/
theorem orthonormal_cols_V (hM : M.PosDef) (h : IsCoreWeightedSVD M U V σ W) :
    Orthonormal ℝ (fun j : Fin s ↦
      (WeightedEuclidean.ofVec (Vᵀ j) : WeightedEuclidean M hM)) := by
  rw [orthonormal_iff_ite]; intro i j
  rw [WeightedEuclidean.inner_def, WeightedEuclidean.toVec_ofVec, WeightedEuclidean.toVec_ofVec]
  have hentry : (Vᵀ i) ⬝ᵥ M *ᵥ (Vᵀ j) = (Vᵀ * M * V) i j := by
    rw [Matrix.mul_assoc]; simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec,
      Matrix.transpose_apply]
  rw [hentry, h.2.1, Matrix.one_apply]

/-- Squared Hilbert–Schmidt norm of `weightedMatrixOp hM U` equals `∑ i, σ i ^ 2`. -/
theorem hilbertSchmidtNorm_sq_eq (hM : M.PosDef) (h : IsCoreWeightedSVD M U V σ W) :
    (weightedMatrixOp hM U).hilbertSchmidtNorm ^ 2 = ∑ i : Fin s, (σ i) ^ 2 := by
  rw [sq_hilbertSchmidtNorm_weightedMatrixOp_eq_trace, h.utmu_eq, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, h.2.2.1, Matrix.one_mul, Matrix.trace_diagonal]

/-- Singular values of `weightedMatrixOp hM U` equal `σ` on `Fin s` and `0` beyond `s`. -/
theorem singularValues_eq (hM : M.PosDef) (h : IsCoreWeightedSVD M U V σ W) (k : ℕ) :
    (weightedMatrixOp hM U).toLinearMap.singularValues k =
      if hk : k < s then σ ⟨k, hk⟩ else 0 := by
  classical
  let T := weightedMatrixOp hM U; let A := T.toLinearMap
  let w : Fin s → EuclideanSpace ℝ (Fin n) := fun i ↦ WithLp.toLp 2 (Wᵀ i)
  have hw : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]; intro i j
    have hi : ⟪w i, w j⟫_ℝ = (Wᵀ * W) i j := by
      simp only [w, PiLp.inner_apply, RCLike.inner_apply, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    rw [hi, h.2.2.1, Matrix.one_apply]
  have hsn : s ≤ n := by
    simpa [finrank_euclideanSpace_fin] using hw.linearIndependent.fintype_card_le_finrank
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ if hj : (j : ℕ) < s then w ⟨j, hj⟩ else 0
  let S : Set (Fin n) := {j : Fin n | (j : ℕ) < s}
  have hvS : Orthonormal ℝ (S.domRestrict v) := by
    rw [orthonormal_iff_ite]; intro a b
    have ha : (a.1 : ℕ) < s := a.2; have hb : (b.1 : ℕ) < s := b.2
    simpa [v, ha, hb, Subtype.ext_iff, Fin.ext_iff] using
      (orthonormal_iff_ite.mp hw) ⟨a.1, ha⟩ ⟨b.1, hb⟩
  obtain ⟨e, he⟩ := hvS.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have he_lt (i : Fin s) : e ⟨i.1, i.2.trans_le hsn⟩ = w i := by
    simpa [v, i.2] using he ⟨i.1, i.2.trans_le hsn⟩ i.2
  let μ : Fin n → ℝ := fun j ↦ if hj : (j : ℕ) < s then σ ⟨j, hj⟩ ^ 2 else 0
  have hμ : Antitone μ := fun a b hab ↦ by
    dsimp [μ]; split_ifs with hb ha ha
    exacts [pow_le_pow_left₀ (h.2.2.2.2 _).le (h.2.2.2.1 hab) 2,
      absurd (Nat.lt_of_le_of_lt hab hb) ha, sq_nonneg _, le_rfl]
  have heig (j : Fin n) : (LinearMap.adjoint A ∘ₗ A) (e j) = μ j • e j := by
    have hadj : (LinearMap.adjoint A ∘ₗ A) (e j) =
        WithLp.toLp 2 ((Uᵀ * M * U) *ᵥ (e j).ofLp) := by
      refine ext_inner_right ℝ fun z ↦ ?_; rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
      change ⟪T (e j), T z⟫_ℝ = ⟪WithLp.toLp 2 ((Uᵀ * M * U) *ᵥ (e j).ofLp), z⟫_ℝ
      rw [← ContinuousLinearMap.adjoint_inner_left T, adjoint_weightedMatrixOp_apply,
        weightedMatrixOp_apply, WeightedEuclidean.toVec_ofVec,
        EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        WithLp.ofLp_toLp, WithLp.ofLp_toLp, star_trivial, star_trivial,
        Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hadj, h.utmu_eq]
    have hWe (i : Fin s) : (Wᵀ *ᵥ (e j).ofLp) i = ⟪w i, e j⟫_ℝ := by
      simp only [w, PiLp.inner_apply, RCLike.inner_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply]; exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    by_cases hj : (j : ℕ) < s
    · have hwj : e j = w ⟨j, hj⟩ := by simpa using he_lt ⟨j, hj⟩
      have hW_e : Wᵀ *ᵥ (e j).ofLp = Pi.single ⟨j, hj⟩ (1 : ℝ) := by
        ext i; rw [hWe i, hwj, orthonormal_iff_ite.mp hw, Pi.single_apply]
      have hD : Matrix.diagonal (fun l ↦ σ l ^ 2) *ᵥ Pi.single ⟨j, hj⟩ (1 : ℝ) =
          σ ⟨j, hj⟩ ^ 2 • Pi.single ⟨j, hj⟩ 1 := by ext i; simp [Pi.single_apply]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hW_e, hD,
        Matrix.mulVec_smul]; ext r; simp [μ, hj, hwj, w, mul_comm]
    · have hzero : Wᵀ *ᵥ (e j).ofLp = 0 := by
        ext i; rw [hWe i, ← he_lt i]; exact e.inner_eq_zero fun hne ↦ hj (hne ▸ i.2)
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hzero,
        Matrix.mulVec_zero, Matrix.mulVec_zero]; simp [μ, hj]
  rcases lt_or_ge k n with hk | hk
  · have hsq := A.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ heig ⟨k, hk⟩
    have hrhs_nn : 0 ≤ (if hks : k < s then σ ⟨k, hks⟩ else 0) := by
      split_ifs; exacts [(h.2.2.2.2 _).le, le_rfl]
    exact (sq_eq_sq₀ (A.singularValues_nonneg k) hrhs_nn).mp (by simpa [μ] using hsq)
  · have hnk : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) ≤ k := by
      simpa [finrank_euclideanSpace_fin] using hk
    rw [A.singularValues_of_finrank_le hnk]; simp [not_lt.mpr (hsn.trans hk)]

/-- The rank of `weightedMatrixOp hM U` equals the core dimension `s`. -/
theorem rank_eq (hM : M.PosDef) (h : IsCoreWeightedSVD M U V σ W) :
    Module.finrank ℝ (LinearMap.range (weightedMatrixOp hM U).toLinearMap) = s := by
  have hsup : (weightedMatrixOp hM U).toLinearMap.singularValues.support = Finset.range s := by
    ext k; rw [Finsupp.mem_support_iff, h.singularValues_eq hM k]
    by_cases hk : k < s <;> simp [hk, fun hlt ↦ (h.2.2.2.2 ⟨k, hlt⟩).ne']
  have hrange := (weightedMatrixOp hM U).toLinearMap.support_singularValues
  rw [hsup] at hrange; simpa using congrArg Finset.card hrange.symm

/-- `V * (Vᵀ * M)` acts as orthogonal projection onto the column span of `V`. -/
theorem proj_eq (hM : M.PosDef) (h : IsCoreWeightedSVD M U V σ W) (x : WeightedEuclidean M hM) :
    (Submodule.span ℝ (Set.range fun j : Fin s ↦
        (WeightedEuclidean.ofVec (Vᵀ j) : WeightedEuclidean M hM))).starProjection x =
      WeightedEuclidean.ofVec ((V * (Vᵀ * M)) *ᵥ x.toVec) := by
  classical
  let v : Fin s → WeightedEuclidean M hM := fun j ↦ WeightedEuclidean.ofVec (Vᵀ j)
  let c : Fin s → ℝ := (Vᵀ * M) *ᵥ x.toVec
  have hV_sum : WeightedEuclidean.ofVec ((V * (Vᵀ * M)) *ᵥ x.toVec) = ∑ j : Fin s, c j • v j := by
    ext i; rw [WeightedEuclidean.toVec_ofVec, WeightedEuclidean.toVec_sum, ← Matrix.mulVec_mulVec]
    simp [c, v, Matrix.mulVec, dotProduct, mul_comm]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hV_sum ▸ Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)) fun w hw ↦ ?_
  induction hw using Submodule.span_induction with
  | mem _ hz =>
    rcases hz with ⟨j, rfl⟩; rw [inner_sub_left, hV_sum, sum_inner]
    have hortho : ∀ i j : Fin s, ⟪v i, v j⟫_ℝ = if i = j then 1 else 0 :=
      orthonormal_iff_ite.mp (h.orthonormal_cols_V hM)
    have hsum_c : ∑ k : Fin s, ⟪c k • v k, WeightedEuclidean.ofVec (Vᵀ j)⟫_ℝ = c j := by
      change ∑ k : Fin s, ⟪c k • v k, v j⟫_ℝ = c j; simp [inner_smul_left, hortho]
    have hcx : c j = ⟪x, WeightedEuclidean.ofVec (Vᵀ j)⟫_ℝ := by
      rw [real_inner_comm, WeightedEuclidean.inner_def, WeightedEuclidean.toVec_ofVec]
      simp only [c, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.mul_sum, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
    rw [hsum_c, hcx, sub_self]
  | zero => simp | add _ _ _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
  | smul _ _ _ hz => rw [inner_smul_right, hz, mul_zero]

end IsCoreWeightedSVD
end CoreWeightedSVD

section WitnessAndCounterexamples
/-- Non-identity `2 × 2` positive definite weight matrix `M = diag(2, 3)`. -/
def finTwoWeightMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
theorem finTwoWeightMatrix_def : finTwoWeightMatrix = Matrix.diagonal ![2, 3] := rfl
/-- `finTwoWeightMatrix` is positive definite. -/
theorem posDef_finTwoWeightMatrix : finTwoWeightMatrix.PosDef :=
  Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
/-- `finTwoWeightMatrix` is not the identity matrix. -/
theorem finTwoWeightMatrix_ne_one : finTwoWeightMatrix ≠ 1 := fun h ↦ by
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) h
  norm_num [finTwoWeightMatrix] at h00
/-- Concrete `2 × 2` weighted SVD witness with `M = diag(2, 3)`, singular values `![4, 1]`,
nontrivial orthogonal right factor, and squared Hilbert–Schmidt norm `17`. -/
theorem exists_isCoreWeightedSVD_finTwo_witness :
    ∃ (U V : Matrix (Fin 2) (Fin 2) ℝ) (σ : Fin 2 → ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ),
      IsCoreWeightedSVD finTwoWeightMatrix U V σ W ∧ V ≠ 1 ∧ W ≠ 1 ∧ σ 1 < σ 0 ∧
      (weightedMatrixOp posDef_finTwoWeightMatrix U).hilbertSchmidtNorm ^ 2 = 17 := by
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / √2, 1 / √3]
  let σ : Fin 2 → ℝ := ![4, 1]
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 3 / 5 | 0, 1 => -4 / 5 | 1, 0 => 4 / 5 | 1, 1 => 3 / 5
  let U : Matrix (Fin 2) (Fin 2) ℝ := V * Matrix.diagonal σ * Wᵀ
  have hVMV : Vᵀ * finTwoWeightMatrix * V = 1 := by
    simp only [V, finTwoWeightMatrix, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      (field_simp; exact (Real.sq_sqrt (by norm_num)).symm)
  have hWW : Wᵀ * W = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [W, Matrix.mul_apply, Function.swap]; norm_num)
  have hσ_anti : Antitone σ := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [σ]
  have hWSVD : IsCoreWeightedSVD finTwoWeightMatrix U V σ W :=
    ⟨rfl, hVMV, hWW, hσ_anti, fun i ↦ by fin_cases i <;> norm_num [σ]⟩
  have hV_ne : V ≠ 1 := fun h ↦ by
    have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) h
    simp only [V, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at h00
    have hsq := congrArg (· ^ 2) h00; norm_num at hsq
  have hW_ne : W ≠ 1 := fun h ↦ by
    have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) h; norm_num [W] at h00
  have hhs : (weightedMatrixOp posDef_finTwoWeightMatrix U).hilbertSchmidtNorm ^ 2 = 17 := by
    rw [hWSVD.hilbertSchmidtNorm_sq_eq posDef_finTwoWeightMatrix]; norm_num [Fin.sum_univ_two, σ]
  exact ⟨U, V, σ, W, hWSVD, hV_ne, hW_ne, by norm_num [σ], hhs⟩

/-- Counterexample refuting the unsquared printed equalities/inequalities in `\label{PODproblem}`,
`\label{H1}`, and `\label{H2}`: for `u = ![(2,0), (0,1), (0,1), (0,1)]` in `ℝ²`, the optimal rank-1
POD subspace `X₁ = span{(1,0)}` minimizes the squared projection error (`3 < 4` vs
`K = span{(0,1)}`), yet fails unsquared optimality (`2 < 3`), unsquared `\label{H1}`
(`‖U - P₁ U‖_HS = √3 ≠ 3 = ∑ ‖u_j - P₁ u_j‖`), and the middle-term equalities of `\label{H2}`
(`‖U - P₁ U‖_HS = √3 ≠ 3 = ∑ ‖u_j - P₁ u_j‖^2` and `‖U - P₁ U‖_HS = √3 ≠ 3 = ∑_{i ≥ 1} σ_i^2`).
-/
theorem counterexample_unsquared_pod_H1_H2 :
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let u : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![(2 : ℝ) • e₀, e₁, e₁, e₁]
    let X₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
    let K : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₁}
    Module.finrank ℝ X₁ = 1 ∧ Module.finrank ℝ K = 1 ∧
      (∀ S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)), Module.finrank ℝ S ≤ 1 →
        ∑ j : Fin 4, ‖u j - X₁.starProjection (u j)‖ ^ 2 ≤
          ∑ j : Fin 4, ‖u j - S.starProjection (u j)‖ ^ 2) ∧
      (∑ j : Fin 4, ‖u j - K.starProjection (u j)‖ <
        ∑ j : Fin 4, ‖u j - X₁.starProjection (u j)‖) ∧
      (podOperator u - X₁.starProjection.comp (podOperator u)).hilbertSchmidtNorm ≠
        ∑ j : Fin 4, ‖u j - X₁.starProjection (u j)‖ ∧
      (podRangeOperator u).toLinearMap.singularValues 0 = 2 ∧
      (podRangeOperator u).toLinearMap.singularValues 1 = √3 ∧
      (podOperator u - X₁.starProjection.comp (podOperator u)).hilbertSchmidtNorm ≠
        ∑ j : Fin 4, ‖u j - X₁.starProjection (u j)‖ ^ 2 ∧
      (podOperator u - X₁.starProjection.comp (podOperator u)).hilbertSchmidtNorm ≠
        ∑ i : Fin 4,
          if 1 ≤ (i : ℕ) then (podRangeOperator u).toLinearMap.singularValues i ^ 2 else 0 := by
  classical
  intro e₀ e₁ u X₁ K
  have he : Orthonormal ℝ ![e₀, e₁] := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;>
      · simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
          Fin.sum_univ_two, e₀, e₁]
        norm_num
  have he₀_sq : ‖e₀‖ ^ 2 = 1 := by
    have h := orthonormal_iff_ite.mp he 0 0
    simp only [Matrix.cons_val_zero, reduceIte] at h
    exact (real_inner_self_eq_norm_sq e₀).symm.trans h
  have he₀_norm : ‖e₀‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg e₀) zero_le_one).mp (he₀_sq.trans (by norm_num))
  have he₁_sq : ‖e₁‖ ^ 2 = 1 := by
    have h := orthonormal_iff_ite.mp he 1 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, reduceIte] at h
    exact (real_inner_self_eq_norm_sq e₁).symm.trans h
  have he₁_norm : ‖e₁‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg e₁) zero_le_one).mp (he₁_sq.trans (by norm_num))
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by simpa using orthonormal_iff_ite.mp he 0 1
  have he₁₀ : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, he₀₁]
  have hrankX₁ : Module.finrank ℝ X₁ = 1 :=
    finrank_span_singleton (fun h ↦ by rw [h, norm_zero] at he₀_norm; norm_num at he₀_norm)
  have hrankK : Module.finrank ℝ K = 1 :=
    finrank_span_singleton (fun h ↦ by rw [h, norm_zero] at he₁_norm; norm_num at he₁_norm)
  have hP1_e0 : X₁.starProjection ((2 : ℝ) • e₀) = (2 : ℝ) • e₀ :=
    Submodule.starProjection_eq_self_iff.mpr
      (X₁.smul_mem (2 : ℝ) (Submodule.subset_span (Set.mem_singleton e₀)))
  have hP1_e1 : X₁.starProjection e₁ = 0 :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero (u := e₁) X₁.zero_mem fun w hw ↦ by
      rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
      rw [sub_zero, real_inner_smul_right, he₁₀, mul_zero]
  have hPK_e0 : K.starProjection ((2 : ℝ) • e₀) = 0 :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero (u := (2 : ℝ) • e₀) K.zero_mem
      fun w hw ↦ by
        rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
        rw [sub_zero, real_inner_smul_left, real_inner_smul_right, he₀₁, mul_zero, mul_zero]
  have hPK_e1 : K.starProjection e₁ = e₁ :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span (Set.mem_singleton e₁))
  have hsumX₁_sq : ∑ j : Fin 4, ‖u j - X₁.starProjection (u j)‖ ^ 2 = 3 := by
    rw [Fin.sum_univ_four]
    simp [u, hP1_e0, hP1_e1, he₁_norm]; norm_num
  have hsumX₁_uns : ∑ j : Fin 4, ‖u j - X₁.starProjection (u j)‖ = 3 := by
    rw [Fin.sum_univ_four]
    simp [u, hP1_e0, hP1_e1, he₁_norm]; norm_num
  have hsumK_uns : ∑ j : Fin 4, ‖u j - K.starProjection (u j)‖ = 2 := by
    rw [Fin.sum_univ_four]
    simp [u, hPK_e0, hPK_e1, norm_smul, he₀_norm]
  have hoptS : ∀ S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)), Module.finrank ℝ S ≤ 1 →
      ∑ j : Fin 4, ‖u j - X₁.starProjection (u j)‖ ^ 2 ≤
        ∑ j : Fin 4, ‖u j - S.starProjection (u j)‖ ^ 2 := by
    intro S hS
    rw [hsumX₁_sq]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS with hS0 | hS1
    · have hSbot : S = ⊥ := Submodule.finrank_eq_zero.mp hS0
      subst hSbot; rw [Fin.sum_univ_four]
      simp [u, norm_smul, he₀_norm, he₁_norm]; norm_num
    · have hnt : Nontrivial S := Module.nontrivial_of_finrank_eq_succ hS1
      obtain ⟨w, hw0⟩ := exists_ne (0 : S)
      have hw_ne : (w : EuclideanSpace ℝ (Fin 2)) ≠ 0 := Subtype.coe_ne_coe.mpr hw0
      let v : EuclideanSpace ℝ (Fin 2) :=
        (‖(w : EuclideanSpace ℝ (Fin 2))‖)⁻¹ • (w : EuclideanSpace ℝ (Fin 2))
      have hvS : v ∈ S := S.smul_mem _ w.2
      have hv_norm : ‖v‖ = 1 := norm_smul_inv_norm hw_ne
      have hspan : Submodule.span ℝ {v} = S := by
        refine Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvS)) ?_
        rw [hS1, finrank_span_singleton
          (fun h0 ↦ by rw [h0, norm_zero] at hv_norm; norm_num at hv_norm)]
      have hv_sq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
        have h := congrArg (· ^ 2) hv_norm
        rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, one_pow] at h
      have hres (j : Fin 4) : ‖u j - S.starProjection (u j)‖ ^ 2 =
          ‖u j‖ ^ 2 - ⟪v, u j⟫_ℝ ^ 2 := by
        have hP : S.starProjection (u j) = ⟪v, u j⟫_ℝ • v := by
          refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
            (u := u j) (S.smul_mem _ hvS) fun z hz ↦ ?_
          rw [← hspan] at hz
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hz
          rw [← hc, inner_sub_left, real_inner_smul_right (u j) v c,
            real_inner_smul_right (⟪v, u j⟫_ℝ • v) v c, real_inner_smul_left v v ⟪v, u j⟫_ℝ,
            real_inner_self_eq_norm_sq v, hv_norm, one_pow, mul_one,
            real_inner_comm v (u j), sub_self]
        have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
          (u j - S.starProjection (u j)) (S.starProjection (u j))
          (Submodule.starProjection_inner_eq_zero (u j) (S.starProjection (u j))
            (Submodule.coe_mem _))
        rw [sub_add_cancel, hP, norm_smul, hv_norm, mul_one, Real.norm_eq_abs] at hpyth
        simp only [← pow_two, sq_abs] at hpyth; rw [hP]; linarith
      simp_rw [hres, Fin.sum_univ_four]
      have hin0 : ⟪v, (2 : ℝ) • e₀⟫_ℝ = 2 * v 0 := by
        rw [real_inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two]
        simp [e₀, RCLike.inner_apply]
      have hin1 : ⟪v, e₁⟫_ℝ = v 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp [e₁, RCLike.inner_apply]
      have hu0 : u 0 = (2 : ℝ) • e₀ := rfl
      have hu1 : u 1 = e₁ := rfl
      have hu2 : u 2 = e₁ := rfl
      have hu3 : u 3 = e₁ := rfl
      rw [hu0, hu1, hu2, hu3, hin0, hin1]
      have h0sq : ‖(2 : ℝ) • e₀‖ ^ 2 = 4 := by simp [norm_smul, he₀_norm]; norm_num
      have h1sq : ‖e₁‖ ^ 2 = 1 := by simp [he₁_norm]
      rw [h0sq, h1sq]
      nlinarith [sq_nonneg (v 1)]
  have hHS_sub :
      (podOperator u - X₁.starProjection.comp (podOperator u)).hilbertSchmidtNorm = √3 := by
    have hsq := sq_hilbertSchmidtNorm_sub_comp_podOperator u X₁.starProjection
    rw [hsumX₁_sq] at hsq
    rw [← Real.sqrt_sq (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _), hsq]
  have hfin_le : Module.finrank ℝ (LinearMap.range (podRangeOperator u).toLinearMap) ≤ 2 :=
    (Submodule.finrank_le (LinearMap.range (podRangeOperator u).toLinearMap)).trans
      ((Submodule.finrank_le (podSpan u)).trans (by rw [finrank_euclideanSpace_fin]))
  have hsv_zero (k : ℕ) (hk : 2 ≤ k) : (podRangeOperator u).toLinearMap.singularValues k = 0 :=
    (podRangeOperator u).toLinearMap.singularValues_eq_zero_iff_le_finrank_range.mpr
      (hfin_le.trans hk)
  obtain ⟨Φ1, _, hrank1, _, hhs1_sum, hhs1_sv, hopt1, _⟩ := exists_pod_optimal_subspace u 1
  let X_1 := Submodule.span ℝ (Set.range Φ1)
  have hX_1_eq : ∑ j : Fin 4, ‖u j - X_1.starProjection (u j)‖ ^ 2 = 3 := by
    have hle1 : ∑ j : Fin 4, ‖u j - X_1.starProjection (u j)‖ ^ 2 ≤
        ∑ j : Fin 4, ‖u j - X₁.starProjection (u j)‖ ^ 2 :=
      hopt1 X₁ (hrankX₁.le)
    have hle2 : ∑ j : Fin 4, ‖u j - X₁.starProjection (u j)‖ ^ 2 ≤
        ∑ j : Fin 4, ‖u j - X_1.starProjection (u j)‖ ^ 2 :=
      hoptS X_1 (hrank1.trans_le (min_le_left 1 _))
    linarith [hsumX₁_sq]
  have hsv_fin (k : Fin 4) (hk : 2 ≤ (k : ℕ)) :
      (podRangeOperator u).toLinearMap.singularValues k = 0 := hsv_zero k.1 hk
  have hsv1_sq : (podRangeOperator u).toLinearMap.singularValues 1 ^ 2 = 3 := by
    have heq := hhs1_sum.symm.trans hhs1_sv
    rw [hX_1_eq, finrank_euclideanSpace_fin, Fin.sum_univ_four] at heq
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide : ¬ 1 ≤ ((0 : Fin 4) : ℕ))),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : 1 ≤ ((1 : Fin 4) : ℕ)) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : 1 ≤ ((2 : Fin 4) : ℕ)) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : 1 ≤ ((3 : Fin 4) : ℕ)) h),
      hsv_fin 2 (by decide), hsv_fin 3 (by decide)] at heq
    change 3 = 0 + (podRangeOperator u).toLinearMap.singularValues 1 ^ 2 + 0 ^ 2 + 0 ^ 2 at heq
    linarith
  have hsv1 : (podRangeOperator u).toLinearMap.singularValues 1 = √3 := by
    rw [← Real.sqrt_sq ((podRangeOperator u).toLinearMap.singularValues_nonneg 1), hsv1_sq]
  obtain ⟨Φ0, _, hrank0, _, hhs0_sum, hhs0_sv, _, _⟩ := exists_pod_optimal_subspace u 0
  let X_0 := Submodule.span ℝ (Set.range Φ0)
  have hX_0_bot : X_0 = ⊥ := Submodule.finrank_eq_zero.mp (hrank0.trans (Nat.zero_min _))
  have hX_0_sum : ∑ j : Fin 4, ‖u j - X_0.starProjection (u j)‖ ^ 2 = 7 := by
    simp only [hX_0_bot, Submodule.starProjection_bot, zero_apply, sub_zero,
      Fin.sum_univ_four]
    simp [u, norm_smul, he₀_norm, he₁_norm]; norm_num
  have hsv0_sq : (podRangeOperator u).toLinearMap.singularValues 0 ^ 2 = 4 := by
    have heq := hhs0_sum.symm.trans hhs0_sv
    rw [hX_0_sum, finrank_euclideanSpace_fin, Fin.sum_univ_four] at heq
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.zero_le _) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.zero_le _) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.zero_le _) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.zero_le _) h),
      hsv_fin 2 (by decide), hsv_fin 3 (by decide)] at heq
    change 7 = (podRangeOperator u).toLinearMap.singularValues 0 ^ 2 +
      (podRangeOperator u).toLinearMap.singularValues 1 ^ 2 + 0 ^ 2 + 0 ^ 2 at heq
    rw [hsv1_sq] at heq
    linarith
  have hsv0 : (podRangeOperator u).toLinearMap.singularValues 0 = 2 := by
    rw [← Real.sqrt_sq ((podRangeOperator u).toLinearMap.singularValues_nonneg 0), hsv0_sq,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt3_ne_3 : √3 ≠ 3 := fun h ↦ by
    have hsq := congrArg (· ^ 2) h; norm_num at hsq
  have hsum_sv_sq :
      (∑ i : Fin 4,
        if 1 ≤ (i : ℕ) then (podRangeOperator u).toLinearMap.singularValues i ^ 2 else 0) =
        3 := by
    rw [Fin.sum_univ_four,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide : ¬ 1 ≤ ((0 : Fin 4) : ℕ))),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : 1 ≤ ((1 : Fin 4) : ℕ)) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : 1 ≤ ((2 : Fin 4) : ℕ)) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : 1 ≤ ((3 : Fin 4) : ℕ)) h),
      hsv_fin 2 (by decide), hsv_fin 3 (by decide)]
    change 0 + (podRangeOperator u).toLinearMap.singularValues 1 ^ 2 + 0 ^ 2 + 0 ^ 2 = 3
    rw [hsv1_sq]; ring
  refine ⟨hrankX₁, hrankK, hoptS, by linarith [hsumK_uns, hsumX₁_uns], ?_, hsv0, hsv1, ?_, ?_⟩
  · rw [hHS_sub, hsumX₁_uns]; exact hsqrt3_ne_3
  · rw [hHS_sub, hsumX₁_sq]; exact hsqrt3_ne_3
  · rw [hHS_sub, hsum_sv_sq]; exact hsqrt3_ne_3

end WitnessAndCounterexamples

end WeightedSpace

end Papers.arxiv_2404_09323
