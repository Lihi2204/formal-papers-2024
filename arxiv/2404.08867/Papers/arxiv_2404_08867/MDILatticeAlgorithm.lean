module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huicong Zhong, Xiaobing Feng, "An efficient
   implementation algorithm for quasi-Monte Carlo approximations of high-dimensional integrals",
   arXiv:2404.08867, https://arxiv.org/abs/2404.08867. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_08867.ImprovedLatticeRule
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The Multilevel Dimension Iteration Lattice-Rule Algorithm (MDI-LR)

This module formalizes Section 4 and Section 6.1 (with Figure 8) of Huicong Zhong and Xiaobing Feng,
*An efficient implementation algorithm for quasi-Monte Carlo approximations of high-dimensional
integrals* (`arXiv:2404.08867v1`, `paper3_v5b.tex`), under
standard Lean axioms.

## Source correspondence

- Section 4.1 (`\label{sec-2.2.3}`, Eq. 4.2, Eq. `\label{iQMC}`): affine change-of-variables
  `affineMap`, `transformedDomain`, `pullbackIntegrand`, `cubeIntegral_eq_transformed_integral`,
  `cubeIntegral_eq_coordTransform_integral`, weighted tensor-product multi-sum `weightedTensorSum`,
  1D Korobov rectangle weights `korobovDirWeight`, repaired tensor-product identity
  `improvedKorobovRule_eq_weightedTensorSum_div_det`, and disproof of the unweighted formulation
  `counterexample_unweighted_iQMC`.
- Algorithm 4.1 (`\label{alg:3}`, Eq. `\label{eq2.14c}`, Remark 4.1): coordinate projection
  `dropFirstCoords`, concatenation `prependCoords`, single `m`-step dimension-reduction operator
  `mdiStep`, layer-peeling theorem `weightedTensorSum_append_eq_mdiStep`, low-dimensional base
  routines `mdi1D`, `mdi2D`, `mdi3D`, recursive multilevel algorithm `mdiAlg`, exact correctness
  `mdiAlg_eq_weightedTensorSum`, parameter independence `mdiAlg_lowDim_indep_of_m`, 2D quadratic
  cluster factorization + operation-count savings, and general product-separable factorization
  `mdiAlg_prod_separable`.
- Algorithm 4.2: `mdiLrAlg`, exact equivalence
  `mdiLrAlg_eq_improvedKorobovRule`, and exact rank-one Korobov specialization
  `mdiLrAlg_pow_eq_rankOneRule`.
- Section 6.1 & Figure 8: total directional iteration count
  `korobovTotalDirIters`, closed-form formula, continuous AM-GM optimality
  `korobov_continuous_dirIters_ge` and `korobov_continuous_dirIters_eq_iff`, Figure 8
  concrete optimality `fig8_iteration_counts_and_unique_min`, and non-integer root
  optimality-failure witnesses `korobov_floor_not_optimal_witness`.

## Formalization Notes

1. In Eq. `\label{iQMC}` (`\widehat{Q}_{n,d}(f) = |A|^{-1} J(g, \Omega)` with unweighted sum
   `J(g, \Omega)`), omitting the directional 1D quadrature weights `w_{i_r}` of Eq.
   `\label{eq2.14c}` yields `|A|^{-1} ∑ g(y_s) = (n + n^*) |A|^{-1}` rather than `1` on constant
   integrands `f = 1` (witnessed by `d = 2, n = 81, a = 4` giving `84 ≠ 1`, and by `d = 3,
   n = 64, a = 4` with `n^* = 0` giving `256 ≠ 1`). With canonical rectangle weights
   `korobovDirWeight` (`w_r = L_r / n_r`), `|A|^{-1} ∏ w_r = (∏ n_r)⁻¹ = (n + n^*)⁻¹` holds
   identically and repairs Eq. `\label{iQMC}`.
2. In Section 6.1, the narrative states that optimal efficiency occurs at `a = [n^{1/d}]` (the
   integer part of `n^{1/d}`), whereas minimizing the continuous directional iteration count
   `(d - 1) a + n / a^{d-1}` yields `a = n^{1/d}` whenever `n^{1/d}` is an integer (as in Figure 8
   with `d = 2, n = 100, a = 10`), while non-integer roots require comparing adjacent integers
   (witnessed by `korobov_floor_not_optimal_witness` at `d = 3, n = 25` and `d = 5, n = 97`).
-/

public section

open scoped BigOperators Matrix
open MeasureTheory Set Finset

namespace Papers.arxiv_2404_08867

/-! ### 1. Affine Change of Variables for Unit-Cube Integrals -/

section ChangeOfVariables

/-- Affine coordinate map `x ↦ A *ᵥ x + b` on `ℝ^d`. -/
@[expose] def affineMap {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (x : Fin d → ℝ) : Fin d → ℝ :=
  A *ᵥ x + b

/-- Definitional unfolding of `affineMap`. -/
lemma affineMap_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) (x : Fin d → ℝ) :
    affineMap A b x = A *ᵥ x + b := rfl

/-- Coordinatewise evaluation of `affineMap`. -/
@[simp, grind =]
lemma affineMap_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) (x : Fin d → ℝ)
    (i : Fin d) : affineMap A b x i = (A *ᵥ x) i + b i := rfl

/-- Image of a domain `Ω ⊆ ℝ^d` under the affine map `x ↦ A *ᵥ x + b`. -/
@[expose] def transformedDomain {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (Ω : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  affineMap A b '' Ω

/-- Definitional unfolding of `transformedDomain`. -/
lemma transformedDomain_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (Ω : Set (Fin d → ℝ)) : transformedDomain A b Ω = affineMap A b '' Ω := rfl

/-- Membership characterization for `transformedDomain`. -/
@[simp, grind =]
lemma mem_transformedDomain {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (Ω : Set (Fin d → ℝ)) (y : Fin d → ℝ) :
    y ∈ transformedDomain A b Ω ↔ ∃ x ∈ Ω, affineMap A b x = y := Iff.rfl

/-- Integrand pulled back under the inverse affine map `y ↦ A⁻¹ *ᵥ (y - b)`. -/
@[expose] noncomputable def pullbackIntegrand {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) : ℝ :=
  f (A⁻¹ *ᵥ (y - b))

/-- Definitional unfolding of `pullbackIntegrand`. -/
lemma pullbackIntegrand_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) :
    pullbackIntegrand A b f y = f (A⁻¹ *ᵥ (y - b)) := rfl

/-- Evaluation of `pullbackIntegrand`. -/
@[simp, grind =]
lemma pullbackIntegrand_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) :
    pullbackIntegrand A b f y = f (A⁻¹ *ᵥ (y - b)) := rfl

/-- Left inverse cancellation `A⁻¹ *ᵥ (affineMap A b x - b) = x` when `IsUnit A.det`. -/
lemma affineMap_inv_cancel {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A.det)
    (b x : Fin d → ℝ) : A⁻¹ *ᵥ (affineMap A b x - b) = x := by
  rw [affineMap_def, add_sub_cancel_right, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec]

/-- Pulling back `f` at `affineMap A b x` recovers `f x` when `IsUnit A.det`. -/
lemma pullbackIntegrand_affineMap {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A.det)
    (b : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    pullbackIntegrand A b f (affineMap A b x) = f x := by
  rw [pullbackIntegrand_apply, affineMap_inv_cancel hA b x]

/-- When `IsUnit A.det`, `affineMap A b` is a bijection from `Ω` onto `transformedDomain A b Ω`. -/
theorem affineMap_bijOn {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A.det)
    (b : Fin d → ℝ) (Ω : Set (Fin d → ℝ)) :
    Set.BijOn (affineMap A b) Ω (transformedDomain A b Ω) := by
  refine ⟨Set.mapsTo_image _ _, ?_, Set.surjOn_image _ _⟩
  intro x₁ _ x₂ _ h_eq
  have h1 := congr_arg (fun y ↦ A⁻¹ *ᵥ (y - b)) h_eq
  rwa [affineMap_inv_cancel hA, affineMap_inv_cancel hA] at h1

private noncomputable def affineCLM {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' A)

private lemma affineCLM_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    affineCLM A x = A *ᵥ x := rfl

private lemma affineCLM_det {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    (affineCLM A).det = A.det := by
  rw [affineCLM, ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap,
    LinearMap.det_toLin']

private lemma affineMap_hasFDerivWithinAt {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (s : Set (Fin d → ℝ)) (x : Fin d → ℝ) :
    HasFDerivWithinAt (affineMap A b) (affineCLM A) s x := by
  have hfun : affineMap A b = fun y ↦ affineCLM A y + b := by
    ext y i; simp [affineMap_apply, affineCLM_apply]
  rw [hfun]
  exact ((affineCLM A).hasFDerivAt.add_const b).hasFDerivWithinAt

/-- Change-of-variables formula on `[0, 1]^d` for any nonsingular matrix `A`:
`cubeIntegral d f = |A.det|⁻¹ * ∫ y in transformedDomain A b (QMC.unitCube d), ...`. -/
theorem cubeIntegral_eq_transformed_integral {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.det ≠ 0) (b : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) :
    cubeIntegral d f =
      |A.det|⁻¹ *
        ∫ y in transformedDomain A b (QMC.unitCube d), pullbackIntegrand A b f y := by
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hdet_ne : |A.det| ≠ 0 := abs_ne_zero.mpr hA
  have hch := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (μ := (volume : Measure (Fin d → ℝ))) (s := QMC.unitCube d) (f := affineMap A b)
    (f' := fun _ ↦ affineCLM A) (QMC.measurableSet_unitCube d)
    (fun x _ ↦ affineMap_hasFDerivWithinAt A b (QMC.unitCube d) x)
    (affineMap_bijOn hunit b (QMC.unitCube d)).injOn (pullbackIntegrand A b f)
  change ∫ y in affineMap A b '' QMC.unitCube d, pullbackIntegrand A b f y = _ at hch
  rw [← transformedDomain_def] at hch
  have hsimp :
      ∫ x in QMC.unitCube d, |(affineCLM A).det| • pullbackIntegrand A b f (affineMap A b x) =
        |A.det| * ∫ x in QMC.unitCube d, f x := by
    simp_rw [affineCLM_det, pullbackIntegrand_affineMap hunit, smul_eq_mul,
      MeasureTheory.integral_const_mul]
  rw [hch, hsimp, ← cubeIntegral_def, inv_mul_cancel_left₀ hdet_ne]

/-- Positive-determinant specialization of `cubeIntegral_eq_transformed_integral`. -/
theorem cubeIntegral_eq_transformed_integral_of_pos {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : 0 < A.det) (b : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) :
    cubeIntegral d f =
      (A.det)⁻¹ *
        ∫ y in transformedDomain A b (QMC.unitCube d), pullbackIntegrand A b f y := by
  rw [cubeIntegral_eq_transformed_integral hA.ne' b f, abs_of_pos hA]

/-- Positivity of `det (coordTransformMatrix z)` whenever `∀ i, 0 < z i`. -/
theorem det_coordTransformMatrix_pos {d : ℕ} {z : Fin d → ℤ} (hz : ∀ i : Fin d, 0 < z i) :
    0 < (coordTransformMatrix z).det := by
  rw [det_coordTransformMatrix]
  exact Finset.prod_pos fun i _ ↦ inv_pos.mpr (Int.cast_pos.mpr (hz ⟨i.1, by omega⟩))

/-- Change-of-variables identity on `[0, 1]^d` for `A = coordTransformMatrix z` (`∀ i, 0 < z i`). -/
theorem cubeIntegral_eq_coordTransform_integral {d : ℕ} {z : Fin d → ℤ}
    (hz : ∀ i : Fin d, 0 < z i) (b : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) :
    cubeIntegral d f =
      ((coordTransformMatrix z).det)⁻¹ *
        ∫ y in transformedDomain (coordTransformMatrix z) b (QMC.unitCube d),
          f (coordTransformInvMatrix z *ᵥ (y - b)) := by
  have h := cubeIntegral_eq_transformed_integral_of_pos (det_coordTransformMatrix_pos hz) b f
  have hinv : (coordTransformMatrix z)⁻¹ = coordTransformInvMatrix z :=
    inv_coordTransformMatrix (fun i ↦ (hz i).ne')
  simpa only [pullbackIntegrand_def, hinv] using h

end ChangeOfVariables

/-! ### 2. Tensor-Product Reformulation of Improved QMC Rule & Statement Erratum -/

section TensorProductRule

/-- Weighted tensor-product multi-sum `∑_s (∏ r, w r (s r)) * g (fun r ↦ ξ r (s r))`. -/
@[expose] def weightedTensorSum {d : ℕ} (N : Fin d → ℕ) (ξ : (r : Fin d) → Fin (N r) → ℝ)
    (w : (r : Fin d) → Fin (N r) → ℝ) (g : (Fin d → ℝ) → ℝ) : ℝ :=
  ∑ s : ((r : Fin d) → Fin (N r)), (∏ r : Fin d, w r (s r)) * g (fun r ↦ ξ r (s r))

/-- Definitional unfolding of `weightedTensorSum`. -/
lemma weightedTensorSum_def {d : ℕ} (N : Fin d → ℕ) (ξ : (r : Fin d) → Fin (N r) → ℝ)
    (w : (r : Fin d) → Fin (N r) → ℝ) (g : (Fin d → ℝ) → ℝ) :
    weightedTensorSum N ξ w g =
      ∑ s : ((r : Fin d) → Fin (N r)), (∏ r : Fin d, w r (s r)) * g (fun r ↦ ξ r (s r)) := rfl

/-- Unweighted tensor-product multi-sum `∑_s g (fun r ↦ ξ r (s r))`. -/
@[expose] def unweightedTensorSum {d : ℕ} (N : Fin d → ℕ) (ξ : (r : Fin d) → Fin (N r) → ℝ)
    (g : (Fin d → ℝ) → ℝ) : ℝ :=
  ∑ s : ((r : Fin d) → Fin (N r)), g (fun r ↦ ξ r (s r))

/-- Definitional unfolding of `unweightedTensorSum`. -/
lemma unweightedTensorSum_def {d : ℕ} (N : Fin d → ℕ) (ξ : (r : Fin d) → Fin (N r) → ℝ)
    (g : (Fin d → ℝ) → ℝ) :
    unweightedTensorSum N ξ g = ∑ s : ((r : Fin d) → Fin (N r)), g (fun r ↦ ξ r (s r)) := rfl

/-- Unweighted sum equals `weightedTensorSum` with unit weights `fun _ _ ↦ 1`. -/
lemma unweightedTensorSum_eq_weighted {d : ℕ} (N : Fin d → ℕ) (ξ : (r : Fin d) → Fin (N r) → ℝ)
    (g : (Fin d → ℝ) → ℝ) :
    unweightedTensorSum N ξ g = weightedTensorSum N ξ (fun _ _ ↦ 1) g := by
  simp [unweightedTensorSum_def, weightedTensorSum_def]

/-- Canonical 1D Korobov grid coordinates along axis `r`: `s / a^{r+1}` for `r + 1 < d`,
and `s * a^{d-1} / n` on the last coordinate. -/
@[expose] noncomputable def korobovGridCoord {d : ℕ} (n : ℕ) (a : ℤ) (r : Fin d)
    (s : Fin (gridCount n (korobovVec d a) r)) : ℝ :=
  if (r : ℕ) + 1 < d then (s : ℝ) / (a : ℝ) ^ ((r : ℕ) + 1)
  else (s : ℝ) * (a : ℝ) ^ (d - 1) / (n : ℝ)

/-- Definitional unfolding of `korobovGridCoord`. -/
lemma korobovGridCoord_def {d : ℕ} (n : ℕ) (a : ℤ) (r : Fin d)
    (s : Fin (gridCount n (korobovVec d a) r)) :
    korobovGridCoord n a r s =
      if (r : ℕ) + 1 < d then (s : ℝ) / (a : ℝ) ^ ((r : ℕ) + 1)
      else (s : ℝ) * (a : ℝ) ^ (d - 1) / (n : ℝ) := rfl

/-- Evaluation of `korobovGridCoord`. -/
@[simp, grind =]
lemma korobovGridCoord_apply {d : ℕ} (n : ℕ) (a : ℤ) (r : Fin d)
    (s : Fin (gridCount n (korobovVec d a) r)) :
    korobovGridCoord n a r s =
      if (r : ℕ) + 1 < d then (s : ℝ) / (a : ℝ) ^ ((r : ℕ) + 1)
      else (s : ℝ) * (a : ℝ) ^ (d - 1) / (n : ℝ) := rfl

/-- `korobovTensorGridPoint n a s r` coincides with `korobovGridCoord n a r (s r)`. -/
lemma korobovTensorGridPoint_eq_gridCoord {d : ℕ} (n : ℕ) (a : ℤ)
    (s : (r : Fin d) → Fin (gridCount n (korobovVec d a) r)) :
    korobovTensorGridPoint n a s = fun r ↦ korobovGridCoord n a r (s r) := by
  ext r; rw [korobovTensorGridPoint_apply, korobovGridCoord_apply]

/-- Canonical 1D rectangle-rule quadrature weights on the transformed Korobov domain:
`(a^r * n_r)⁻¹` for `r + 1 < d`, and `n_{d-1}⁻¹` on the last coordinate. -/
@[expose] noncomputable def korobovDirWeight {d : ℕ} (n : ℕ) (a : ℤ) (r : Fin d)
    (_ : Fin (gridCount n (korobovVec d a) r)) : ℝ :=
  if (r : ℕ) + 1 < d then ((a : ℝ) ^ (r : ℕ) * (gridCount n (korobovVec d a) r : ℝ))⁻¹
  else (gridCount n (korobovVec d a) r : ℝ)⁻¹

/-- Definitional unfolding of `korobovDirWeight`. -/
lemma korobovDirWeight_def {d : ℕ} (n : ℕ) (a : ℤ) (r : Fin d)
    (k : Fin (gridCount n (korobovVec d a) r)) :
    korobovDirWeight n a r k =
      if (r : ℕ) + 1 < d then ((a : ℝ) ^ (r : ℕ) * (gridCount n (korobovVec d a) r : ℝ))⁻¹
      else (gridCount n (korobovVec d a) r : ℝ)⁻¹ := rfl

/-- Evaluation of `korobovDirWeight`. -/
@[simp, grind =]
lemma korobovDirWeight_apply {d : ℕ} (n : ℕ) (a : ℤ) (r : Fin d)
    (k : Fin (gridCount n (korobovVec d a) r)) :
    korobovDirWeight n a r k =
      if (r : ℕ) + 1 < d then ((a : ℝ) ^ (r : ℕ) * (gridCount n (korobovVec d a) r : ℝ))⁻¹
      else (gridCount n (korobovVec d a) r : ℝ)⁻¹ := rfl

/-- Product of `korobovDirWeight` divided by `det (coordTransformMatrix (korobovVec d a))`
equals the reciprocal total tensor-grid count `(∏ r, n_r)⁻¹`. -/
theorem prod_korobovDirWeight_div_det {d : ℕ} (n : ℕ) {a : ℤ} (ha : 1 ≤ a)
    (s : (r : Fin d) → Fin (gridCount n (korobovVec d a) r)) :
    ((coordTransformMatrix (korobovVec d a)).det)⁻¹ *
        (∏ r : Fin d, korobovDirWeight n a r (s r)) =
      ((∏ r : Fin d, gridCount n (korobovVec d a) r : ℕ) : ℝ)⁻¹ := by
  rw [det_coordTransformMatrix]
  have ha_ne : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hprod_det :
      (∏ i : Fin (d - 1), (korobovVec d a ⟨i.1, by omega⟩ : ℝ)⁻¹)⁻¹ =
        ∏ i : Fin (d - 1), (a : ℝ) ^ (i : ℕ) := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [korobovVec_apply]
  rw [hprod_det]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel hd
    let e : Fin (d - 1 + 1) ≃ Fin d := finCongr hd1
    have hsplit :
        (∏ r : Fin d, korobovDirWeight n a r (s r)) =
          (∏ r : Fin (d - 1),
            korobovDirWeight n a ⟨r.1, by omega⟩ (s ⟨r.1, by omega⟩)) *
            korobovDirWeight n a ⟨d - 1, by omega⟩ (s ⟨d - 1, by omega⟩) := by
      rw [← Equiv.prod_comp e (fun r ↦ korobovDirWeight n a r (s r)), Fin.prod_univ_castSucc]
      rfl
    have hsplit_gc :
        ((∏ r : Fin d, gridCount n (korobovVec d a) r : ℕ) : ℝ) =
          (∏ r : Fin (d - 1), (gridCount n (korobovVec d a) ⟨r.1, by omega⟩ : ℝ)) *
            (gridCount n (korobovVec d a) ⟨d - 1, by omega⟩ : ℝ) := by
      rw [Nat.cast_prod, ← Equiv.prod_comp e (fun r ↦ (gridCount n (korobovVec d a) r : ℝ)),
        Fin.prod_univ_castSucc]
      rfl
    rw [hsplit, hsplit_gc, mul_inv]
    have hhead :
        (∏ r : Fin (d - 1), (a : ℝ) ^ (r : ℕ)) *
            (∏ r : Fin (d - 1),
              korobovDirWeight n a ⟨r.1, by omega⟩ (s ⟨r.1, by omega⟩)) =
          (∏ r : Fin (d - 1), (gridCount n (korobovVec d a) ⟨r.1, by omega⟩ : ℝ))⁻¹ := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hr : (⟨r.1, by omega⟩ : Fin d).1 + 1 < d := by simp; omega
      rw [korobovDirWeight_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hr h)]
      dsimp only
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha_ne), one_mul]
    have hlast : korobovDirWeight n a ⟨d - 1, by omega⟩ (s ⟨d - 1, by omega⟩) =
        (gridCount n (korobovVec d a) ⟨d - 1, by omega⟩ : ℝ)⁻¹ := by
      rw [korobovDirWeight_apply, ite_eq_right_iff.mpr (fun h ↦ by simp at h; omega)]
    rw [← mul_assoc, hhead, hlast]

/-- Repaired tensor-product reformulation of the improved Korobov QMC rule:
multiplying by the 1D rectangle weights `korobovDirWeight` yields
`improvedKorobovRule n a b f = (det A)⁻¹ * weightedTensorSum ...` identically. -/
theorem improvedKorobovRule_eq_weightedTensorSum_div_det {d : ℕ} (n : ℕ) {a : ℤ} (ha : 1 ≤ a)
    (b : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) :
    improvedKorobovRule n a b f =
      ((coordTransformMatrix (korobovVec d a)).det)⁻¹ *
        weightedTensorSum (gridCount n (korobovVec d a)) (korobovGridCoord n a)
          (korobovDirWeight n a)
          (fun y ↦ f (coordTransformInvMatrix (korobovVec d a) *ᵥ (y - b))) := by
  rw [improvedKorobovRule_def, weightedTensorSum_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← mul_assoc, prod_korobovDirWeight_div_det n ha s, ← korobovTensorGridPoint_eq_gridCoord]

/-- Compiling counterexample disproving the unweighted Eq. `\label{iQMC}` on constant integrand
`f = fun _ ↦ 1` (at `d = 2, n = 81, a = 4` giving `84 ≠ 1`, and at `d = 3, n = 64, a = 4` with
`n* = 0` giving `256 ≠ 1`). -/
theorem counterexample_unweighted_iQMC :
    improvedKorobovRule (d := 2) 81 4 0 (fun _ ↦ 1) = 1 ∧
      ((coordTransformMatrix (korobovVec 2 4)).det)⁻¹ *
          unweightedTensorSum (gridCount 81 (korobovVec 2 4)) (korobovGridCoord 81 4)
            (fun _ ↦ (1 : ℝ)) = 84 ∧
      (84 : ℝ) ≠ 1 ∧
      improvedKorobovRule (d := 3) 64 4 0 (fun _ ↦ 1) = 1 ∧
      korobovMissingCount 3 64 4 = 0 ∧
      ((coordTransformMatrix (korobovVec 3 4)).det)⁻¹ *
          unweightedTensorSum (gridCount 64 (korobovVec 3 4)) (korobovGridCoord 64 4)
            (fun _ ↦ (1 : ℝ)) = 256 ∧
      (256 : ℝ) ≠ 1 := by
  have hdet2 : (coordTransformMatrix (korobovVec 2 4)).det = 1 := by
    rw [det_coordTransformMatrix, Fin.prod_univ_one]; simp [korobovVec_apply]
  have hdet3 : (coordTransformMatrix (korobovVec 3 4)).det = 1 / 4 := by
    rw [det_coordTransformMatrix, Fin.prod_univ_two]; norm_num [korobovVec_apply]
  have hgc20 : gridCount 81 (korobovVec 2 4) 0 = 4 :=
    gridCount_korobov_of_lt 81 (a := 4) (by decide) (i := 0) (by decide)
  have hgc21 : gridCount 81 (korobovVec 2 4) 1 = 21 := by
    rw [gridCount_def, dite_eq_right (by decide)]; simp [korobovVec_apply]
  have hprod2 : ∏ i : Fin 2, gridCount 81 (korobovVec 2 4) i = 84 := by
    rw [Fin.prod_univ_two, hgc20, hgc21]; rfl
  have hgc30 : gridCount 64 (korobovVec 3 4) 0 = 4 :=
    gridCount_korobov_of_lt 64 (a := 4) (by decide) (i := 0) (by decide)
  have hgc31 : gridCount 64 (korobovVec 3 4) 1 = 4 :=
    gridCount_korobov_of_lt 64 (a := 4) (by decide) (i := 1) (by decide)
  have hgc32 : gridCount 64 (korobovVec 3 4) 2 = 4 := by
    rw [gridCount_def, dite_eq_right (by decide)]; simp [korobovVec_apply]
  have hprod3 : ∏ i : Fin 3, gridCount 64 (korobovVec 3 4) i = 64 := by
    rw [Fin.prod_univ_three, hgc30, hgc31, hgc32]; rfl
  have himp2 : improvedKorobovRule (d := 2) 81 4 0 (fun _ ↦ 1) = 1 := by
    rw [improvedKorobovRule_def, hprod2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fin.prod_univ_two, hgc20, hgc21]
    norm_num
  have hunw2 :
      ((coordTransformMatrix (korobovVec 2 4)).det)⁻¹ *
          unweightedTensorSum (gridCount 81 (korobovVec 2 4)) (korobovGridCoord 81 4)
            (fun _ ↦ (1 : ℝ)) = 84 := by
    rw [hdet2, unweightedTensorSum_def]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fin.prod_univ_two, hgc20, hgc21]
    norm_num
  have himp3 : improvedKorobovRule (d := 3) 64 4 0 (fun _ ↦ 1) = 1 := by
    rw [improvedKorobovRule_def, hprod3]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fin.prod_univ_three,
      hgc30, hgc31, hgc32]
    norm_num
  have hmiss3 : korobovMissingCount 3 64 4 = 0 := by
    rw [korobovMissingCount_def, hprod3]
  have hunw3 :
      ((coordTransformMatrix (korobovVec 3 4)).det)⁻¹ *
          unweightedTensorSum (gridCount 64 (korobovVec 3 4)) (korobovGridCoord 64 4)
            (fun _ ↦ (1 : ℝ)) = 256 := by
    rw [hdet3, unweightedTensorSum_def]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fin.prod_univ_three,
      hgc30, hgc31, hgc32]
    norm_num
  exact ⟨himp2, hunw2, by norm_num, himp3, hmiss3, hunw3, by norm_num⟩

end TensorProductRule

/-! ### 3. Multilevel Dimension Iteration Algorithm `MDI` -/

section MultilevelDimensionIteration

/-- Coordinate-deletion projection `P^{k}_{m + k} : ℝ^{m+k} → ℝ^k` dropping the first `m`
components. -/
@[expose] def dropFirstCoords (m k : ℕ) (v : Fin (m + k) → ℝ) : Fin k → ℝ :=
  fun j ↦ v (Fin.natAdd m j)

/-- Concatenation `Fin.append u s : Fin (m + k) → ℝ` prepending `u ∈ ℝ^m` to `s ∈ ℝ^k`. -/
@[expose] def prependCoords (m k : ℕ) (u : Fin m → ℝ) (s : Fin k → ℝ) : Fin (m + k) → ℝ :=
  Fin.append u s

/-- Definitional unfolding of `dropFirstCoords`. -/
lemma dropFirstCoords_def (m k : ℕ) (v : Fin (m + k) → ℝ) :
    dropFirstCoords m k v = fun j ↦ v (Fin.natAdd m j) := rfl

/-- Evaluation of `dropFirstCoords`. -/
@[simp, grind =]
lemma dropFirstCoords_apply (m k : ℕ) (v : Fin (m + k) → ℝ) (j : Fin k) :
    dropFirstCoords m k v j = v (Fin.natAdd m j) := rfl

/-- Definitional unfolding of `prependCoords`. -/
lemma prependCoords_def (m k : ℕ) (u : Fin m → ℝ) (s : Fin k → ℝ) :
    prependCoords m k u s = Fin.append u s := rfl

/-- `dropFirstCoords` is a left inverse to `prependCoords`. -/
@[simp]
lemma dropFirstCoords_prependCoords (m k : ℕ) (u : Fin m → ℝ) (s : Fin k → ℝ) :
    dropFirstCoords m k (prependCoords m k u s) = s := by
  ext j; simp [prependCoords_def]

/-- Reconstructing a vector from its first `m` coordinates and `dropFirstCoords`. -/
lemma prependCoords_head_drop (m k : ℕ) (v : Fin (m + k) → ℝ) :
    prependCoords m k (fun i : Fin m ↦ v (Fin.castAdd k i)) (dropFirstCoords m k v) = v := by
  rw [prependCoords_def, dropFirstCoords_def, Fin.append_castAdd_natAdd]

private def piAppendEquiv {m k : ℕ} (N : Fin (m + k) → ℕ) :
    ((j : Fin m) → Fin (N (Fin.castAdd k j))) × ((i : Fin k) → Fin (N (Fin.natAdd m i))) ≃
      ((r : Fin (m + k)) → Fin (N r)) where
  toFun p r := Fin.addCases p.1 p.2 r
  invFun s := ⟨fun j ↦ s (Fin.castAdd k j), fun i ↦ s (Fin.natAdd m i)⟩
  left_inv p := by
    rcases p with ⟨p1, p2⟩
    refine Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ ?_)
    · dsimp only; rw [Fin.addCases_left]
    · dsimp only; rw [Fin.addCases_right]
  right_inv s := by
    funext r
    cases r using Fin.addCases with
    | left j => dsimp only; rw [Fin.addCases_left]
    | right i => dsimp only; rw [Fin.addCases_right]

/-- Single `m`-step dimension-reduction operator: sums out the first `m`
coordinates of `g : (Fin (m + k) → ℝ) → ℝ` against weights `w_head` on nodes `ξ_head`. -/
@[expose] def mdiStep {m k : ℕ} (N_head : Fin m → ℕ) (ξ_head : (j : Fin m) → Fin (N_head j) → ℝ)
    (w_head : (j : Fin m) → Fin (N_head j) → ℝ) (g : (Fin (m + k) → ℝ) → ℝ) :
    (Fin k → ℝ) → ℝ :=
  fun s ↦
    ∑ idx : ((j : Fin m) → Fin (N_head j)),
      (∏ j : Fin m, w_head j (idx j)) * g (Fin.append (fun j ↦ ξ_head j (idx j)) s)

/-- Definitional unfolding of `mdiStep`. -/
lemma mdiStep_def {m k : ℕ} (N_head : Fin m → ℕ) (ξ_head : (j : Fin m) → Fin (N_head j) → ℝ)
    (w_head : (j : Fin m) → Fin (N_head j) → ℝ) (g : (Fin (m + k) → ℝ) → ℝ) :
    mdiStep N_head ξ_head w_head g =
      fun s ↦ ∑ idx : ((j : Fin m) → Fin (N_head j)),
        (∏ j : Fin m, w_head j (idx j)) * g (Fin.append (fun j ↦ ξ_head j (idx j)) s) := rfl

/-- Evaluation of `mdiStep`. -/
@[simp, grind =]
lemma mdiStep_apply {m k : ℕ} (N_head : Fin m → ℕ) (ξ_head : (j : Fin m) → Fin (N_head j) → ℝ)
    (w_head : (j : Fin m) → Fin (N_head j) → ℝ) (g : (Fin (m + k) → ℝ) → ℝ) (s : Fin k → ℝ) :
    mdiStep N_head ξ_head w_head g s =
      ∑ idx : ((j : Fin m) → Fin (N_head j)),
        (∏ j : Fin m, w_head j (idx j)) * g (Fin.append (fun j ↦ ξ_head j (idx j)) s) := rfl

/-- Fundamental layer-by-layer peeling identity for `mdiStep`: summing `g` over `m + k` axes
equals summing `mdiStep ... g` over the remaining `k` axes. -/
theorem weightedTensorSum_append_eq_mdiStep {m k : ℕ} (N : Fin (m + k) → ℕ)
    (ξ : (r : Fin (m + k)) → Fin (N r) → ℝ) (w : (r : Fin (m + k)) → Fin (N r) → ℝ)
    (g : (Fin (m + k) → ℝ) → ℝ) :
    weightedTensorSum N ξ w g =
      weightedTensorSum (fun i : Fin k ↦ N (Fin.natAdd m i))
        (fun i s ↦ ξ (Fin.natAdd m i) s) (fun i s ↦ w (Fin.natAdd m i) s)
        (mdiStep (fun j : Fin m ↦ N (Fin.castAdd k j))
          (fun j s ↦ ξ (Fin.castAdd k j) s) (fun j s ↦ w (Fin.castAdd k j) s) g) := by
  rw [weightedTensorSum_def, weightedTensorSum_def, ← (piAppendEquiv N).sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun idx_tail _ ↦ ?_
  rw [mdiStep_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx_head _ ↦ ?_
  have hprod :
      (∏ r : Fin (m + k), w r (piAppendEquiv N (idx_head, idx_tail) r)) =
        (∏ i : Fin k, w (Fin.natAdd m i) (idx_tail i)) *
          (∏ j : Fin m, w (Fin.castAdd k j) (idx_head j)) := by
    rw [Fin.prod_univ_add, mul_comm]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
      (Finset.prod_congr rfl fun j _ ↦ ?_)
    · change w (Fin.natAdd m i) (Fin.addCases idx_head idx_tail (Fin.natAdd m i)) = _
      rw [Fin.addCases_right]
    · change w (Fin.castAdd k j) (Fin.addCases idx_head idx_tail (Fin.castAdd k j)) = _
      rw [Fin.addCases_left]
  have hvec :
      (fun r : Fin (m + k) ↦ ξ r (piAppendEquiv N (idx_head, idx_tail) r)) =
        Fin.append (fun j : Fin m ↦ ξ (Fin.castAdd k j) (idx_head j))
          (fun i : Fin k ↦ ξ (Fin.natAdd m i) (idx_tail i)) := by
    ext r
    cases r using Fin.addCases with
    | left j =>
      change ξ (Fin.castAdd k j) (Fin.addCases idx_head idx_tail (Fin.castAdd k j)) = _
      rw [Fin.addCases_left, Fin.append_left]
    | right i =>
      change ξ (Fin.natAdd m i) (Fin.addCases idx_head idx_tail (Fin.natAdd m i)) = _
      rw [Fin.addCases_right, Fin.append_right]
  rw [hprod, hvec, mul_assoc]

/-- Low-dimensional 1D base MDI routine. -/
@[expose] def mdi1D (N : Fin 1 → ℕ) (ξ : (r : Fin 1) → Fin (N r) → ℝ)
    (w : (r : Fin 1) → Fin (N r) → ℝ) (g : (Fin 1 → ℝ) → ℝ) : ℝ :=
  ∑ s : Fin (N 0), w 0 s * g (fun _ ↦ ξ 0 s)

/-- Low-dimensional 2D base MDI routine (`2d-MDI`). -/
@[expose] def mdi2D (N : Fin 2 → ℕ) (ξ : (r : Fin 2) → Fin (N r) → ℝ)
    (w : (r : Fin 2) → Fin (N r) → ℝ) (g : (Fin 2 → ℝ) → ℝ) : ℝ :=
  ∑ s₀ : Fin (N 0), ∑ s₁ : Fin (N 1), w 0 s₀ * w 1 s₁ * g ![ξ 0 s₀, ξ 1 s₁]

/-- Low-dimensional 3D base MDI routine (`3d-MDI`). -/
@[expose] def mdi3D (N : Fin 3 → ℕ) (ξ : (r : Fin 3) → Fin (N r) → ℝ)
    (w : (r : Fin 3) → Fin (N r) → ℝ) (g : (Fin 3 → ℝ) → ℝ) : ℝ :=
  ∑ s₀ : Fin (N 0), ∑ s₁ : Fin (N 1), ∑ s₂ : Fin (N 2),
    w 0 s₀ * w 1 s₁ * w 2 s₂ * g ![ξ 0 s₀, ξ 1 s₁, ξ 2 s₂]

/-- Definitional unfolding of `mdi1D`. -/
lemma mdi1D_def (N : Fin 1 → ℕ) (ξ : (r : Fin 1) → Fin (N r) → ℝ)
    (w : (r : Fin 1) → Fin (N r) → ℝ) (g : (Fin 1 → ℝ) → ℝ) :
    mdi1D N ξ w g = ∑ s : Fin (N 0), w 0 s * g (fun _ ↦ ξ 0 s) := rfl

/-- Definitional unfolding of `mdi2D`. -/
lemma mdi2D_def (N : Fin 2 → ℕ) (ξ : (r : Fin 2) → Fin (N r) → ℝ)
    (w : (r : Fin 2) → Fin (N r) → ℝ) (g : (Fin 2 → ℝ) → ℝ) :
    mdi2D N ξ w g =
      ∑ s₀ : Fin (N 0), ∑ s₁ : Fin (N 1), w 0 s₀ * w 1 s₁ * g ![ξ 0 s₀, ξ 1 s₁] := rfl

/-- Definitional unfolding of `mdi3D`. -/
lemma mdi3D_def (N : Fin 3 → ℕ) (ξ : (r : Fin 3) → Fin (N r) → ℝ)
    (w : (r : Fin 3) → Fin (N r) → ℝ) (g : (Fin 3 → ℝ) → ℝ) :
    mdi3D N ξ w g =
      ∑ s₀ : Fin (N 0), ∑ s₁ : Fin (N 1), ∑ s₂ : Fin (N 2),
        w 0 s₀ * w 1 s₁ * w 2 s₂ * g ![ξ 0 s₀, ξ 1 s₁, ξ 2 s₂] := rfl

private lemma mdi1D_eq_weightedTensorSum (N : Fin 1 → ℕ) (ξ : (r : Fin 1) → Fin (N r) → ℝ)
    (w : (r : Fin 1) → Fin (N r) → ℝ) (g : (Fin 1 → ℝ) → ℝ) :
    mdi1D N ξ w g = weightedTensorSum N ξ w g := by
  rw [mdi1D_def, weightedTensorSum_def]
  let e : Fin (N 0) ≃ ((r : Fin 1) → Fin (N r)) :=
    { toFun := fun s r ↦ Fin.cast (congrArg N (Fin.eq_zero r).symm) s
      invFun := fun f ↦ f 0
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ by ext r; rw [Fin.eq_zero r]; rfl }
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hvec : (fun r : Fin 1 ↦ ξ r (e s r)) = fun _ ↦ ξ 0 s := by
    ext r; rw [Fin.eq_zero r]; rfl
  rw [Fin.prod_univ_one, hvec]
  rfl

private lemma mdi2D_eq_weightedTensorSum (N : Fin 2 → ℕ) (ξ : (r : Fin 2) → Fin (N r) → ℝ)
    (w : (r : Fin 2) → Fin (N r) → ℝ) (g : (Fin 2 → ℝ) → ℝ) :
    mdi2D N ξ w g = weightedTensorSum N ξ w g := by
  rw [mdi2D_def, weightedTensorSum_def]
  let e : Fin (N 0) × Fin (N 1) ≃ ((r : Fin 2) → Fin (N r)) :=
    { toFun := fun p r ↦ match r with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
      invFun := fun f ↦ (f 0, f 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun f ↦ by ext r; fin_cases r <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s₀ _ ↦ Finset.sum_congr rfl fun s₁ _ ↦ ?_
  have hvec : (fun r : Fin 2 ↦ ξ r (e (s₀, s₁) r)) = ![ξ 0 s₀, ξ 1 s₁] := by
    ext r; fin_cases r <;> rfl
  rw [Fin.prod_univ_two, hvec]
  rfl

private lemma mdi3D_eq_weightedTensorSum (N : Fin 3 → ℕ) (ξ : (r : Fin 3) → Fin (N r) → ℝ)
    (w : (r : Fin 3) → Fin (N r) → ℝ) (g : (Fin 3 → ℝ) → ℝ) :
    mdi3D N ξ w g = weightedTensorSum N ξ w g := by
  rw [mdi3D_def, weightedTensorSum_def]
  let e : Fin (N 0) × Fin (N 1) × Fin (N 2) ≃ ((r : Fin 3) → Fin (N r)) :=
    { toFun := fun p r ↦ match r with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2.1 | ⟨2, _⟩ => p.2.2
      invFun := fun f ↦ (f 0, f 1, f 2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun f ↦ by ext r; fin_cases r <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦ ?_
  have hvec : (fun r : Fin 3 ↦ ξ r (e (s₀, s₁, s₂) r)) = ![ξ 0 s₀, ξ 1 s₁, ξ 2 s₂] := by
    ext r; fin_cases r <;> rfl
  rw [Fin.prod_univ_three, hvec]
  simp [e, mul_assoc]

/-- Recursive Multilevel Dimension Iteration algorithm `MDI(d, g, Ω, N_d, m)`:
for `d ≤ 3` (or `m = 0` or `d < m`) it uses the base low-dimensional evaluation; for `4 ≤ d` and
`1 ≤ m ≤ d` it applies `mdiStep` to peel the first `m` coordinates and recurses. -/
@[expose] noncomputable def mdiAlg : (d : ℕ) → ℕ → (N : Fin d → ℕ) →
    ((r : Fin d) → Fin (N r) → ℝ) → ((r : Fin d) → Fin (N r) → ℝ) →
    ((Fin d → ℝ) → ℝ) → ℝ
  | 0, _, _, _, _, g => g Fin.elim0
  | 1, _, N, ξ, w, g => mdi1D N ξ w g
  | 2, _, N, ξ, w, g => mdi2D N ξ w g
  | 3, _, N, ξ, w, g => mdi3D N ξ w g
  | d + 4, m, N, ξ, w, g =>
    if hm : 1 ≤ m ∧ m ≤ d + 4 then
      let k := d + 4 - m
      have hmk : m + k = d + 4 := Nat.add_sub_of_le hm.2
      let N' : Fin (m + k) → ℕ := fun r ↦ N (Fin.cast hmk r)
      let ξ' : (r : Fin (m + k)) → Fin (N' r) → ℝ := fun r s ↦ ξ (Fin.cast hmk r) s
      let w' : (r : Fin (m + k)) → Fin (N' r) → ℝ := fun r s ↦ w (Fin.cast hmk r) s
      let g' : (Fin (m + k) → ℝ) → ℝ := fun v ↦ g (fun r ↦ v (Fin.cast hmk.symm r))
      mdiAlg k m (fun i ↦ N' (Fin.natAdd m i)) (fun i s ↦ ξ' (Fin.natAdd m i) s)
        (fun i s ↦ w' (Fin.natAdd m i) s)
        (mdiStep (fun j ↦ N' (Fin.castAdd k j)) (fun j s ↦ ξ' (Fin.castAdd k j) s)
          (fun j s ↦ w' (Fin.castAdd k j) s) g')
    else
      weightedTensorSum N ξ w g
termination_by d => d
decreasing_by
  exact Nat.sub_lt (Nat.succ_pos _) hm.1

private lemma weightedTensorSum_cast {d₁ d₂ : ℕ} (h : d₁ = d₂) (N : Fin d₂ → ℕ)
    (ξ : (r : Fin d₂) → Fin (N r) → ℝ) (w : (r : Fin d₂) → Fin (N r) → ℝ)
    (g : (Fin d₂ → ℝ) → ℝ) :
    weightedTensorSum (fun r : Fin d₁ ↦ N (Fin.cast h r))
      (fun r s ↦ ξ (Fin.cast h r) s) (fun r s ↦ w (Fin.cast h r) s)
      (fun v ↦ g (fun r ↦ v (Fin.cast h.symm r))) = weightedTensorSum N ξ w g := by
  subst h; rfl

/-- Main correctness theorem for Algorithm 4.1: for EVERY dimension `d : ℕ`
and EVERY batch size `m ≥ 1` (in particular `m ∈ {1, 2, 3}`), `mdiAlg` computes
`weightedTensorSum N ξ w g` identically. -/
theorem mdiAlg_eq_weightedTensorSum (d m : ℕ) (hm : 1 ≤ m) (N : Fin d → ℕ)
    (ξ : (r : Fin d) → Fin (N r) → ℝ) (w : (r : Fin d) → Fin (N r) → ℝ)
    (g : (Fin d → ℝ) → ℝ) :
    mdiAlg d m N ξ w g = weightedTensorSum N ξ w g := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    match d with
    | 0 =>
      simp only [mdiAlg, weightedTensorSum_def]
      have hsub : Subsingleton ((r : Fin 0) → Fin (N r)) := ⟨fun _ _ ↦ funext fun i ↦ i.elim0⟩
      rw [Fintype.sum_eq_single (fun r : Fin 0 ↦ Fin.elim0 r)
        (fun _ h ↦ absurd (@Subsingleton.elim _ hsub _ _) h)]
      simp [Subsingleton.elim (fun r : Fin 0 ↦ ξ r (Fin.elim0 r)) Fin.elim0]
    | 1 => simp only [mdiAlg]; exact mdi1D_eq_weightedTensorSum N ξ w g
    | 2 => simp only [mdiAlg]; exact mdi2D_eq_weightedTensorSum N ξ w g
    | 3 => simp only [mdiAlg]; exact mdi3D_eq_weightedTensorSum N ξ w g
    | d + 4 =>
      simp only [mdiAlg]
      split_ifs with hcond
      · have hle : m ≤ d + 4 := hcond.2
        have hk : d + 4 - m < d + 4 := Nat.sub_lt (Nat.succ_pos _) hm
        rw [ih (d + 4 - m) hk]
        let N' : Fin (m + (d + 4 - m)) → ℕ := fun r ↦ N (Fin.cast (Nat.add_sub_of_le hle) r)
        let ξ' : (r : Fin (m + (d + 4 - m))) → Fin (N' r) → ℝ :=
          fun r s ↦ ξ (Fin.cast (Nat.add_sub_of_le hle) r) s
        let w' : (r : Fin (m + (d + 4 - m))) → Fin (N' r) → ℝ :=
          fun r s ↦ w (Fin.cast (Nat.add_sub_of_le hle) r) s
        let g' : (Fin (m + (d + 4 - m)) → ℝ) → ℝ :=
          fun v ↦ g (fun r ↦ v (Fin.cast (Nat.add_sub_of_le hle).symm r))
        change weightedTensorSum (fun i ↦ N' (Fin.natAdd m i))
          (fun i s ↦ ξ' (Fin.natAdd m i) s) (fun i s ↦ w' (Fin.natAdd m i) s)
          (mdiStep (fun j ↦ N' (Fin.castAdd (d + 4 - m) j))
            (fun j s ↦ ξ' (Fin.castAdd (d + 4 - m) j) s)
            (fun j s ↦ w' (Fin.castAdd (d + 4 - m) j) s) g') = weightedTensorSum N ξ w g
        rw [← weightedTensorSum_append_eq_mdiStep N' ξ' w' g']
        exact weightedTensorSum_cast (Nat.add_sub_of_le hle) N ξ w g
      · rfl

/-- Remark 4.1(b): for low dimensions `d ≤ 3`, the step parameter `m` is a
dummy parameter and `mdiAlg` evaluates identically for all `m₁ m₂ : ℕ`. -/
theorem mdiAlg_lowDim_indep_of_m {d : ℕ} (hd : d ≤ 3) (m₁ m₂ : ℕ) (N : Fin d → ℕ)
    (ξ : (r : Fin d) → Fin (N r) → ℝ) (w : (r : Fin d) → Fin (N r) → ℝ)
    (g : (Fin d → ℝ) → ℝ) :
    mdiAlg d m₁ N ξ w g = mdiAlg d m₂ N ξ w g := by
  match d with
  | 0 | 1 | 2 | 3 => simp [mdiAlg]
  | d + 4 => omega

/-- 2D quadratic example first-loop symbolic polynomial (`f₁(x) = N x^2 + (∑ ξ₂) x + ∑ ξ₂^2`,
Section 4.1). -/
def quadraticMdiFirstLoop {N : ℕ} (ξ₂ : Fin N → ℝ) (x : ℝ) : ℝ :=
  (N : ℝ) * x ^ 2 + (∑ j : Fin N, ξ₂ j) * x + ∑ j : Fin N, (ξ₂ j) ^ 2

/-- 2D quadratic example second-loop accumulator (`∑ i, f₁(ξ₁ i)`, Section 4.1). -/
def quadraticMdiSecondLoop {N : ℕ} (ξ₁ ξ₂ : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, quadraticMdiFirstLoop ξ₂ (ξ₁ i)

/-- Exact algebraic equivalence of the two-loop clustered MDI evaluation and the direct `N²`-point
double summation for `f(x₁, x₂) = x₁^2 + x₁ x₂ + x₂^2`. -/
theorem quadraticMdiSecondLoop_eq_doubleSum {N : ℕ} (ξ₁ ξ₂ : Fin N → ℝ) :
    quadraticMdiSecondLoop ξ₁ ξ₂ =
      ∑ i : Fin N, ∑ j : Fin N, ((ξ₁ i) ^ 2 + ξ₁ i * ξ₂ j + (ξ₂ j) ^ 2) := by
  rw [quadraticMdiSecondLoop]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [quadraticMdiFirstLoop]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- Exact arithmetic operation-count advantage of clustered MDI over naive `N²`-point evaluation
on `f(x₁, x₂) = x₁^2 + x₁ x₂ + x₂^2` for all `N ≥ 2`: `4N < 3N²` multiplications and
`6N - 4 < 3N² - 1` additions. -/
theorem quadraticMdi_operation_savings {N : ℕ} (hN : 2 ≤ N) :
    4 * N < 3 * N ^ 2 ∧ 6 * N - 4 < 3 * N ^ 2 - 1 := by
  have hsq : 2 * N ≤ N ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right N hN
  exact ⟨by omega, by omega⟩

/-- Product-separable cluster factorization theorem: for any integrand `g(y) = ∏ r, φ r (y r)`
(covering the exponential, Gaussian, and rational-product benchmark integrands), `mdiAlg` reduces
the `∏ r, N r`-term tensor sum to `∏ r, ∑ s, w r s * φ r (ξ r s)` (requiring only `∑ r, N r`
1D evaluations). -/
theorem mdiAlg_prod_separable (d m : ℕ) (hm : 1 ≤ m) (N : Fin d → ℕ)
    (ξ : (r : Fin d) → Fin (N r) → ℝ) (w : (r : Fin d) → Fin (N r) → ℝ)
    (φ : Fin d → ℝ → ℝ) :
    mdiAlg d m N ξ w (fun y ↦ ∏ r : Fin d, φ r (y r)) =
      ∏ r : Fin d, ∑ s : Fin (N r), w r s * φ r (ξ r s) := by
  rw [mdiAlg_eq_weightedTensorSum d m hm, weightedTensorSum_def,
    Fintype.prod_sum (fun r s ↦ w r s * φ r (ξ r s))]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.prod_mul_distrib]

end MultilevelDimensionIteration

/-! ### 4. Algorithm 4.2: `MDI-LR` -/

section AlgorithmMDILR

/-- The MDI-LR algorithm: combines the affine coordinate transform `A`,
Korobov axis counts `N_d = gridCount n z`, directional 1D quadrature weights `korobovDirWeight`,
and Algorithm 4.1 (`mdiAlg` with step `m = 1`), dividing the resulting multi-sum by `det A`. -/
@[expose] noncomputable def mdiLrAlg {d : ℕ} (f : (Fin d → ℝ) → ℝ) (b : Fin d → ℝ) (a : ℤ)
    (n : ℕ) : ℝ :=
  let z := korobovVec d a
  let A := coordTransformMatrix z
  let Ainv := coordTransformInvMatrix z
  let N := gridCount n z
  let J := mdiAlg d 1 N (korobovGridCoord n a) (korobovDirWeight n a)
    (fun y ↦ f (Ainv *ᵥ (y - b)))
  J / A.det

/-- Definitional unfolding of `mdiLrAlg`. -/
lemma mdiLrAlg_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) (b : Fin d → ℝ) (a : ℤ) (n : ℕ) :
    mdiLrAlg f b a n =
      mdiAlg d 1 (gridCount n (korobovVec d a)) (korobovGridCoord n a) (korobovDirWeight n a)
          (fun y ↦ f (coordTransformInvMatrix (korobovVec d a) *ᵥ (y - b))) /
        (coordTransformMatrix (korobovVec d a)).det := rfl

/-- Main correctness theorem for Algorithm 4.2: for all dimensions `d`,
all point counts `n : ℕ`, and all Korobov parameters `a ≥ 1`, `mdiLrAlg f b a n` coincides
identically with `improvedKorobovRule n a b f`. -/
theorem mdiLrAlg_eq_improvedKorobovRule {d : ℕ} (f : (Fin d → ℝ) → ℝ) (b : Fin d → ℝ)
    {a : ℤ} (ha : 1 ≤ a) (n : ℕ) :
    mdiLrAlg f b a n = improvedKorobovRule n a b f := by
  rw [mdiLrAlg_def, mdiAlg_eq_weightedTensorSum d 1 le_rfl, div_eq_inv_mul,
    improvedKorobovRule_eq_weightedTensorSum_div_det n ha b f]

/-- When `n = a^d` (`0 < d`, `1 ≤ a`) and `b = 0`, `mdiLrAlg` reduces identically to the standard
rank-one Korobov lattice rule `rankOneRule (a ^ d) (korobovVec d a) f`. -/
theorem mdiLrAlg_pow_eq_rankOneRule {d a : ℕ} (hd : 0 < d) (ha : 1 ≤ a)
    (f : (Fin d → ℝ) → ℝ) :
    mdiLrAlg f 0 (a : ℤ) (a ^ d) = rankOneRule (a ^ d) (korobovVec d (a : ℤ)) f := by
  rw [mdiLrAlg_eq_improvedKorobovRule f 0 (by omega),
    (improvedKorobovRule_pow_eq_rankOneRule hd ha f).2]

end AlgorithmMDILR

/-! ### 5. Section 6.1 & Figure 8: Optimal Korobov Parameter `a` -/

section OptimalKorobovParameter

/-- Total directional iteration count `∑ i, n_i` across the `d` transformed coordinate axes for
Korobov parameter `a` and point budget `n`. -/
@[expose] def korobovTotalDirIters (d n : ℕ) (a : ℤ) : ℕ :=
  ∑ i : Fin d, gridCount n (korobovVec d a) i

/-- Definitional unfolding of `korobovTotalDirIters`. -/
lemma korobovTotalDirIters_def (d n : ℕ) (a : ℤ) :
    korobovTotalDirIters d n a = ∑ i : Fin d, gridCount n (korobovVec d a) i := rfl

/-- Closed-form total directional iteration count for `1 ≤ d`, `0 < n`, `1 ≤ a`:
`(d - 1) * a.natAbs + ⌈n / a^{d - 1}⌉₊`. -/
theorem korobovTotalDirIters_eq {d n : ℕ} (hd : 1 ≤ d) {a : ℤ} (ha : 1 ≤ a) :
    korobovTotalDirIters d n a =
      (d - 1) * a.natAbs + ⌈(n : ℝ) / (a : ℝ) ^ (d - 1)⌉₊ := by
  rw [korobovTotalDirIters_def]
  have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel hd
  let e : Fin (d - 1 + 1) ≃ Fin d := finCongr hd1
  rw [← Equiv.sum_comp e (fun i ↦ gridCount n (korobovVec d a) i), Fin.sum_univ_castSucc]
  have hhead :
      (∑ i : Fin (d - 1), gridCount n (korobovVec d a) (e (Fin.castSucc i))) =
        (d - 1) * a.natAbs := by
    have hterm : ∀ i : Fin (d - 1),
        gridCount n (korobovVec d a) (e (Fin.castSucc i)) = a.natAbs := fun i ↦ by
      have hi : (e (Fin.castSucc i) : ℕ) + 1 < d := by simp [e]; omega
      exact gridCount_korobov_of_lt n ha hi
    simp [hterm]
  have hlast_idx : e (Fin.last (d - 1)) = ⟨d - 1, by omega⟩ := Fin.ext (by simp [e])
  have hlast_eq : (e (Fin.last (d - 1)) : ℕ) + 1 = d := by rw [hlast_idx]; exact hd1
  have hz_pos : 0 < korobovVec d a (e (Fin.last (d - 1))) := by
    rw [korobovVec_apply]; positivity
  rw [hhead, gridCount_last_eq_natCeil n hlast_eq hz_pos, hlast_idx, korobovVec_apply]
  simp

private lemma geom_sum_mul_sub_one (u : ℝ) (p : ℕ) :
    (u - 1) * ∑ k ∈ Finset.range p, u ^ k = u ^ p - 1 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

private lemma geom_poly_factor (u : ℝ) (d : ℕ) (hd : 1 ≤ d) :
    ((d : ℝ) - 1) * u ^ d + 1 - (d : ℝ) * u ^ (d - 1) =
      (u - 1) ^ 2 * ∑ k ∈ Finset.range (d - 1), ((k : ℝ) + 1) * u ^ k := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  clear hd
  rw [Nat.succ_sub_one]
  have h1 : (u - 1) * ∑ k ∈ Finset.range p, ((k : ℝ) + 1) * u ^ k =
      (p : ℝ) * u ^ p - ∑ k ∈ Finset.range p, u ^ k := by
    induction p with
    | zero => simp
    | succ q ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
      push_cast; rw [pow_succ]; ring
  have h2 := geom_sum_mul_sub_one u p
  calc
    ((↑(p + 1) : ℝ) - 1) * u ^ (p + 1) + 1 - (↑(p + 1) : ℝ) * u ^ p
        = (u - 1) * ((p : ℝ) * u ^ p) - (u ^ p - 1) := by push_cast; rw [pow_succ]; ring
    _ = (u - 1) * ((p : ℝ) * u ^ p - ∑ k ∈ Finset.range p, u ^ k) := by rw [← h2]; ring
    _ = (u - 1) ^ 2 * ∑ k ∈ Finset.range p, ((k : ℝ) + 1) * u ^ k := by rw [← h1]; ring

/-- Continuous AM-GM optimality lower bound (Section 6.1): for `2 ≤ d`, `0 < n`, `0 < a`,
`((d : ℝ) - 1) * a + n / a ^ (d - 1) ≥ (d : ℝ) * n ^ (1 / (d : ℝ))`. -/
theorem korobov_continuous_dirIters_ge {d : ℕ} (hd : 2 ≤ d) {n a : ℝ} (hn : 0 < n)
    (ha : 0 < a) :
    (d : ℝ) * n ^ (1 / (d : ℝ)) ≤ ((d : ℝ) - 1) * a + n / a ^ (d - 1) := by
  set r : ℝ := n ^ (1 / (d : ℝ))
  have hr : 0 < r := Real.rpow_pos_of_pos hn _
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrd : r ^ d = n := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le, one_div_mul_cancel hd_ne, Real.rpow_one]
  set u : ℝ := a / r
  have hu : 0 < u := div_pos ha hr
  have hpoly := geom_poly_factor u d (by omega)
  have hdiff_nonneg : 0 ≤ ((d : ℝ) - 1) * u ^ d + 1 - (d : ℝ) * u ^ (d - 1) := by
    rw [hpoly]
    exact mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (pow_nonneg hu.le k))
  have hu_pow_pos : 0 < u ^ (d - 1) := pow_pos hu _
  have hd1 : d = (d - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ d)).symm
  have hpow_eq : u ^ d = u ^ (d - 1) * u := by conv_lhs => rw [hd1, pow_add, pow_one]
  have hu_ineq : (d : ℝ) ≤ ((d : ℝ) - 1) * u + 1 / u ^ (d - 1) := by
    have h1 : (d : ℝ) * u ^ (d - 1) ≤ ((d : ℝ) - 1) * u * u ^ (d - 1) + 1 := by
      have : ((d : ℝ) - 1) * u ^ d = ((d : ℝ) - 1) * u * u ^ (d - 1) := by rw [hpow_eq]; ring
      linarith
    have h2 : (d : ℝ) ≤ (((d : ℝ) - 1) * u * u ^ (d - 1) + 1) / u ^ (d - 1) :=
      (le_div_iff₀ hu_pow_pos).mpr h1
    rwa [add_div, mul_div_cancel_right₀ _ hu_pow_pos.ne'] at h2
  have hmul := mul_le_mul_of_nonneg_left hu_ineq hr.le
  have hpowd : r ^ d = r * r ^ (d - 1) := by
    conv_lhs => rw [hd1, pow_add, pow_one]; ring
  have hr_eq : r * (((d : ℝ) - 1) * u + 1 / u ^ (d - 1)) =
      ((d : ℝ) - 1) * a + n / a ^ (d - 1) := by
    have ha_eq : a = r * u := by dsimp [u]; field_simp [hr.ne']
    rw [ha_eq, mul_pow, ← hrd, hpowd]
    field_simp [hr.ne', hu_pow_pos.ne']
  rw [hr_eq, mul_comm r (d : ℝ)] at hmul
  exact hmul

/-- Equality characterization in `korobov_continuous_dirIters_ge` (Section 6.1): equality holds
if and only if `a = n ^ (1 / (d : ℝ))`. -/
theorem korobov_continuous_dirIters_eq_iff {d : ℕ} (hd : 2 ≤ d) {n a : ℝ} (hn : 0 < n)
    (ha : 0 < a) :
    ((d : ℝ) - 1) * a + n / a ^ (d - 1) = (d : ℝ) * n ^ (1 / (d : ℝ)) ↔
      a = n ^ (1 / (d : ℝ)) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1 : d = (d - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ d)).symm
  constructor
  · intro heq
    set r : ℝ := n ^ (1 / (d : ℝ))
    have hr : 0 < r := Real.rpow_pos_of_pos hn _
    have hrd : r ^ d = n := by
      dsimp [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le, one_div_mul_cancel hd_ne, Real.rpow_one]
    set u : ℝ := a / r
    have hu : 0 < u := div_pos ha hr
    have hu_pow_pos : 0 < u ^ (d - 1) := pow_pos hu _
    have ha_eq : a = r * u := by dsimp [u]; field_simp [hr.ne']
    have hpowd : r ^ d = r * r ^ (d - 1) := by
      conv_lhs => rw [hd1, pow_add, pow_one]; ring
    have hr_eq : r * (((d : ℝ) - 1) * u + 1 / u ^ (d - 1)) =
        ((d : ℝ) - 1) * a + n / a ^ (d - 1) := by
      rw [ha_eq, mul_pow, ← hrd, hpowd]
      field_simp [hr.ne', hu_pow_pos.ne']
    have hu_eq : ((d : ℝ) - 1) * u + 1 / u ^ (d - 1) = (d : ℝ) :=
      mul_left_cancel₀ hr.ne' (hr_eq.trans (heq.trans (mul_comm (d : ℝ) r)))
    have hpoly_zero : ((d : ℝ) - 1) * u ^ d + 1 - (d : ℝ) * u ^ (d - 1) = 0 := by
      have hpow_eq : u ^ d = u ^ (d - 1) * u := by conv_lhs => rw [hd1, pow_add, pow_one]
      have hm := congr_arg (· * u ^ (d - 1)) hu_eq
      rw [add_mul, one_div_mul_cancel hu_pow_pos.ne'] at hm
      have hre : ((d : ℝ) - 1) * u ^ d = ((d : ℝ) - 1) * u * u ^ (d - 1) := by
        rw [hpow_eq]; ring
      linarith
    rw [geom_poly_factor u d (by omega), mul_eq_zero] at hpoly_zero
    have hsum_pos : 0 < ∑ k ∈ Finset.range (d - 1), ((k : ℝ) + 1) * u ^ k := by
      have hmem : 0 ∈ Finset.range (d - 1) := Finset.mem_range.mpr (by omega)
      have hle : (1 : ℝ) ≤ ∑ k ∈ Finset.range (d - 1), ((k : ℝ) + 1) * u ^ k := by
        calc (1 : ℝ) = ((0 : ℕ) + 1 : ℝ) * u ^ 0 := by simp
          _ ≤ ∑ k ∈ Finset.range (d - 1), ((k : ℝ) + 1) * u ^ k :=
            Finset.single_le_sum (f := fun k : ℕ ↦ ((k : ℝ) + 1) * u ^ k)
              (fun k _ ↦ by positivity) hmem
      linarith
    rcases hpoly_zero with hsq | hzero
    · have : u = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      rw [ha_eq, this, mul_one]
    · linarith
  · rintro rfl
    have hpow : (n ^ (1 / (d : ℝ))) ^ d = n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le, one_div_mul_cancel hd_ne, Real.rpow_one]
    have hpow' : (n ^ (1 / (d : ℝ))) ^ d =
        (n ^ (1 / (d : ℝ))) ^ (d - 1) * n ^ (1 / (d : ℝ)) := by
      nth_rw 2 [hd1]
      rw [pow_add, pow_one]
    have hdiv : n / (n ^ (1 / (d : ℝ))) ^ (d - 1) = n ^ (1 / (d : ℝ)) := by
      have hpos : 0 < (n ^ (1 / (d : ℝ))) ^ (d - 1) := pow_pos (Real.rpow_pos_of_pos hn _) _
      rw [div_eq_iff hpos.ne', mul_comm, ← hpow', hpow]
    rw [hdiv]; ring

/-- Concrete Figure 8 verification (`\label{fig.8}`, Section 6.1) for `d = 2, n = 100`:
axis counts and totals for `a = 2, 20, 10`, plus unique discrete optimality at `a = 10`. -/
theorem fig8_iteration_counts_and_unique_min :
    gridCount 100 (korobovVec 2 2) 0 = 2 ∧
      gridCount 100 (korobovVec 2 2) 1 = 50 ∧
      korobovTotalDirIters 2 100 2 = 52 ∧
      gridCount 100 (korobovVec 2 20) 0 = 20 ∧
      gridCount 100 (korobovVec 2 20) 1 = 5 ∧
      korobovTotalDirIters 2 100 20 = 25 ∧
      gridCount 100 (korobovVec 2 10) 0 = 10 ∧
      gridCount 100 (korobovVec 2 10) 1 = 10 ∧
      korobovTotalDirIters 2 100 10 = 20 ∧
      ∀ a : ℕ, 1 ≤ a →
        20 ≤ korobovTotalDirIters 2 100 (a : ℤ) ∧
          (korobovTotalDirIters 2 100 (a : ℤ) = 20 ↔ a = 10) := by
  have h20 : gridCount 100 (korobovVec 2 2) 0 = 2 :=
    gridCount_korobov_of_lt 100 (a := 2) (by decide) (i := 0) (by decide)
  have h21 : gridCount 100 (korobovVec 2 2) 1 = 50 := by
    rw [gridCount_def, dite_eq_right (by decide)]; simp [korobovVec_apply]
  have ht2 : korobovTotalDirIters 2 100 2 = 52 := by
    rw [korobovTotalDirIters_def, Fin.sum_univ_two, h20, h21]
  have h200 : gridCount 100 (korobovVec 2 20) 0 = 20 :=
    gridCount_korobov_of_lt 100 (a := 20) (by decide) (i := 0) (by decide)
  have h201 : gridCount 100 (korobovVec 2 20) 1 = 5 := by
    rw [gridCount_def, dite_eq_right (by decide)]; simp [korobovVec_apply]
  have ht20 : korobovTotalDirIters 2 100 20 = 25 := by
    rw [korobovTotalDirIters_def, Fin.sum_univ_two, h200, h201]
  have h100 : gridCount 100 (korobovVec 2 10) 0 = 10 :=
    gridCount_korobov_of_lt 100 (a := 10) (by decide) (i := 0) (by decide)
  have h101 : gridCount 100 (korobovVec 2 10) 1 = 10 := by
    rw [gridCount_def, dite_eq_right (by decide)]; simp [korobovVec_apply]
  have ht10 : korobovTotalDirIters 2 100 10 = 20 := by
    rw [korobovTotalDirIters_def, Fin.sum_univ_two, h100, h101]
  refine ⟨h20, h21, ht2, h200, h201, ht20, h100, h101, ht10, fun a ha ↦ ?_⟩
  have hclosed : korobovTotalDirIters 2 100 (a : ℤ) =
      a + ⌈(100 : ℝ) / (a : ℝ)⌉₊ := by
    have hc := korobovTotalDirIters_eq (d := 2) (n := 100) (by decide) (a := (a : ℤ)) (by omega)
    simpa using hc
  rw [hclosed]
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hcont := korobov_continuous_dirIters_ge (d := 2) (by decide) (n := (100 : ℝ))
    (by norm_num) haR
  have hsqrt : (100 : ℝ) ^ (1 / (2 : ℝ)) = 10 := by
    rw [show (100 : ℝ) = (10 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
    norm_num
  have hgeR : (20 : ℝ) ≤ (a : ℝ) + (100 : ℝ) / (a : ℝ) := by
    norm_num [hsqrt] at hcont
    linarith
  have hceil_ge : (100 : ℝ) / (a : ℝ) ≤ (⌈(100 : ℝ) / (a : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hle_sum : (20 : ℝ) ≤ ((a + ⌈(100 : ℝ) / (a : ℝ)⌉₊ : ℕ) : ℝ) := by
    push_cast; linarith
  have h20le : 20 ≤ a + ⌈(100 : ℝ) / (a : ℝ)⌉₊ := Nat.cast_le.mp hle_sum
  refine ⟨h20le, ?_⟩
  constructor
  · intro heq
    have heqR : ((a + ⌈(100 : ℝ) / (a : ℝ)⌉₊ : ℕ) : ℝ) = 20 := by exact_mod_cast heq
    push_cast at heqR
    have hsum : (a : ℝ) + (100 : ℝ) / (a : ℝ) = 20 := by linarith
    have htight : ((2 : ℕ) : ℝ) * (100 : ℝ) ^ (1 / (2 : ℝ)) =
        ((2 : ℕ) - 1 : ℝ) * (a : ℝ) + (100 : ℝ) / (a : ℝ) ^ (2 - 1) := by
      norm_num [hsqrt]
      linarith
    have ha_eqR : (a : ℝ) = (100 : ℝ) ^ (1 / (2 : ℝ)) :=
      (korobov_continuous_dirIters_eq_iff (d := 2) (by decide) (n := (100 : ℝ))
        (by norm_num) haR).mp htight.symm
    rw [hsqrt] at ha_eqR
    exact Nat.cast_injective (by simpa using ha_eqR)
  · rintro rfl
    have hc10 : ⌈(100 : ℝ) / ((10 : ℕ) : ℝ)⌉₊ = 10 := by norm_num
    rw [hc10]

/-- Concrete Section 6.1 optimality-failure witnesses when `n^{1/d}` is not an integer:
- At `d = 3, n = 25`, `⌊25^{1/3}⌋₊ = 2` (with `gcd(2, 25) = gcd(3, 25) = 1`), yet `a = 3`
  achieves `korobovTotalDirIters 3 25 3 = 9 < 11 = korobovTotalDirIters 3 25 2`.
- At `d = 5, n = 97`, `2 < 97^{1/5} < 5 / 2` (with `gcd(2, 97) = gcd(3, 97) = 1`, so
  `⌊97^{1/5}⌋₊ = 2` and `round(97^{1/5}) = 2`), yet `a = 3` achieves
  `korobovTotalDirIters 5 97 3 = 14 < 15 = korobovTotalDirIters 5 97 2`. -/
theorem korobov_floor_not_optimal_witness :
    (Nat.Coprime 2 25 ∧ Nat.Coprime 3 25 ∧ ⌊(25 : ℝ) ^ (1 / (3 : ℝ))⌋₊ = 2 ∧
      korobovTotalDirIters 3 25 3 < korobovTotalDirIters 3 25 2) ∧
    (Nat.Coprime 2 97 ∧ Nat.Coprime 3 97 ∧ (2 : ℝ) ^ 5 < 97 ∧ 97 < ((5 : ℝ) / 2) ^ 5 ∧
      korobovTotalDirIters 5 97 3 < korobovTotalDirIters 5 97 2) := by
  have hfloor25 : ⌊(25 : ℝ) ^ (1 / (3 : ℝ))⌋₊ = 2 := by
    rw [Nat.floor_eq_iff (Real.rpow_nonneg (by norm_num) _)]
    have h2 : (2 : ℝ) = (8 : ℝ) ^ (1 / (3 : ℝ)) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have h3 : (2 : ℝ) + 1 = (27 : ℝ) ^ (1 / (3 : ℝ)) := by
      rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    exact ⟨h2.trans_le (Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)),
      (Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)).trans_eq h3.symm⟩
  have h3_3 : korobovTotalDirIters 3 25 3 = 9 := by
    rw [korobovTotalDirIters_eq (by decide) (by decide)]
    norm_num
    have hc : ⌈(25 : ℝ) / 9⌉₊ = 3 := by rw [Nat.ceil_eq_iff (by decide)]; norm_num
    rw [hc]
  have h3_2 : korobovTotalDirIters 3 25 2 = 11 := by
    rw [korobovTotalDirIters_eq (by decide) (by decide)]
    norm_num
    have hc : ⌈(25 : ℝ) / 4⌉₊ = 7 := by rw [Nat.ceil_eq_iff (by decide)]; norm_num
    rw [hc]
  have h5_3 : korobovTotalDirIters 5 97 3 = 14 := by
    rw [korobovTotalDirIters_eq (by decide) (by decide)]
    norm_num
    have hc : ⌈(97 : ℝ) / 81⌉₊ = 2 := by rw [Nat.ceil_eq_iff (by decide)]; norm_num
    rw [hc]
  have h5_2 : korobovTotalDirIters 5 97 2 = 15 := by
    rw [korobovTotalDirIters_eq (by decide) (by decide)]
    norm_num
    have hc : ⌈(97 : ℝ) / 16⌉₊ = 7 := by rw [Nat.ceil_eq_iff (by decide)]; norm_num
    rw [hc]
  exact ⟨⟨by decide, by decide, hfloor25, by omega⟩,
    ⟨by decide, by decide, by norm_num, by norm_num, by omega⟩⟩

end OptimalKorobovParameter

end Papers.arxiv_2404_08867

