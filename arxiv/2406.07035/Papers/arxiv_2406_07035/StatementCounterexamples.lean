module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphael Ducatez, "Random centers of
   localization for random operators", arXiv:2406.07035, https://arxiv.org/abs/2406.07035, DOI:
   https://doi.org/10.1214/24-ecp649. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Papers.arxiv_2406_07035.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Algebra.Notation.Indicator
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Topology.MetricSpace.Polish

/-!
# Genuine-Carrier Counterexamples for Statement Clarifications

Concrete two-site random operator `(errataHopping, errataSiteLaw)` on `Fin 2` satisfying all
standing assumptions of Section 2 of `arXiv:2406.07035v1`
(`random_center_for_random_operator.tex`: symmetric background matrix, independent absolutely
continuous probability laws, almost-sure spectrum in `[0, 1]`, and simple spectrum everywhere),
verifying under standard Lean axioms the two statement clarifications recorded in
`README.md#formalization-notes`:

1. **Rank-one resolvent reconstruction (`random_center_for_random_operator.tex`, Lemma 2,
   lines 127–135)**:
   - At zero single-site potential `v_0 = 0`, an eigenpair `(λ, φ)` with `φ(0) ≠ 0` can occur at
     an eigenvalue `λ = 3 / 20` of the background matrix `H_{v_0 = 0}`, so `H_{v_0 = 0} - λ I` is
     genuinely non-invertible (`¬ IsUnit`).
   - Inside the support `[1 / 5, 2 / 5]^2` at `v = (3 / 10, 3 / 10)` and `λ = 9 / 20`,
     `H_{v_0 = 0} - λ I` is invertible (`IsUnit`), the unique coupling `secularCoupling = 3 / 10`
     holds, and `v_0 * φ_+(0) > 0` forces the normalized resolvent vector to equal `-φ_+ ≠ φ_+`
     via the phase factor `-sign(v_x φ_λ(x))`.
2. **Conditional eigenvector law (`random_center_for_random_operator.tex`, Corollary 4(2),
   lines 254–259)**:
   - On the open positive-quadrant cap `posQuadrantSphere` (which is not sign-invariant) and the
     energy band `lowEnergyBand = (9 / 25, 2 / 5) ⊆ [0, 1]`, the density of states assigns
     strictly positive mass `0 < dosMeasure errataHopping errataSiteLaw lowEnergyBand`, every
     deleted-site resolvent unit vector has strictly negative coordinates so the unsymmetrized
     numerator vanishes identically across `lowEnergyBand`, while the regular conditional
     eigenvector distribution under `eigenpairLaw` integrates to
     `(1 / 2) * dosMeasure errataHopping errataSiteLaw lowEnergyBand > 0`.
-/

public section

open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2406_07035

open MeasureTheory ProbabilityTheory Matrix

/-! ### 1. Non-Degenerate Two-Site Model and Standing Assumptions -/

/-- Two-site real symmetric hopping matrix with diagonal `1 / 4` and off-diagonal `-1 / 10`. -/
noncomputable def errataHopping : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then (1 / 4 : ℝ) else (-1 / 10 : ℝ)
theorem errataHopping_def :
    errataHopping = Matrix.of fun i j : Fin 2 ↦ if i = j then (1 / 4 : ℝ) else (-1 / 10 : ℝ) := by
  rfl
@[simp, grind =] theorem errataHopping_apply (i j : Fin 2) :
    errataHopping i j = if i = j then (1 / 4 : ℝ) else (-1 / 10 : ℝ) := by rfl

/-- `errataHopping` is symmetric. -/
theorem isSymm_errataHopping : errataHopping.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Off-diagonal coupling of `errataHopping` is `-1 / 10`. -/
theorem errataHopping_zero_one : errataHopping 0 1 = -1 / 10 := by simp

/-- `errataHopping` has nonzero off-diagonal entry `(0, 1)`. -/
theorem errataHopping_zero_one_ne_zero : errataHopping 0 1 ≠ 0 := by simp

/-- Independent uniform single-site law on `(1 / 5, 2 / 5]` via
`TauCeti.Probability.uniformMeasure`. -/
noncomputable def errataSiteLaw : Fin 2 → Measure ℝ :=
  fun _ ↦ TauCeti.Probability.uniformMeasure (1 / 5) (2 / 5)
theorem errataSiteLaw_def :
    errataSiteLaw =
      fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure (1 / 5) (2 / 5) := by rfl
@[simp, grind =] theorem errataSiteLaw_apply (x : Fin 2) :
    errataSiteLaw x = TauCeti.Probability.uniformMeasure (1 / 5) (2 / 5) := by rfl

/-- Each single-site distribution `errataSiteLaw x` is a probability measure. -/
instance instIsProbabilityMeasureErrataSiteLaw (x : Fin 2) :
    IsProbabilityMeasure (errataSiteLaw x) := by
  rw [errataSiteLaw_apply]
  exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)

/-- Each single-site distribution `errataSiteLaw x` is absolutely continuous wrt Lebesgue. -/
theorem absolutelyContinuous_errataSiteLaw (x : Fin 2) : errataSiteLaw x ≪ volume := by
  rw [errataSiteLaw_apply, TauCeti.Probability.uniformMeasure_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _

private lemma ae_errataSiteLaw_mem_Icc (x : Fin 2) :
    ∀ᵐ t ∂errataSiteLaw x, t ∈ Set.Icc (1 / 5 : ℝ) (2 / 5) := by
  rw [errataSiteLaw_apply]
  exact (TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := 1 / 5) (b := 2 / 5)).mono
    fun _ ht ↦ Set.Ioc_subset_Icc_self ht

private lemma ae_pi_errataSiteLaw_mem_Icc :
    ∀ᵐ v ∂Measure.pi errataSiteLaw, ∀ x : Fin 2, v x ∈ Set.Icc (1 / 5 : ℝ) (2 / 5) :=
  ae_all_iff.mpr fun x ↦
    (Measure.quasiMeasurePreserving_eval errataSiteLaw x).ae (ae_errataSiteLaw_mem_Icc x)

private lemma ae_deletedLaw_errataSiteLaw_mem_Icc (x : Fin 2) :
    ∀ᵐ w ∂deletedLaw errataSiteLaw x,
      ∀ y : {y : Fin 2 // y ≠ x}, w y ∈ Set.Icc (1 / 5 : ℝ) (2 / 5) := by
  rw [deletedLaw_def]
  exact ae_all_iff.mpr fun y ↦
    (Measure.quasiMeasurePreserving_eval (fun z : {z : Fin 2 // z ≠ x} ↦ errataSiteLaw z.1) y).ae
      (ae_errataSiteLaw_mem_Icc y.1)

/-- For every potential `v : Fin 2 → ℝ`, `randomMatrix errataHopping v` has strictly increasing
eigenvalues because its off-diagonal entry `-1 / 10` prevents scalar multiplicity. -/
theorem strictMono_errataRandomMatrix (v : Fin 2 → ℝ) :
    StrictMono (Matrix.symmEigenvalueInc (randomMatrix errataHopping v)) := by
  let hA := isSymm_randomMatrix isSymm_errataHopping v
  let hH : (randomMatrix errataHopping v).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  rw [← hA.injective_eigenvalues_iff_strictMono_symmEigenvalueInc]
  intro i j hij; by_contra hne
  have h01 : hH.eigenvalues 0 = hH.eigenvalues 1 := by fin_cases i <;> fin_cases j <;> simp_all
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) =
      hH.eigenvalues 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [h01]
  have hspec := hH.spectral_theorem; rw [hdiag, map_smul, map_one] at hspec
  have hentry := congr_fun₂ hspec 0 1
  simp only [randomMatrix_apply, errataHopping_apply, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one,
    ↓reduceIte, add_zero, Matrix.smul_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    smul_zero] at hentry
  norm_num at hentry

/-- Almost-sure strict monotonicity of `symmEigenvalueInc` under `Measure.pi errataSiteLaw`. -/
theorem ae_strictMono_errataRandomMatrix :
    ∀ᵐ v ∂Measure.pi errataSiteLaw,
      StrictMono (Matrix.symmEigenvalueInc (randomMatrix errataHopping v)) :=
  Filter.Eventually.of_forall strictMono_errataRandomMatrix

private lemma quadForm_symmUnitEigenvector_errataRandomMatrix (v : Fin 2 → ℝ)
    (i : Fin (Fintype.card (Fin 2))) :
    let u := (Matrix.symmUnitEigenvector (randomMatrix errataHopping v) i :
      EuclideanSpace ℝ (Fin 2))
    Matrix.symmEigenvalueInc (randomMatrix errataHopping v) i =
      (1 / 4 + v 0) * (u 0) ^ 2 + (1 / 4 + v 1) * (u 1) ^ 2 - (1 / 5 : ℝ) * u 0 * u 1 := by
  intro u
  let hA := isSymm_randomMatrix isSymm_errataHopping v
  have hsimple := hA.injective_eigenvalues_iff_strictMono_symmEigenvalueInc.mpr
    (strictMono_errataRandomMatrix v)
  have heig := hA.mulVec_symmUnitEigenvector hsimple i
  rw [← hA.symmEigenvalueInc_eq i] at heig
  have hsq : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
    simpa [Fin.sum_univ_two] using
      Matrix.sum_sq_symmUnitEigenvector (randomMatrix errataHopping v) i
  have h0 := congr_fun heig 0; have h1 := congr_fun heig 1
  simp only [randomMatrix_apply, errataHopping_apply, mulVec, dotProduct, Fin.sum_univ_two,
    Pi.smul_apply, smul_eq_mul, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero,
    add_zero] at h0 h1
  linear_combination (u 0) * h0.symm + (u 1) * h1.symm +
    Matrix.symmEigenvalueInc (randomMatrix errataHopping v) i * hsq.symm

/-- For every potential `v` with coordinates in `[1 / 5, 2 / 5]`, the spectrum of
`randomMatrix errataHopping v` lies inside `[0, 1]`. -/
theorem spectrum_errataRandomMatrix_subset_Icc {v : Fin 2 → ℝ}
    (hv : ∀ x : Fin 2, v x ∈ Set.Icc (1 / 5 : ℝ) (2 / 5)) :
    spectrum ℝ (randomMatrix errataHopping v) ⊆ Set.Icc (0 : ℝ) 1 := by
  rw [spectrum_randomMatrix_subset_Icc_iff isSymm_errataHopping]; intro i
  let u := (Matrix.symmUnitEigenvector (randomMatrix errataHopping v) i :
    EuclideanSpace ℝ (Fin 2))
  have hq := quadForm_symmUnitEigenvector_errataRandomMatrix v i
  have hsq : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
    simpa [Fin.sum_univ_two] using
      Matrix.sum_sq_symmUnitEigenvector (randomMatrix errataHopping v) i
  obtain ⟨hv0_lo, hv0_hi⟩ := hv 0; obtain ⟨hv1_lo, hv1_hi⟩ := hv 1
  have hsub : 0 ≤ (u 0 - u 1) ^ 2 := sq_nonneg _; have hadd : 0 ≤ (u 0 + u 1) ^ 2 := sq_nonneg _
  have hu0 : 0 ≤ (u 0) ^ 2 := sq_nonneg _; have hu1 : 0 ≤ (u 1) ^ 2 := sq_nonneg _
  exact ⟨by nlinarith, by nlinarith⟩

/-- Almost surely under `Measure.pi errataSiteLaw`, `spectrum ℝ (randomMatrix errataHopping v)`
lies in `[0, 1]`. -/
theorem ae_spectrum_errataRandomMatrix_subset_Icc :
    ∀ᵐ v ∂Measure.pi errataSiteLaw,
      spectrum ℝ (randomMatrix errataHopping v) ⊆ Set.Icc (0 : ℝ) 1 :=
  ae_pi_errataSiteLaw_mem_Icc.mono fun _ hv ↦ spectrum_errataRandomMatrix_subset_Icc hv

/-! ### 2. Counterexample 1: Singular Zeroed Resolvent at `v_0 = 0` and `-1` Sign Branch -/

/-- Unit diagonal vector `(√2)⁻¹ • (1, 1)` on the Euclidean unit sphere `UnitSphere (Fin 2)`. -/
noncomputable def diagPlusUnitVec : UnitSphere (Fin 2) :=
  ⟨(Real.sqrt 2)⁻¹ • WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))]
    have hsq : ‖(WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)) :
        EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hsq,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity))]⟩
theorem diagPlusUnitVec_def :
    (diagPlusUnitVec : EuclideanSpace ℝ (Fin 2)) =
      (Real.sqrt 2)⁻¹ • WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)) := by rfl
@[simp, grind =] theorem diagPlusUnitVec_apply (x : Fin 2) :
    (diagPlusUnitVec : EuclideanSpace ℝ (Fin 2)) x = (Real.sqrt 2)⁻¹ := by
  simp [diagPlusUnitVec_def]

/-- Every coordinate of `diagPlusUnitVec` is strictly positive, hence nonzero at site `0`. -/
theorem diagPlusUnitVec_zero_ne_zero :
    (diagPlusUnitVec : EuclideanSpace ℝ (Fin 2)) 0 ≠ 0 := by
  rw [diagPlusUnitVec_apply]; exact inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))

/-- At zero potential `v = 0`, `diagPlusUnitVec` is an eigenvector of `errataHopping` at
`3 / 20`. -/
theorem mulVec_errataRandomMatrix_zero_diagPlusUnitVec :
    randomMatrix errataHopping (extendPotential (x := (0 : Fin 2)) (fun _ ↦ (0 : ℝ)) 0) *ᵥ
        (diagPlusUnitVec : EuclideanSpace ℝ (Fin 2)).ofLp =
      (3 / 20 : ℝ) • (diagPlusUnitVec : EuclideanSpace ℝ (Fin 2)).ofLp := by
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- At `v = 0` and eigenvalue `3 / 20`, the zeroed matrix `zeroedMatrix ... - (3 / 20) • 1` has
determinant `0` and is genuinely non-invertible (`¬ IsUnit`). -/
theorem not_isUnit_zeroedMatrix_errataHopping_zero :
    ¬ IsUnit (zeroedMatrix errataHopping
        (extendPotential (x := (0 : Fin 2)) (fun _ ↦ (0 : ℝ)) 0) 0 - (3 / 20 : ℝ) • 1) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  simp [Matrix.det_fin_two]; norm_num

/-- Midpoint deleted potential `w ≡ 3 / 10` outside site `0`, inside `[1 / 5, 2 / 5]`. -/
noncomputable def errataMidDeleted : DeletedPotential (Fin 2) 0 := fun _ ↦ (3 / 10 : ℝ)
theorem errataMidDeleted_def :
    errataMidDeleted = fun _ : {y : Fin 2 // y ≠ 0} ↦ (3 / 10 : ℝ) := by rfl
@[simp, grind =] theorem errataMidDeleted_apply (y : {y : Fin 2 // y ≠ 0}) :
    errataMidDeleted y = 3 / 10 := by rfl

/-- The full potential `extendPotential errataMidDeleted (3 / 10)` lies in `[1 / 5, 2 / 5]^2`. -/
theorem extendPotential_errataMidDeleted_mem_Icc (x : Fin 2) :
    extendPotential errataMidDeleted (3 / 10 : ℝ) x ∈ Set.Icc (1 / 5 : ℝ) (2 / 5) := by
  fin_cases x <;> simp <;> norm_num

/-- At `v = (3 / 10, 3 / 10)`, `diagPlusUnitVec` is an eigenvector of `randomMatrix` at
`9 / 20`. -/
theorem mulVec_errataRandomMatrix_mid_diagPlusUnitVec :
    randomMatrix errataHopping (extendPotential errataMidDeleted (3 / 10 : ℝ)) *ᵥ
        (diagPlusUnitVec : EuclideanSpace ℝ (Fin 2)).ofLp =
      (9 / 20 : ℝ) • (diagPlusUnitVec : EuclideanSpace ℝ (Fin 2)).ofLp := by
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- At `w = errataMidDeleted` and `λ = 9 / 20`, the zeroed matrix `H_{v_0 = 0} - (9 / 20) I` has
determinant `-3 / 100 ≠ 0`, hence is strictly invertible (`IsUnit`). -/
theorem isUnit_zeroedMatrix_errataMidDeleted :
    IsUnit (zeroedMatrix errataHopping (extendPotential errataMidDeleted 0) 0 -
      (9 / 20 : ℝ) • 1) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  simp [Matrix.det_fin_two]; norm_num

/-- At `w = errataMidDeleted` and `λ = 9 / 20`, the secular coupling recovers `3 / 10`. -/
theorem secularCoupling_zeroedMatrix_errataMidDeleted :
    Matrix.secularCoupling
        (zeroedMatrix errataHopping (extendPotential errataMidDeleted 0) 0) 0 (9 / 20 : ℝ) =
      3 / 10 := by
  have heig := mulVec_errataRandomMatrix_mid_diagPlusUnitVec
  rw [randomMatrix_extendPotential_eq_zeroedMatrix_add_single] at heig
  exact (Matrix.eq_secularCoupling_of_add_single_mulVec_eq_smul
    isUnit_zeroedMatrix_errataMidDeleted heig).symm

/-- When `v_0 * φ_+(0) > 0` (`v_0 = 3 / 10`, `λ = 9 / 20`), the normalized resolvent vector equals
`-diagPlusUnitVec` rather than `+diagPlusUnitVec`. -/
theorem resolventUnitVec_zeroedMatrix_errataMidDeleted_eq_neg :
    Matrix.resolventUnitVec
        (zeroedMatrix errataHopping (extendPotential errataMidDeleted 0) 0) 0 (9 / 20 : ℝ) =
      -diagPlusUnitVec := by
  have heig := mulVec_errataRandomMatrix_mid_diagPlusUnitVec
  rw [randomMatrix_extendPotential_eq_zeroedMatrix_add_single] at heig
  have hsign := Matrix.coe_eq_neg_sign_smul_resolventUnitVec_of_add_single_mulVec_eq_smul
    isUnit_zeroedMatrix_errataMidDeleted heig
  have hpos : 0 < (3 / 10 : ℝ) * (diagPlusUnitVec : EuclideanSpace ℝ (Fin 2)) 0 := by
    rw [diagPlusUnitVec_apply]; positivity
  rw [Real.sign_of_pos hpos, neg_one_smul] at hsign
  exact Subtype.ext (by rw [coe_neg_sphere, hsign, neg_neg])

/-- At `w = errataMidDeleted` and `λ = 9 / 20`, `resolventUnitVec` differs from
`diagPlusUnitVec`. -/
theorem resolventUnitVec_zeroedMatrix_errataMidDeleted_ne :
    Matrix.resolventUnitVec
        (zeroedMatrix errataHopping (extendPotential errataMidDeleted 0) 0) 0 (9 / 20 : ℝ) ≠
      diagPlusUnitVec := by
  rw [resolventUnitVec_zeroedMatrix_errataMidDeleted_eq_neg]; intro heq
  have h0 := congrArg (fun u : UnitSphere (Fin 2) ↦ (u : EuclideanSpace ℝ (Fin 2)) 0) heq
  simp only [coe_neg_sphere, PiLp.neg_apply] at h0
  exact diagPlusUnitVec_zero_ne_zero (by linarith)

/-! ### 3. Counterexample 2: Positive-Quadrant Cap on a Positive-DOS Low-Energy Band -/

local instance instPolishSpaceUnitSphereFinTwo : PolishSpace (UnitSphere (Fin 2)) :=
  Metric.isClosed_sphere.polishSpace
local instance instStandardBorelSpaceUnitSphereFinTwo :
    StandardBorelSpace (UnitSphere (Fin 2)) := inferInstance
local instance instNonemptyUnitSphereFinTwo : Nonempty (UnitSphere (Fin 2)) := ⟨diagPlusUnitVec⟩

/-- Open positive-quadrant cap `{φ ∈ UnitSphere (Fin 2) | 0 < φ 0 ∧ 0 < φ 1}`. -/
def posQuadrantSphere : Set (UnitSphere (Fin 2)) :=
  {φ : UnitSphere (Fin 2) |
    0 < (φ : EuclideanSpace ℝ (Fin 2)) 0 ∧ 0 < (φ : EuclideanSpace ℝ (Fin 2)) 1}
theorem posQuadrantSphere_def :
    posQuadrantSphere = {φ : UnitSphere (Fin 2) |
      0 < (φ : EuclideanSpace ℝ (Fin 2)) 0 ∧ 0 < (φ : EuclideanSpace ℝ (Fin 2)) 1} := by rfl
@[simp, grind =] theorem mem_posQuadrantSphere_iff {φ : UnitSphere (Fin 2)} :
    φ ∈ posQuadrantSphere ↔
      0 < (φ : EuclideanSpace ℝ (Fin 2)) 0 ∧ 0 < (φ : EuclideanSpace ℝ (Fin 2)) 1 := by rfl

/-- `posQuadrantSphere` is an open subset of `UnitSphere (Fin 2)`. -/
theorem isOpen_posQuadrantSphere : IsOpen posQuadrantSphere :=
  (isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)).inter
    (isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val))

/-- `posQuadrantSphere` is Borel-measurable. -/
theorem measurableSet_posQuadrantSphere : MeasurableSet posQuadrantSphere :=
  isOpen_posQuadrantSphere.measurableSet

/-- Low-energy spectral band `{λ ∈ [0, 1] | 9 / 25 < λ < 2 / 5}`. -/
def lowEnergyBand : Set (Set.Icc (0 : ℝ) 1) :=
  {lam : Set.Icc (0 : ℝ) 1 | (9 / 25 : ℝ) < lam.1 ∧ lam.1 < (2 / 5 : ℝ)}
theorem lowEnergyBand_def :
    lowEnergyBand = {lam : Set.Icc (0 : ℝ) 1 | (9 / 25 : ℝ) < lam.1 ∧ lam.1 < (2 / 5 : ℝ)} := by
  rfl
@[simp, grind =] theorem mem_lowEnergyBand_iff {lam : Set.Icc (0 : ℝ) 1} :
    lam ∈ lowEnergyBand ↔ (9 / 25 : ℝ) < lam.1 ∧ lam.1 < (2 / 5 : ℝ) := by rfl

/-- `lowEnergyBand` is open in `Set.Icc (0 : ℝ) 1`. -/
theorem isOpen_lowEnergyBand : IsOpen lowEnergyBand :=
  (isOpen_lt continuous_const continuous_subtype_val).inter
    (isOpen_lt continuous_subtype_val continuous_const)

/-- `lowEnergyBand` is Borel-measurable in `Set.Icc (0 : ℝ) 1`. -/
theorem measurableSet_lowEnergyBand : MeasurableSet lowEnergyBand :=
  isOpen_lowEnergyBand.measurableSet

private lemma dosMeasure_lowEnergyBand_eq :
    dosMeasure errataHopping errataSiteLaw lowEnergyBand =
      (Fintype.card (Fin 2) : ℝ≥0∞)⁻¹ * ∫⁻ v, ∑ i : Fin (Fintype.card (Fin 2)),
        lowEnergyBand.indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ≥0∞)
          (clampUnit (Matrix.symmEigenvalueInc (randomMatrix errataHopping v) i))
        ∂Measure.pi errataSiteLaw := by
  rw [← lintegral_indicator_one measurableSet_lowEnergyBand]
  exact lintegral_dosMeasure errataHopping errataSiteLaw
    (g := lowEnergyBand.indicator 1) (measurable_const.indicator measurableSet_lowEnergyBand)

private lemma lowerEigenvalue_mem_lowEnergyBand_of_Ioo {v : Fin 2 → ℝ}
    (hv : ∀ x : Fin 2, v x ∈ Set.Ioo (11 / 50 : ℝ) (6 / 25)) :
    clampUnit (Matrix.symmEigenvalueInc (randomMatrix errataHopping v) 0) ∈ lowEnergyBand := by
  let A := randomMatrix errataHopping v
  let hA := isSymm_randomMatrix isSymm_errataHopping v
  let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  obtain ⟨hv0_lo, hv0_hi⟩ := hv 0; obtain ⟨hv1_lo, hv1_hi⟩ := hv 1
  have hlo : (9 / 25 : ℝ) < Matrix.symmEigenvalueInc A 0 := by
    let u := (Matrix.symmUnitEigenvector A 0 : EuclideanSpace ℝ (Fin 2))
    have hq := quadForm_symmUnitEigenvector_errataRandomMatrix v 0
    have hsq : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
      simpa [Fin.sum_univ_two] using Matrix.sum_sq_symmUnitEigenvector A 0
    have hsub : 0 ≤ (u 0 - u 1) ^ 2 := sq_nonneg _
    have hu0 : 0 ≤ (u 0) ^ 2 := sq_nonneg _; have hu1 : 0 ≤ (u 1) ^ 2 := sq_nonneg _
    nlinarith
  have hhi : Matrix.symmEigenvalueInc A 0 < 2 / 5 := by
    let x₁ : Fin 2 → ℝ := fun _ ↦ 1
    have hx₁ : x₁ ≠ 0 := fun h ↦ by simpa [x₁] using congr_fun h 0
    have hray := hH.eigenvaluesInc_zero_le_rayleighQuotient hx₁
    rw [← hA.symmEigenvalueInc_eq ⟨0, Fintype.card_pos⟩] at hray
    have hval : Matrix.rayleighQuotient A x₁ = (3 / 10 + v 0 + v 1) / 2 := by
      rw [Matrix.rayleighQuotient_def]; simp [A, x₁, mulVec, dotProduct, Fin.sum_univ_two]; ring
    change Matrix.symmEigenvalueInc A ⟨0, Fintype.card_pos⟩ < 2 / 5; linarith
  have hIcc : Matrix.symmEigenvalueInc A 0 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [mem_lowEnergyBand_iff, clampUnit_coe_of_mem hIcc]; exact ⟨hlo, hhi⟩

/-- The density of states `dosMeasure errataHopping errataSiteLaw` assigns strictly positive mass
to `lowEnergyBand`. -/
theorem dosMeasure_lowEnergyBand_pos :
    0 < dosMeasure errataHopping errataSiteLaw lowEnergyBand := by
  let R : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ Set.Ioo (11 / 50 : ℝ) (6 / 25)
  have hR_meas : MeasurableSet R := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hR_pos : 0 < (Measure.pi errataSiteLaw) R := by
    rw [Measure.pi_pi]
    have hcoord : ∀ x : Fin 2, 0 < errataSiteLaw x (Set.Ioo (11 / 50 : ℝ) (6 / 25)) := fun x ↦ by
      rw [errataSiteLaw_apply, TauCeti.Probability.uniformMeasure_apply,
        Set.inter_eq_left.mpr (Set.Ioo_subset_Ioc_self.trans
          (Set.Ioc_subset_Ioc (by norm_num) (by norm_num))),
        Real.volume_Ioo]
      exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
        (ne_of_gt (ENNReal.ofReal_pos.mpr (by norm_num)))
    rw [Fin.prod_univ_two]; exact ENNReal.mul_pos (ne_of_gt (hcoord 0)) (ne_of_gt (hcoord 1))
  rw [dosMeasure_lowEnergyBand_eq]
  have hle : R.indicator 1 ≤ fun v : Fin 2 → ℝ ↦ ∑ i : Fin (Fintype.card (Fin 2)),
      lowEnergyBand.indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ≥0∞)
        (clampUnit (Matrix.symmEigenvalueInc (randomMatrix errataHopping v) i)) := by
    intro v; by_cases hv : v ∈ R
    · have hmem := lowerEigenvalue_mem_lowEnergyBand_of_Ioo fun x ↦ hv x (Set.mem_univ x)
      calc R.indicator (1 : (Fin 2 → ℝ) → ℝ≥0∞) v = 1 := Set.indicator_of_mem hv _
        _ = lowEnergyBand.indicator 1
              (clampUnit (Matrix.symmEigenvalueInc (randomMatrix errataHopping v) 0)) :=
            (Set.indicator_of_mem hmem 1).symm
        _ ≤ _ := Finset.single_le_sum
              (f := fun i : Fin (Fintype.card (Fin 2)) ↦ lowEnergyBand.indicator 1
                (clampUnit (Matrix.symmEigenvalueInc (randomMatrix errataHopping v) i)))
              (fun _ _ ↦ zero_le) (Finset.mem_univ 0)
    · simp [hv]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    (ne_of_gt (lt_of_lt_of_le (by rwa [lintegral_indicator_one hR_meas]) (lintegral_mono hle)))

/-- For every `lam ∈ lowEnergyBand`, site `x : Fin 2`, and deleted potential `w` in
`[1 / 5, 2 / 5]`, the zeroed matrix `zeroedMatrix ... - lam • 1` is invertible and both
coordinates of `resolventUnitVec` are strictly negative. -/
theorem resolventUnitVec_neg_of_lowEnergyBand {lam : Set.Icc (0 : ℝ) 1}
    (hlam : lam ∈ lowEnergyBand) (x : Fin 2) {w : DeletedPotential (Fin 2) x}
    (hw : ∀ y : {y : Fin 2 // y ≠ x}, w y ∈ Set.Icc (1 / 5 : ℝ) (2 / 5)) :
    IsUnit (zeroedMatrix errataHopping (extendPotential w 0) x - lam.1 • 1) ∧
      (Matrix.resolventUnitVec
        (zeroedMatrix errataHopping (extendPotential w 0) x) x lam.1 :
          EuclideanSpace ℝ (Fin 2)) 0 < 0 ∧
      (Matrix.resolventUnitVec
        (zeroedMatrix errataHopping (extendPotential w 0) x) x lam.1 :
          EuclideanSpace ℝ (Fin 2)) 1 < 0 := by
  let B := zeroedMatrix errataHopping (extendPotential w 0) x
  let M := B - lam.1 • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  obtain ⟨hlam_lo, hlam_hi⟩ := hlam
  have hx01 : x = 0 ∨ x = 1 := by fin_cases x <;> simp
  have hdet_lt : M.det < 0 := by
    rcases hx01 with rfl | rfl
    · obtain ⟨hw_lo, _⟩ := hw ⟨1, by decide⟩
      have hd : M.det = (1 / 4 - lam.1) * (1 / 4 + w ⟨1, by decide⟩ - lam.1) - 1 / 100 := by
        simp [M, B, Matrix.det_fin_two]; ring
      rw [hd]; nlinarith
    · obtain ⟨hw_lo, _⟩ := hw ⟨0, by decide⟩
      have hd : M.det = (1 / 4 + w ⟨0, by decide⟩ - lam.1) * (1 / 4 - lam.1) - 1 / 100 := by
        simp [M, B, Matrix.det_fin_two]; ring
      rw [hd]; nlinarith
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet_lt.ne)
  let c := Matrix.resolventColVec B x lam.1
  have hMc : M *ᵥ c.ofLp = Pi.single x (1 : ℝ) := by
    rw [congrArg WithLp.ofLp (Matrix.resolventColVec_def B x lam.1), Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hu), Matrix.one_mulVec]
  have hc_neg : c 0 < 0 ∧ c 1 < 0 := by
    have h0 := congr_fun hMc 0; have h1 := congr_fun hMc 1
    rcases hx01 with rfl | rfl
    · obtain ⟨hw_lo, _⟩ := hw ⟨1, by decide⟩
      simp [M, B, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1; norm_num at h0 h1
      have hc1 : c.ofLp 1 < 0 := by
        by_contra! hc1_ge; have : 0 ≤ c.ofLp 0 := by nlinarith
        nlinarith
      exact ⟨by nlinarith, hc1⟩
    · obtain ⟨hw_lo, _⟩ := hw ⟨0, by decide⟩
      simp [M, B, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1; norm_num at h0 h1
      have hc0 : c.ofLp 0 < 0 := by
        by_contra! hc0_ge; have : 0 ≤ c.ofLp 1 := by nlinarith
        nlinarith
      exact ⟨hc0, by nlinarith⟩
  have hnorm : 0 < ‖c‖⁻¹ := inv_pos.mpr (Matrix.norm_resolventColVec_pos_of_isUnit hu)
  have hunit := Matrix.resolventUnitVec_coe_of_isUnit (x := x) hu
  refine ⟨hu, ?_, ?_⟩
  · have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hunit
    simp only [PiLp.smul_apply, smul_eq_mul] at hcoord
    rw [hcoord]; exact mul_neg_of_pos_of_neg hnorm hc_neg.1
  · have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hunit
    simp only [PiLp.smul_apply, smul_eq_mul] at hcoord
    rw [hcoord]; exact mul_neg_of_pos_of_neg hnorm hc_neg.2

/-- For every `lam ∈ lowEnergyBand` and every site `x : Fin 2`, the unsymmetrized deleted-site
resolvent numerator on `posQuadrantSphere` vanishes identically. -/
theorem unsymm_eigenvector_numerator_eq_zero {lam : Set.Icc (0 : ℝ) 1}
    (hlam : lam ∈ lowEnergyBand) (x : Fin 2) :
    ∫⁻ w, posQuadrantSphere.indicator 1
        (Matrix.resolventUnitVec (zeroedMatrix errataHopping (extendPotential w 0) x) x lam.1) *
      (errataSiteLaw x).rnDeriv volume
        (((lam.1 • 1 - zeroedMatrix errataHopping (extendPotential w 0) x)⁻¹ x x)⁻¹)
      ∂deletedLaw errataSiteLaw x = 0 := by
  have hae : (fun w : DeletedPotential (Fin 2) x ↦
      posQuadrantSphere.indicator (1 : UnitSphere (Fin 2) → ℝ≥0∞)
        (Matrix.resolventUnitVec (zeroedMatrix errataHopping (extendPotential w 0) x) x lam.1) *
      (errataSiteLaw x).rnDeriv volume
        (((lam.1 • 1 - zeroedMatrix errataHopping (extendPotential w 0) x)⁻¹ x x)⁻¹)) =ᵐ[
          deletedLaw errataSiteLaw x] fun _ ↦ 0 := by
    filter_upwards [ae_deletedLaw_errataSiteLaw_mem_Icc x] with w hw
    have hnot : Matrix.resolventUnitVec
        (zeroedMatrix errataHopping (extendPotential w 0) x) x lam.1 ∉ posQuadrantSphere := by
      rw [mem_posQuadrantSphere_iff, not_and_or]
      exact Or.inl (not_lt.mpr (resolventUnitVec_neg_of_lowEnergyBand hlam x hw).2.1.le)
    rw [Set.indicator_of_notMem hnot, zero_mul]
  rw [lintegral_congr_ae hae, lintegral_zero]

private lemma indicator_posQuadrantSphere_add_neg_eq_one {v : Fin 2 → ℝ}
    (hv : ∀ x : Fin 2, v x ∈ Set.Icc (1 / 5 : ℝ) (2 / 5)) (i : Fin (Fintype.card (Fin 2)))
    (hlam : Matrix.symmEigenvalueInc (randomMatrix errataHopping v) i < 2 / 5) :
    let u := Matrix.symmUnitEigenvector (randomMatrix errataHopping v) i
    posQuadrantSphere.indicator (1 : UnitSphere (Fin 2) → ℝ≥0∞) u +
      posQuadrantSphere.indicator 1 (-u) = 1 := by
  intro u
  let hA := isSymm_randomMatrix isSymm_errataHopping v
  have hsimple := hA.injective_eigenvalues_iff_strictMono_symmEigenvalueInc.mpr
    (strictMono_errataRandomMatrix v)
  have heig := congr_fun (hA.mulVec_symmUnitEigenvector hsimple i) 0
  rw [← hA.symmEigenvalueInc_eq i] at heig
  simp only [randomMatrix_apply, errataHopping_apply, mulVec, dotProduct, Fin.sum_univ_two,
    Pi.smul_apply, smul_eq_mul, ↓reduceIte, Fin.isValue, zero_ne_one, add_zero] at heig
  change (1 / 4 + v 0) * (u : EuclideanSpace ℝ (Fin 2)) 0 +
      -1 / 10 * (u : EuclideanSpace ℝ (Fin 2)) 1 =
    Matrix.symmEigenvalueInc (randomMatrix errataHopping v) i *
      (u : EuclideanSpace ℝ (Fin 2)) 0 at heig
  have hsq : ((u : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 +
      ((u : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 = 1 := by
    simpa [Fin.sum_univ_two] using
      Matrix.sum_sq_symmUnitEigenvector (randomMatrix errataHopping v) i
  obtain ⟨hv0_lo, _⟩ := hv 0
  have hne0 : (u : EuclideanSpace ℝ (Fin 2)) 0 ≠ 0 := by
    intro hz; rw [hz] at hsq
    have h1z : (u : EuclideanSpace ℝ (Fin 2)).ofLp 1 = 0 := by
      have hz' : (u : EuclideanSpace ℝ (Fin 2)).ofLp 0 = 0 := hz; rw [hz'] at heig; linarith
    change (u : EuclideanSpace ℝ (Fin 2)) 1 = 0 at h1z; rw [h1z] at hsq; norm_num at hsq
  rcases lt_or_gt_of_ne hne0 with hneg | hpos
  · have hneg1 : (u : EuclideanSpace ℝ (Fin 2)) 1 < 0 := by nlinarith
    have hu_not : u ∉ posQuadrantSphere := fun h ↦ (not_lt_of_gt h.1) hneg
    have hnu_mem : -u ∈ posQuadrantSphere := by
      rw [mem_posQuadrantSphere_iff, coe_neg_sphere]
      simp only [PiLp.neg_apply, Left.neg_pos_iff]; exact ⟨hneg, hneg1⟩
    rw [Set.indicator_of_notMem hu_not, Set.indicator_of_mem hnu_mem]; simp
  · have hpos1 : 0 < (u : EuclideanSpace ℝ (Fin 2)) 1 := by nlinarith
    have hu_mem : u ∈ posQuadrantSphere := ⟨hpos, hpos1⟩
    have hnu_not : -u ∉ posQuadrantSphere := by
      rw [mem_posQuadrantSphere_iff, coe_neg_sphere]
      simp only [PiLp.neg_apply]; exact fun h ↦ by linarith [h.1]
    rw [Set.indicator_of_mem hu_mem, Set.indicator_of_notMem hnu_not]; simp

/-- Integrating the regular conditional probability `condKernel lam posQuadrantSphere` of
`eigenpairLaw` over `lowEnergyBand` yields `(1 / 2) * dosMeasure ... lowEnergyBand`. -/
theorem setLIntegral_condKernel_posQuadrantSphere_lowEnergyBand :
    ∫⁻ lam in lowEnergyBand,
        ((eigenpairLaw errataHopping errataSiteLaw).condKernel lam) posQuadrantSphere
      ∂dosMeasure errataHopping errataSiteLaw =
      (2 : ℝ≥0∞)⁻¹ * dosMeasure errataHopping errataSiteLaw lowEnergyBand := by
  have hcomp : ∫⁻ lam in lowEnergyBand,
      ((eigenpairLaw errataHopping errataSiteLaw).condKernel lam) posQuadrantSphere
      ∂dosMeasure errataHopping errataSiteLaw =
      (eigenpairLaw errataHopping errataSiteLaw) (lowEnergyBand ×ˢ posQuadrantSphere) := by
    rw [← eigenpairLaw_fst errataHopping errataSiteLaw,
      ← Measure.compProd_apply_prod measurableSet_lowEnergyBand measurableSet_posQuadrantSphere,
      Measure.disintegrate]
  rw [hcomp]
  let E : Set (Set.Icc (0 : ℝ) 1 × UnitSphere (Fin 2)) := lowEnergyBand ×ˢ posQuadrantSphere
  have hE : MeasurableSet E := measurableSet_lowEnergyBand.prod measurableSet_posQuadrantSphere
  have heig_int : (eigenpairLaw errataHopping errataSiteLaw) E =
      ∫⁻ ω, E.indicator (1 : Set.Icc (0 : ℝ) 1 × UnitSphere (Fin 2) → ℝ≥0∞) (ω.2.1, ω.2.2.1)
        ∂mu1 errataHopping errataSiteLaw := by
    rw [← lintegral_indicator_one hE]
    exact lintegral_eigenpairLaw_eq_lintegral_mu1 errataHopping errataSiteLaw
      (g := E.indicator 1) (measurable_const.indicator hE)
  change (eigenpairLaw errataHopping errataSiteLaw) E = _
  rw [heig_int, lintegral_mu1 errataHopping errataSiteLaw
      (f := fun ω : Omega (Fin 2) ↦ E.indicator 1 (ω.2.1, ω.2.2.1))
      ((measurable_const.indicator hE).comp ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd))))]
  have hae : (fun v : Fin 2 → ℝ ↦ ∑ i : Fin (Fintype.card (Fin 2)), ∑ xStar : Fin 2,
      (2 : ℝ≥0∞)⁻¹ * (E.indicator 1
          (clampUnit (Matrix.symmEigenvalueInc (randomMatrix errataHopping v) i),
            Matrix.symmUnitEigenvector (randomMatrix errataHopping v) i) +
        E.indicator 1
          (clampUnit (Matrix.symmEigenvalueInc (randomMatrix errataHopping v) i),
            -Matrix.symmUnitEigenvector (randomMatrix errataHopping v) i)) *
        ENNReal.ofReal
          (((Matrix.symmUnitEigenvector (randomMatrix errataHopping v) i :
            EuclideanSpace ℝ (Fin 2)) xStar) ^ 2)) =ᵐ[Measure.pi errataSiteLaw]
      fun v : Fin 2 → ℝ ↦ (2 : ℝ≥0∞)⁻¹ * ∑ i : Fin (Fintype.card (Fin 2)),
        lowEnergyBand.indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ≥0∞)
          (clampUnit (Matrix.symmEigenvalueInc (randomMatrix errataHopping v) i)) := by
    filter_upwards [ae_pi_errataSiteLaw_mem_Icc] with v hv
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [← Finset.mul_sum]
    have hsq1 : (∑ xStar : Fin 2, ENNReal.ofReal
        (((Matrix.symmUnitEigenvector (randomMatrix errataHopping v) i :
          EuclideanSpace ℝ (Fin 2)) xStar) ^ 2)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _),
        Matrix.sum_sq_symmUnitEigenvector, ENNReal.ofReal_one]
    rw [hsq1, mul_one]; refine congrArg ((2 : ℝ≥0∞)⁻¹ * ·) ?_
    let lam_i := clampUnit (Matrix.symmEigenvalueInc (randomMatrix errataHopping v) i)
    by_cases hmem : lam_i ∈ lowEnergyBand
    · have hIcc : Matrix.symmEigenvalueInc (randomMatrix errataHopping v) i ∈ Set.Icc (0 : ℝ) 1 :=
        (spectrum_randomMatrix_subset_Icc_iff isSymm_errataHopping v).mp
          (spectrum_errataRandomMatrix_subset_Icc hv) i
      have hlt : Matrix.symmEigenvalueInc (randomMatrix errataHopping v) i < 2 / 5 := by
        have h2 := hmem.2
        rwa [show lam_i.1 = Matrix.symmEigenvalueInc (randomMatrix errataHopping v) i from
          clampUnit_coe_of_mem hIcc] at h2
      have hind : ∀ φ : UnitSphere (Fin 2),
          E.indicator (1 : Set.Icc (0 : ℝ) 1 × UnitSphere (Fin 2) → ℝ≥0∞) (lam_i, φ) =
            posQuadrantSphere.indicator 1 φ := fun φ ↦ by
        by_cases hφ : φ ∈ posQuadrantSphere
        · have hp : (lam_i, φ) ∈ E := ⟨hmem, hφ⟩
          rw [Set.indicator_of_mem hp, Set.indicator_of_mem hφ]; rfl
        · have hp : (lam_i, φ) ∉ E := fun h ↦ hφ h.2
          rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hφ]
      rw [hind, hind, Set.indicator_of_mem hmem, Pi.one_apply,
        indicator_posQuadrantSphere_add_neg_eq_one hv i hlt]
    · have hnot1 : (lam_i, Matrix.symmUnitEigenvector (randomMatrix errataHopping v) i) ∉ E :=
        fun h ↦ hmem h.1
      have hnot2 : (lam_i, -Matrix.symmUnitEigenvector (randomMatrix errataHopping v) i) ∉ E :=
        fun h ↦ hmem h.1
      rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2,
        Set.indicator_of_notMem hmem, add_zero]
  rw [lintegral_congr_ae hae, lintegral_const_mul' _ _ (by norm_num), ← mul_assoc,
    mul_comm (Fintype.card (Fin 2) : ℝ≥0∞)⁻¹ (2 : ℝ≥0∞)⁻¹, mul_assoc,
    ← dosMeasure_lowEnergyBand_eq]

/-- The integrated conditional probability of `posQuadrantSphere` over `lowEnergyBand` is strictly
positive. -/
theorem setLIntegral_condKernel_posQuadrantSphere_lowEnergyBand_pos :
    0 < ∫⁻ lam in lowEnergyBand,
        ((eigenpairLaw errataHopping errataSiteLaw).condKernel lam) posQuadrantSphere
      ∂dosMeasure errataHopping errataSiteLaw := by
  rw [setLIntegral_condKernel_posQuadrantSphere_lowEnergyBand]
  exact ENNReal.mul_pos (by norm_num) (ne_of_gt dosMeasure_lowEnergyBand_pos)

/-- The unsymmetrized conditional eigenvector formula fails on a set of positive `dosMeasure` for
the non-symmetric spherical cap `posQuadrantSphere` under any normalizing prefactor `D`. -/
theorem not_ae_condKernel_eq_unsymm_formula (D : Set.Icc (0 : ℝ) 1 → ℝ≥0∞) :
    ¬ ∀ᵐ lam ∂dosMeasure errataHopping errataSiteLaw,
      ((eigenpairLaw errataHopping errataSiteLaw).condKernel lam) posQuadrantSphere =
        D lam * ∑ x : Fin 2, ∫⁻ w,
          posQuadrantSphere.indicator 1
            (Matrix.resolventUnitVec
              (zeroedMatrix errataHopping (extendPotential w 0) x) x lam.1) *
          (errataSiteLaw x).rnDeriv volume
            (((lam.1 • 1 - zeroedMatrix errataHopping (extendPotential w 0) x)⁻¹ x x)⁻¹)
          ∂deletedLaw errataSiteLaw x := by
  intro hae
  have hae_band : (fun lam : Set.Icc (0 : ℝ) 1 ↦
      ((eigenpairLaw errataHopping errataSiteLaw).condKernel lam) posQuadrantSphere) =ᵐ[
        (dosMeasure errataHopping errataSiteLaw).restrict lowEnergyBand] fun _ ↦ 0 := by
    filter_upwards [ae_restrict_of_ae hae,
      ae_restrict_mem measurableSet_lowEnergyBand] with lam hlam hmem
    rw [hlam, Fin.sum_univ_two, unsymm_eigenvector_numerator_eq_zero hmem 0,
      unsymm_eigenvector_numerator_eq_zero hmem 1, add_zero, mul_zero]
  have hzero : ∫⁻ lam in lowEnergyBand,
      ((eigenpairLaw errataHopping errataSiteLaw).condKernel lam) posQuadrantSphere
      ∂dosMeasure errataHopping errataSiteLaw = 0 := by
    rw [lintegral_congr_ae hae_band, lintegral_zero]
  exact (ne_of_gt setLIntegral_condKernel_posQuadrantSphere_lowEnergyBand_pos) hzero

/-- Specialization of `not_ae_condKernel_eq_unsymm_formula` to the density-of-states Radon–Nikodym
prefactor `(|Λ| * dν / dλ)⁻¹`. -/
theorem not_ae_condKernel_eq_unsymm_dosRnDeriv_formula :
    ¬ ∀ᵐ lam ∂dosMeasure errataHopping errataSiteLaw,
      ((eigenpairLaw errataHopping errataSiteLaw).condKernel lam) posQuadrantSphere =
        ((Fintype.card (Fin 2) : ℝ≥0∞) *
          (dosMeasure errataHopping errataSiteLaw).rnDeriv
            (volume : Measure unitInterval) lam)⁻¹ *
        ∑ x : Fin 2, ∫⁻ w,
          posQuadrantSphere.indicator 1
            (Matrix.resolventUnitVec
              (zeroedMatrix errataHopping (extendPotential w 0) x) x lam.1) *
          (errataSiteLaw x).rnDeriv volume
            (((lam.1 • 1 - zeroedMatrix errataHopping (extendPotential w 0) x)⁻¹ x x)⁻¹)
          ∂deletedLaw errataSiteLaw x :=
  not_ae_condKernel_eq_unsymm_formula _

end Papers.arxiv_2406_07035
