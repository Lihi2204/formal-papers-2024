module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Ao Chen, Chenghong Zhu, Keming He,
   Yingjian Liu, Xin Wang, "Hypothesis testing of symmetry in quantum dynamics",
   arXiv:2411.14292 (v2), https://arxiv.org/abs/2411.14292. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Algebra.Quaternion.ComplexMatrix
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup

import PaperLib.RepresentationTheory.ClassicalGroups.SpecialUnitaryIntegration
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet
import TauCeti.Topology.Algebra.Quaternion.Unitary

/-!
# SU(2) Pauli Sphere Expansion and Haar Integral Reduction

Formalizes the Pauli sphere parametrization of $\mathrm{SU}(2)$ by $S^3 \subset \mathbb{R}^4$,
identification of the normalized Haar measure on $\mathrm{SU}(2)$ with the uniform measure on
$S^3$, reduction of phase-invariant $\mathrm{U}(2)$ Haar moments to $S^3$, and reduction of
paired-square $S^3$ integrals to weighted $S^1$, $[0, 2\pi]$, and $[0, 1]$ integrals.

## Main declarations

* **Pauli expansion and $S^3 \simeq_t \mathrm{SU}(2)$**: `pauliExpansionMat`,
  `pauliExpansionMat_def`, `pauliExpansionMat_apply_zero_zero`, `pauliExpansionMat_apply_zero_one`,
  `pauliExpansionMat_apply_one_zero`, `pauliExpansionMat_apply_one_one`,
  `pauliExpansionMat_eq_toComplexMatrix`, `pauliExpansionMat_mem_specialUnitaryGroup`,
  `su2OfSphere`, `coe_su2OfSphere_apply`, `su2OfSphereHomeomorph`, `su2OfSphereHomeomorph_apply`,
  `continuous_su2OfSphere`, `su2OfSphere_bijective`.
* **Haar identification and $\mathrm{U}(2)$ moments**: `map_su2OfSphere_uniformSphereMeasure`,
  `integral_haarProb_su2_eq_uniformSphere`, `integral_haarProb_u2_abs_sq_pow_eq_uniformSphere`.
* **$S^3$ integral reduction**: `circleSpherePoint`, `coe_circleSpherePoint`,
  `integral_uniformSphere2_eq_intervalIntegral`, `integral_uniformSphere4_pair_eq_intervalIntegral`,
  `integral_uniformSphere4_pair_02_eq_intervalIntegral`,
  `integral_uniformSphere4_pair_03_eq_intervalIntegral`,
  `half_integral_cos_sq_sin_sq_mul_abs_eq_intervalIntegral`, `su2_sphere_integral_eq`,
  `integral_uniformSphere4_pair_02_eq_uniformSphere2`,
  `integral_uniformSphere4_pair_03_eq_uniformSphere2`, `su2_sphere_integral_mvPolynomial`,
  `intervalIntegral_pow_mul_one_sub_pow`.

## Source correspondence

From `arXiv:2411.14292v2` (`PRA_v2.tex`, Appendix):
* `\label{prop:SU2_expansion}` (Eqs. (S23)–(S25)): `pauliExpansionMat`, `su2OfSphere`,
  `su2OfSphereHomeomorph`, `map_su2OfSphere_uniformSphereMeasure`,
  `integral_haarProb_su2_eq_uniformSphere`, `integral_haarProb_u2_abs_sq_pow_eq_uniformSphere`.
* `\label{lem:SU2_integral}` (Eq. (S26)): `integral_uniformSphere4_pair_eq_intervalIntegral`,
  `integral_uniformSphere4_pair_02_eq_intervalIntegral`,
  `integral_uniformSphere4_pair_03_eq_intervalIntegral`,
  `half_integral_cos_sq_sin_sq_mul_abs_eq_intervalIntegral`,
  `integral_uniformSphere2_eq_intervalIntegral`, `su2_sphere_integral_eq`,
  `integral_uniformSphere4_pair_02_eq_uniformSphere2`,
  `integral_uniformSphere4_pair_03_eq_uniformSphere2`, `su2_sphere_integral_mvPolynomial`,
  `intervalIntegral_pow_mul_one_sub_pow`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_14292

open MeasureTheory Metric Real
open scoped InnerProductSpace Matrix Quaternion

/-! ### 1. Pauli expansion of `SU(2)` and the homeomorphism `S³ ≃ₜ SU(2)` -/

section PauliExpansion

/-- The Pauli matrix expansion $p_0 I + i p_1 X + i p_2 Y + i p_3 Z$ associated to
$p = (p_0, p_1, p_2, p_3) \in \mathbb{R}^4$. -/
def pauliExpansionMat (p : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 2) (Fin 2) ℂ :=
  (p 0 : ℂ) • 1 + (Complex.I * (p 1 : ℂ)) • QuantumInformation.pauliXMat.map Complex.ofReal +
    (Complex.I * (p 2 : ℂ)) • QuantumInformation.pauliYMat +
    (Complex.I * (p 3 : ℂ)) • QuantumInformation.pauliZMat.map Complex.ofReal

/-- Definitional unfolding of `pauliExpansionMat`. -/
theorem pauliExpansionMat_def (p : EuclideanSpace ℝ (Fin 4)) :
    pauliExpansionMat p =
      (p 0 : ℂ) • 1 + (Complex.I * (p 1 : ℂ)) • QuantumInformation.pauliXMat.map Complex.ofReal +
        (Complex.I * (p 2 : ℂ)) • QuantumInformation.pauliYMat +
        (Complex.I * (p 3 : ℂ)) • QuantumInformation.pauliZMat.map Complex.ofReal := by
  rfl

/-- The `(0, 0)` entry of `pauliExpansionMat p` is `p 0 + i * p 3`. -/
@[simp, grind =]
theorem pauliExpansionMat_apply_zero_zero (p : EuclideanSpace ℝ (Fin 4)) :
    pauliExpansionMat p 0 0 = (p 0 : ℂ) + Complex.I * (p 3 : ℂ) := by
  simp [pauliExpansionMat_def]

/-- The `(0, 1)` entry of `pauliExpansionMat p` is `p 2 + i * p 1`. -/
@[simp, grind =]
theorem pauliExpansionMat_apply_zero_one (p : EuclideanSpace ℝ (Fin 4)) :
    pauliExpansionMat p 0 1 = (p 2 : ℂ) + Complex.I * (p 1 : ℂ) := by
  simp only [pauliExpansionMat_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.map_apply, smul_eq_mul, QuantumInformation.pauliXMat_apply_zero_one,
    QuantumInformation.pauliYMat_apply_zero_one, QuantumInformation.pauliZMat_apply_zero_one,
    zero_ne_one, ↓reduceIte, mul_zero, zero_add, Complex.ofReal_one, mul_one,
    Complex.ofReal_zero, add_zero]
  linear_combination -(p 2 : ℂ) * Complex.I_sq

/-- The `(1, 0)` entry of `pauliExpansionMat p` is `-p 2 + i * p 1`. -/
@[simp, grind =]
theorem pauliExpansionMat_apply_one_zero (p : EuclideanSpace ℝ (Fin 4)) :
    pauliExpansionMat p 1 0 = -(p 2 : ℂ) + Complex.I * (p 1 : ℂ) := by
  simp only [pauliExpansionMat_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.map_apply, smul_eq_mul, QuantumInformation.pauliXMat_apply_one_zero,
    QuantumInformation.pauliYMat_apply_one_zero, QuantumInformation.pauliZMat_apply_one_zero,
    one_ne_zero, ↓reduceIte, mul_zero, zero_add, Complex.ofReal_one, mul_one,
    Complex.ofReal_zero, add_zero]
  linear_combination (p 2 : ℂ) * Complex.I_sq

/-- The `(1, 1)` entry of `pauliExpansionMat p` is `p 0 - i * p 3`. -/
@[simp, grind =]
theorem pauliExpansionMat_apply_one_one (p : EuclideanSpace ℝ (Fin 4)) :
    pauliExpansionMat p 1 1 = (p 0 : ℂ) - Complex.I * (p 3 : ℂ) := by
  simp [pauliExpansionMat_def, sub_eq_add_neg]

/-- The Pauli matrix expansion of `(p₀, p₁, p₂, p₃)` agrees with `Quaternion.toComplexMatrix`
evaluated at `⟨p₀, p₃, p₂, p₁⟩`. -/
theorem pauliExpansionMat_eq_toComplexMatrix (p : EuclideanSpace ℝ (Fin 4)) :
    pauliExpansionMat p = Quaternion.toComplexMatrix ⟨p 0, p 3, p 2, p 1⟩ := by
  rw [Quaternion.toComplexMatrix_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_comm]

private def pauliQuaternionEquiv : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (1 : Fin 4) 3)).trans
    Quaternion.linearIsometryEquivTuple.symm

private theorem pauliQuaternionEquiv_apply (p : EuclideanSpace ℝ (Fin 4)) :
    pauliQuaternionEquiv p = ⟨p 0, p 3, p 2, p 1⟩ := by
  ext <;> simp [pauliQuaternionEquiv, Equiv.swap_apply_def]

private def pauliSphereEquiv :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ Metric.sphere (0 : ℍ[ℝ]) 1 where
  toFun p := ⟨pauliQuaternionEquiv p.1, by simp⟩
  invFun q := ⟨pauliQuaternionEquiv.symm q.1, by simp⟩
  left_inv p := Subtype.ext (pauliQuaternionEquiv.symm_apply_apply p.1)
  right_inv q := Subtype.ext (pauliQuaternionEquiv.apply_symm_apply q.1)
  continuous_toFun :=
    (pauliQuaternionEquiv.continuous.comp continuous_subtype_val).subtype_mk fun _ ↦ by simp
  continuous_invFun :=
    (pauliQuaternionEquiv.symm.continuous.comp continuous_subtype_val).subtype_mk fun _ ↦ by simp

/-- Every unit vector `p ∈ S³ ⊂ ℝ⁴` maps under `pauliExpansionMat` into `SU(2)`. -/
theorem pauliExpansionMat_mem_specialUnitaryGroup {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    pauliExpansionMat p ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [pauliExpansionMat_eq_toComplexMatrix]
  refine Quaternion.mem_specialUnitaryGroup_toComplexMatrix ?_
  rw [Quaternion.mem_unitary_iff_mem_sphere_zero_one, ← pauliQuaternionEquiv_apply]
  simpa [mem_sphere_zero_iff_norm] using hp

/-- The Pauli sphere parametrization `S³ → SU(2)` sending `(p₀, p₁, p₂, p₃)` to
`p₀ I + i p₁ X + i p₂ Y + i p₃ Z ∈ SU(2)`. -/
def su2OfSphere (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨pauliExpansionMat p.1, pauliExpansionMat_mem_specialUnitaryGroup p.2⟩

/-- Coercing `su2OfSphere p` to a `2 × 2` complex matrix yields `pauliExpansionMat p.1`. -/
@[simp, grind =]
theorem coe_su2OfSphere_apply (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) = pauliExpansionMat p.1 := by
  rfl

/-- The Pauli parametrization as a homeomorphism `S³ ≃ₜ SU(2)`. -/
def su2OfSphereHomeomorph :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  (pauliSphereEquiv.trans Quaternion.unitaryHomeomorphSphere.symm).trans
    Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.toHomeomorph

/-- Forward evaluation of `su2OfSphereHomeomorph` coincides with `su2OfSphere`. -/
@[simp, grind =]
theorem su2OfSphereHomeomorph_apply (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    su2OfSphereHomeomorph p = su2OfSphere p := by
  apply Subtype.ext
  change (Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup
    (Quaternion.unitaryHomeomorphSphere.symm (pauliSphereEquiv p)) :
      Matrix (Fin 2) (Fin 2) ℂ) = pauliExpansionMat p.1
  rw [Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup_apply,
    Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply,
    Quaternion.coe_unitaryHomeomorphSphere_symm_apply, pauliExpansionMat_eq_toComplexMatrix]
  rfl

/-- The Pauli sphere parametrization `su2OfSphere` is continuous. -/
@[fun_prop]
theorem continuous_su2OfSphere : Continuous su2OfSphere := by
  simpa only [funext su2OfSphereHomeomorph_apply] using su2OfSphereHomeomorph.continuous

/-- The Pauli sphere parametrization `su2OfSphere` is a bijection from `S³` onto `SU(2)`. -/
theorem su2OfSphere_bijective : Function.Bijective su2OfSphere := by
  simpa only [funext su2OfSphereHomeomorph_apply] using su2OfSphereHomeomorph.bijective

end PauliExpansion

/-! ### 2. Haar measure identification on `SU(2)` and `U(2)` moment reduction -/

section HaarIdentification

private def quaternionLeftMulIsometry (q₀ : unitary ℍ[ℝ]) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] where
  toFun q := (q₀ : ℍ[ℝ]) * q
  invFun q := ((q₀⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) * q
  map_add' := mul_add _
  map_smul' c x := Algebra.mul_smul_comm c (q₀ : ℍ[ℝ]) x
  left_inv x := by
    dsimp only
    rw [← mul_assoc, show ((q₀⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) * (q₀ : ℍ[ℝ]) = 1 from
      congrArg Subtype.val (inv_mul_cancel q₀), one_mul]
  right_inv x := by
    dsimp only
    rw [← mul_assoc, show (q₀ : ℍ[ℝ]) * ((q₀⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) = 1 from
      congrArg Subtype.val (mul_inv_cancel q₀), one_mul]
  norm_map' x := by
    have hnorm : ‖(q₀ : ℍ[ℝ])‖ = 1 := mem_sphere_zero_iff_norm.mp
      ((Quaternion.mem_unitary_iff_mem_sphere_zero_one (q₀ : ℍ[ℝ])).mp q₀.2)
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, norm_mul, hnorm, one_mul]

private def sphereLeftMulIsometry (q₀ : unitary ℍ[ℝ]) :
    EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  pauliQuaternionEquiv.trans ((quaternionLeftMulIsometry q₀).trans pauliQuaternionEquiv.symm)

private theorem su2OfSphere_sphereLeftMul (q₀ : unitary ℍ[ℝ])
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    su2OfSphere (Subtype.map (sphereLeftMulIsometry q₀)
      (fun x hx ↦ by simpa [mem_sphere_zero_iff_norm] using hx) p) =
      Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup q₀ * su2OfSphere p := by
  apply Subtype.ext
  rw [coe_su2OfSphere_apply, pauliExpansionMat_eq_toComplexMatrix, Submonoid.coe_mul,
    coe_su2OfSphere_apply, pauliExpansionMat_eq_toComplexMatrix,
    Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup_apply,
    Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply, ← map_mul]
  congr 1

/-- Pushforward of the uniform probability measure on `S³ ⊂ ℝ⁴` along `su2OfSphere` equals the
normalized Haar probability measure on `SU(2)`. -/
theorem map_su2OfSphere_uniformSphereMeasure :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4))).map su2OfSphere =
      TauCeti.haarProb (Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
  let μS := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4))
  have hmeas : Measurable su2OfSphere := continuous_su2OfSphere.measurable
  have hinv : (μS.map su2OfSphere).IsMulLeftInvariant := ⟨fun V ↦ by
    let q₀ : unitary ℍ[ℝ] := Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm V
    let f := sphereLeftMulIsometry q₀
    let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      Subtype.map f fun x hx ↦ by simpa [mem_sphere_zero_iff_norm] using hx
    have hcomp : (V * ·) ∘ su2OfSphere = su2OfSphere ∘ g := funext fun p ↦ by
      simp only [Function.comp_apply, g, f]
      rw [su2OfSphere_sphereLeftMul,
        Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.apply_symm_apply]
    rw [Measure.map_map (measurable_const_mul V) hmeas, hcomp,
      ← Measure.map_map hmeas (f.continuous.measurable.subtype_map _), f.map_uniformSphereMeasure]⟩
  refine Measure.isMulLeftInvariant_eq_of_measure_univ_eq (μS.map su2OfSphere)
    (TauCeti.haarProb (Matrix.specialUnitaryGroup (Fin 2) ℂ)) ?_
  rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ, measure_univ]

/-- Integrating any continuous function over `SU(2)` against normalized Haar measure equals
integrating its pullback along `su2OfSphere` over the uniform 3-sphere `S³`. -/
theorem integral_haarProb_su2_eq_uniformSphere {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : Matrix.specialUnitaryGroup (Fin 2) ℂ → E) (hf : Continuous f) :
    ∫ V, f V ∂TauCeti.haarProb (Matrix.specialUnitaryGroup (Fin 2) ℂ) =
      ∫ p, f (su2OfSphere p)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4)) := by
  have hint : Integrable f
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4))).map su2OfSphere) := by
    rw [map_su2OfSphere_uniformSphereMeasure]
    exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← map_su2OfSphere_uniformSphereMeasure,
    integral_map continuous_su2OfSphere.measurable.aemeasurable hint.aestronglyMeasurable]

private theorem piKronecker_const_smul {m : ℕ} (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.piKronecker (fun _ : Fin m ↦ c • A) =
      (c ^ m) • Matrix.piKronecker (fun _ : Fin m ↦ A) := by
  ext σ τ; simp [Matrix.piKronecker_apply, Finset.prod_mul_distrib]

private theorem continuous_u2_abs_sq_pow (m k : ℕ) (ψ : EuclideanSpace ℂ (Fin m → Fin 2)) :
    Continuous (fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦
      ‖⟪ψ, WithLp.toLp 2 (Matrix.piKronecker (fun _ : Fin m ↦ (U : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ
        ψ.ofLp)⟫_ℂ‖ ^ (2 * k)) := by
  have hmat : Continuous (fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦
      Matrix.piKronecker (fun _ : Fin m ↦ (U : Matrix (Fin 2) (Fin 2) ℂ))) :=
    continuous_matrix fun σ τ ↦ by
      simp only [Matrix.piKronecker_apply]
      exact continuous_finsetProd _ fun i _ ↦ continuous_subtype_val.matrix_elem (σ i) (τ i)
  have hmulVec : Continuous (fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦
      Matrix.piKronecker (fun _ : Fin m ↦ (U : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ ψ.ofLp) :=
    continuous_pi fun σ ↦ by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun τ _ ↦ (hmat.matrix_elem σ τ).mul continuous_const
  exact ((continuous_const.inner
    ((EuclideanSpace.equiv (Fin m → Fin 2) ℂ).symm.continuous.comp hmulVec)).norm).pow (2 * k)

/-- For any `m, k : ℕ` and any vector `ψ ∈ (ℂ²)^⊗m`, the `2k`-th moment of `‖⟪ψ, U^⊗m ψ⟫‖` under
Haar-random `U ∈ U(2)` equals the expectation under `su2OfSphere p` with `p ∈ S³`. -/
theorem integral_haarProb_u2_abs_sq_pow_eq_uniformSphere (m k : ℕ)
    (ψ : EuclideanSpace ℂ (Fin m → Fin 2)) :
    ∫ U : Matrix.unitaryGroup (Fin 2) ℂ,
        ‖⟪ψ, WithLp.toLp 2 (Matrix.piKronecker (fun _ : Fin m ↦ (U : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ
          ψ.ofLp)⟫_ℂ‖ ^ (2 * k)
      ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin 2) ℂ) =
    ∫ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        ‖⟪ψ, WithLp.toLp 2
          (Matrix.piKronecker (fun _ : Fin m ↦ (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ
            ψ.ofLp)⟫_ℂ‖ ^ (2 * k)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4)) := by
  let g : Matrix.unitaryGroup (Fin 2) ℂ → ℝ := fun U ↦
    ‖⟪ψ, WithLp.toLp 2 (Matrix.piKronecker (fun _ : Fin m ↦ (U : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ
      ψ.ofLp)⟫_ℂ‖ ^ (2 * k)
  have hg : Continuous g := continuous_u2_abs_sq_pow m k ψ
  rw [TauCeti.integral_haarProb_unitaryGroup_eq_prod_circle_specialUnitaryGroup g hg]
  have hphase (z : Circle) (V : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
      g (TauCeti.circleMulSUHom 2 (z, V)) = g (TauCeti.suToUHom 2 V) := by
    have hcoe : (TauCeti.circleMulSUHom 2 (z, V) : Matrix (Fin 2) (Fin 2) ℂ) =
        (z : ℂ) • (V : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [TauCeti.circleMulSUHom_apply, Submonoid.coe_mul, TauCeti.coe_scalarUnitary,
        TauCeti.coe_suToUHom, Algebra.smul_mul_assoc, one_mul]
    simp only [g, hcoe, TauCeti.coe_suToUHom, piKronecker_const_smul, Matrix.smul_mulVec,
      WithLp.toLp_smul, inner_smul_right, norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul]
  simp_rw [hphase]
  rw [integral_const, probReal_univ, one_smul]
  simpa only [Function.comp_apply, g, TauCeti.coe_suToUHom] using
    integral_haarProb_su2_eq_uniformSphere (g ∘ TauCeti.suToUHom 2)
      (hg.comp (TauCeti.continuous_suToUHom 2))

end HaarIdentification

/-! ### 3. Reduction of `S³` integrals to `S¹`, `[0, 2π]`, and `[0, 1]` -/

section SphereIntegralReduction

private theorem sphere4_sum_sq (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 + p.1 3 ^ 2 = 1 := by
  have hnorm : ‖p.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp p.2, one_pow]
  rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four] at hnorm

private theorem sphere2_sum_sq (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    q.1 0 ^ 2 + q.1 1 ^ 2 = 1 := by
  have hnorm : ‖q.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp q.2, one_pow]
  rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hnorm

private theorem integral_uniformSphere4_block_eq_intervalIntegral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset (Fin 4)) (hs : s.card = 2)
    (f : ℝ → ℝ → E) (hf : Continuous fun x : ℝ ↦ f x (1 - x)) :
    ∫ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        f (∑ i ∈ s, p.1 i ^ 2) (∑ i ∈ sᶜ, p.1 i ^ 2)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4)) =
      ∫ x in (0 : ℝ)..1, f x (1 - x) := by
  have hsc : sᶜ.card = 2 := by rw [Finset.card_compl, Fintype.card_fin, hs]
  have hmap : (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4))).map
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ ∑ i ∈ s, u.1 i ^ 2) =
      TauCeti.Probability.uniformMeasure 0 1 := by
    rw [TauCeti.Probability.map_sum_sq_uniformSphereMeasure
      (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega)), hs, hsc]
    norm_num
  have hsum (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      ∑ i ∈ sᶜ, p.1 i ^ 2 = 1 - ∑ i ∈ s, p.1 i ^ 2 := by
    have htot : (∑ i ∈ s, p.1 i ^ 2) + ∑ i ∈ sᶜ, p.1 i ^ 2 = 1 := by
      rw [Finset.sum_add_sum_compl, Fin.sum_univ_four]; exact sphere4_sum_sq p
    linarith
  simp_rw [hsum]
  rw [← integral_map (by fun_prop : Measurable fun u :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ ∑ i ∈ s, u.1 i ^ 2).aemeasurable
      hf.aestronglyMeasurable,
    hmap, TauCeti.Probability.integral_uniformMeasure (zero_le_one : (0 : ℝ) ≤ 1)]
  simp

/-- Integrating `f (p₀² + p₁², p₂² + p₃²)` against the uniform probability measure on `S³`
equals `∫ x in 0..1, f x (1 - x)`. -/
theorem integral_uniformSphere4_pair_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → ℝ → E) (hf : Continuous fun x : ℝ ↦ f x (1 - x)) :
    ∫ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        f (p.1 0 ^ 2 + p.1 1 ^ 2) (p.1 2 ^ 2 + p.1 3 ^ 2)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4)) =
      ∫ x in (0 : ℝ)..1, f x (1 - x) := by
  have hcompl : ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} := by decide
  simpa only [hcompl, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1),
    Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)] using
    integral_uniformSphere4_block_eq_intervalIntegral {0, 1} (by decide) f hf

/-- Coordinate-permuted `[0, 1]` reduction for `(p₀² + p₂², p₁² + p₃²)` on `S³`. -/
theorem integral_uniformSphere4_pair_02_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → ℝ → E) (hf : Continuous fun x : ℝ ↦ f x (1 - x)) :
    ∫ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        f (p.1 0 ^ 2 + p.1 2 ^ 2) (p.1 1 ^ 2 + p.1 3 ^ 2)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4)) =
      ∫ x in (0 : ℝ)..1, f x (1 - x) := by
  have hcompl : ({0, 2} : Finset (Fin 4))ᶜ = {1, 3} := by decide
  simpa only [hcompl, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2),
    Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3)] using
    integral_uniformSphere4_block_eq_intervalIntegral {0, 2} (by decide) f hf

/-- Coordinate-permuted `[0, 1]` reduction for `(p₀² + p₃², p₁² + p₂²)` on `S³`. -/
theorem integral_uniformSphere4_pair_03_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → ℝ → E) (hf : Continuous fun x : ℝ ↦ f x (1 - x)) :
    ∫ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        f (p.1 0 ^ 2 + p.1 3 ^ 2) (p.1 1 ^ 2 + p.1 2 ^ 2)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4)) =
      ∫ x in (0 : ℝ)..1, f x (1 - x) := by
  have hcompl : ({0, 3} : Finset (Fin 4))ᶜ = {1, 2} := by decide
  simpa only [hcompl, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 3),
    Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)] using
    integral_uniformSphere4_block_eq_intervalIntegral {0, 3} (by decide) f hf

/-- The angular integral identity
`(1 / 2) • ∫ θ in 0..(2 * π), |sin θ * cos θ| • f (cos² θ) (sin² θ) = ∫ x in 0..1, f x (1 - x)`
for any `f : ℝ → ℝ → E` continuous along `x ↦ f x (1 - x)`. -/
theorem half_integral_cos_sq_sin_sq_mul_abs_eq_intervalIntegral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → ℝ → E)
    (hf : Continuous fun x : ℝ ↦ f x (1 - x)) :
    (1 / 2 : ℝ) • ∫ θ in (0 : ℝ)..(2 * Real.pi),
        |Real.sin θ * Real.cos θ| • f (Real.cos θ ^ 2) (Real.sin θ ^ 2) =
      ∫ x in (0 : ℝ)..1, f x (1 - x) := by
  let g : ℝ → E := fun x ↦ f x (1 - x)
  let h : ℝ → E := fun θ ↦ |Real.sin θ * Real.cos θ| • g (Real.cos θ ^ 2)
  have hh_cont : Continuous h :=
    ((Real.continuous_sin.mul Real.continuous_cos).abs).smul (hf.comp (Real.continuous_cos.pow 2))
  have hsplit1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ = (2 : ℝ) • ∫ θ in (0 : ℝ)..Real.pi, h θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hh_cont.intervalIntegrable 0 Real.pi) (hh_cont.intervalIntegrable Real.pi (2 * Real.pi))]
    have h0 := intervalIntegral.integral_comp_add_right h Real.pi (a := (0 : ℝ)) (b := Real.pi)
    rw [zero_add, ← two_mul] at h0
    rw [show ∫ θ in Real.pi..(2 * Real.pi), h θ = ∫ θ in (0 : ℝ)..Real.pi, h θ from by
      simpa only [show ∀ θ, h (θ + Real.pi) = h θ from fun θ ↦ by
        simp [h, Real.sin_add_pi, Real.cos_add_pi]] using h0.symm, two_smul]
  have hsplit2 :
      ∫ θ in (0 : ℝ)..Real.pi, h θ = (2 : ℝ) • ∫ θ in (0 : ℝ)..(Real.pi / 2), h θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hh_cont.intervalIntegrable 0 (Real.pi / 2))
      (hh_cont.intervalIntegrable (Real.pi / 2) Real.pi)]
    have h0 := intervalIntegral.integral_comp_sub_left h Real.pi (a := (0 : ℝ)) (b := Real.pi / 2)
    rw [sub_zero, sub_half] at h0
    rw [show ∫ θ in (Real.pi / 2)..Real.pi, h θ = ∫ θ in (0 : ℝ)..(Real.pi / 2), h θ from by
      simpa only [show ∀ θ, h (Real.pi - θ) = h θ from fun θ ↦ by
        simp [h, Real.sin_pi_sub, Real.cos_pi_sub]] using h0.symm, two_smul]
  have hquad : (2 : ℝ) • ∫ θ in (0 : ℝ)..(Real.pi / 2), h θ = ∫ x in (0 : ℝ)..1, g x := by
    have hsub := intervalIntegral.integral_deriv_smul_comp (a := (0 : ℝ)) (b := Real.pi / 2)
      (f := fun t : ℝ ↦ Real.cos t ^ 2) (f' := fun t : ℝ ↦ -2 * (Real.sin t * Real.cos t))
      (g := g) (fun θ _ ↦ by convert (Real.hasDerivAt_cos θ).pow 2 using 1; ring) (by fun_prop) hf
    simp only [Function.comp_apply, Real.cos_zero, one_pow, Real.cos_pi_div_two,
      zero_pow two_ne_zero] at hsub
    rw [intervalIntegral.integral_symm 0 1, show ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (-2 * (Real.sin θ * Real.cos θ)) • g (Real.cos θ ^ 2) =
        -(2 : ℝ) • ∫ θ in (0 : ℝ)..(Real.pi / 2), h θ from by
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
      have hsin : 0 ≤ Real.sin θ :=
        Real.sin_nonneg_of_mem_Icc ⟨hθ.1, hθ.2.trans (by linarith [Real.pi_pos])⟩
      have hcos : 0 ≤ Real.cos θ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      simp only [h, abs_of_nonneg (mul_nonneg hsin hcos), smul_smul, neg_mul]] at hsub
    simpa [neg_smul] using congrArg Neg.neg hsub
  simp_rw [show ∀ θ, |Real.sin θ * Real.cos θ| • f (Real.cos θ ^ 2) (Real.sin θ ^ 2) = h θ
    from fun θ ↦ by simp only [h, g, Real.sin_sq]]
  rw [hsplit1, hsplit2, smul_smul, smul_smul]; norm_num; exact hquad

/-- The unit vector `(cos θ, sin θ)` on `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
def circleSpherePoint (θ : ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨WithLp.toLp 2 ![Real.cos θ, Real.sin θ], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]⟩

/-- Underlying Euclidean coordinates of `circleSpherePoint θ`. -/
@[simp, grind =]
theorem coe_circleSpherePoint (θ : ℝ) :
    (circleSpherePoint θ : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by
  rfl

/-- Integrating a continuous function over `S¹ ⊂ ℝ²` with respect to its uniform probability
measure equals the normalized angular integral over `[0, 2π]`. -/
theorem integral_uniformSphere2_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → E)
    (hg : Continuous g) :
    ∫ q, g q ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) =
      (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleSpherePoint θ) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [← TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle,
    integral_map TauCeti.circleSphereHomeomorph.measurable.aemeasurable hg.aestronglyMeasurable,
    AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0,
    zero_add]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ congrArg g (Subtype.ext ?_)
  rw [TauCeti.circleSphereHomeomorph_coe, coe_circleSpherePoint]

private theorem integral_uniformSphere2_weight_eq_half_intervalIntegral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → ℝ → E)
    (hf : Continuous fun x : ℝ ↦ f x (1 - x)) :
    ∫ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (Real.pi * |q.1 0 * q.1 1|) • f (q.1 0 ^ 2) (q.1 1 ^ 2)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) =
      (1 / 2 : ℝ) • ∫ θ in (0 : ℝ)..(2 * Real.pi),
        |Real.sin θ * Real.cos θ| • f (Real.cos θ ^ 2) (Real.sin θ ^ 2) := by
  have hcont : Continuous (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      (Real.pi * |q.1 0 * q.1 1|) • f (q.1 0 ^ 2) (q.1 1 ^ 2)) := by
    rw [show (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        (Real.pi * |q.1 0 * q.1 1|) • f (q.1 0 ^ 2) (q.1 1 ^ 2)) =
      fun q ↦ (Real.pi * |q.1 0 * q.1 1|) • (fun x ↦ f x (1 - x)) (q.1 0 ^ 2) from
      funext fun q ↦ by rw [show q.1 1 ^ 2 = 1 - q.1 0 ^ 2 by linarith [sphere2_sum_sq q]]]
    have h0 : Continuous fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ q.1 0 :=
      (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
    have h1 : Continuous fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ q.1 1 :=
      (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val
    exact (continuous_const.mul (h0.mul h1).abs).smul (hf.comp (h0.pow 2))
  rw [integral_uniformSphere2_eq_intervalIntegral _ hcont]
  simp_rw [show ∀ θ, (Real.pi * |(circleSpherePoint θ).1 0 * (circleSpherePoint θ).1 1|) •
      f ((circleSpherePoint θ).1 0 ^ 2) ((circleSpherePoint θ).1 1 ^ 2) =
      Real.pi • (|Real.sin θ * Real.cos θ| • f (Real.cos θ ^ 2) (Real.sin θ ^ 2)) from fun θ ↦ by
    simp only [coe_circleSpherePoint, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_comm (Real.cos θ) (Real.sin θ), mul_smul]]
  rw [intervalIntegral.integral_smul, smul_smul]
  congr 1; field_simp [Real.pi_ne_zero]

/-- Full `S³` integral reduction chain for any `f : ℝ → ℝ → E` continuous along `x ↦ f x (1 - x)`:
uniform `S³` integral of `f (p₀² + p₁², p₂² + p₃²)`, `π |q₀ q₁|`-weighted uniform `S¹` integral,
half-normalized `[0, 2π]` angular integral, and `∫ x in 0..1, f x (1 - x)`. -/
theorem su2_sphere_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → ℝ → E) (hf : Continuous fun x : ℝ ↦ f x (1 - x)) :
    (∫ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        f (p.1 0 ^ 2 + p.1 1 ^ 2) (p.1 2 ^ 2 + p.1 3 ^ 2)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4)) =
      ∫ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (Real.pi * |q.1 0 * q.1 1|) • f (q.1 0 ^ 2) (q.1 1 ^ 2)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ∧
    (∫ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (Real.pi * |q.1 0 * q.1 1|) • f (q.1 0 ^ 2) (q.1 1 ^ 2)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) =
      (1 / 2 : ℝ) • ∫ θ in (0 : ℝ)..(2 * Real.pi),
        |Real.sin θ * Real.cos θ| • f (Real.cos θ ^ 2) (Real.sin θ ^ 2)) ∧
    ((1 / 2 : ℝ) • ∫ θ in (0 : ℝ)..(2 * Real.pi),
        |Real.sin θ * Real.cos θ| • f (Real.cos θ ^ 2) (Real.sin θ ^ 2) =
      ∫ x in (0 : ℝ)..1, f x (1 - x)) := by
  have h1 := integral_uniformSphere4_pair_eq_intervalIntegral f hf
  have h2 := integral_uniformSphere2_weight_eq_half_intervalIntegral f hf
  have h3 := half_integral_cos_sq_sin_sq_mul_abs_eq_intervalIntegral f hf
  exact ⟨h1.trans (h2.trans h3).symm, h2, h3⟩

/-- Coordinate-permuted `S³` to weighted `S¹` reduction for `(p₀² + p₂², p₁² + p₃²)`. -/
theorem integral_uniformSphere4_pair_02_eq_uniformSphere2 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → ℝ → E) (hf : Continuous fun x : ℝ ↦ f x (1 - x)) :
    ∫ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        f (p.1 0 ^ 2 + p.1 2 ^ 2) (p.1 1 ^ 2 + p.1 3 ^ 2)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4)) =
      ∫ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (Real.pi * |q.1 0 * q.1 1|) • f (q.1 0 ^ 2) (q.1 1 ^ 2)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) :=
  (integral_uniformSphere4_pair_02_eq_intervalIntegral f hf).trans
    ((integral_uniformSphere2_weight_eq_half_intervalIntegral f hf).trans
      (half_integral_cos_sq_sin_sq_mul_abs_eq_intervalIntegral f hf)).symm

/-- Coordinate-permuted `S³` to weighted `S¹` reduction for `(p₀² + p₃², p₁² + p₂²)`. -/
theorem integral_uniformSphere4_pair_03_eq_uniformSphere2 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → ℝ → E) (hf : Continuous fun x : ℝ ↦ f x (1 - x)) :
    ∫ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        f (p.1 0 ^ 2 + p.1 3 ^ 2) (p.1 1 ^ 2 + p.1 2 ^ 2)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4)) =
      ∫ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (Real.pi * |q.1 0 * q.1 1|) • f (q.1 0 ^ 2) (q.1 1 ^ 2)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) :=
  (integral_uniformSphere4_pair_03_eq_intervalIntegral f hf).trans
    ((integral_uniformSphere2_weight_eq_half_intervalIntegral f hf).trans
      (half_integral_cos_sq_sin_sq_mul_abs_eq_intervalIntegral f hf)).symm

/-- Polynomial form of the `S³` integral reduction for any `P : MvPolynomial (Fin 2) ℂ`. -/
theorem su2_sphere_integral_mvPolynomial (P : MvPolynomial (Fin 2) ℂ) :
    (∫ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        MvPolynomial.eval ![((p.1 0 ^ 2 + p.1 1 ^ 2 : ℝ) : ℂ),
          ((p.1 2 ^ 2 + p.1 3 ^ 2 : ℝ) : ℂ)] P
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4)) =
      ∫ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        MvPolynomial.eval ![((q.1 0 ^ 2 : ℝ) : ℂ), ((q.1 1 ^ 2 : ℝ) : ℂ)] P *
          ((Real.pi * |q.1 0 * q.1 1| : ℝ) : ℂ)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ∧
    (∫ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        MvPolynomial.eval ![((q.1 0 ^ 2 : ℝ) : ℂ), ((q.1 1 ^ 2 : ℝ) : ℂ)] P *
          ((Real.pi * |q.1 0 * q.1 1| : ℝ) : ℂ)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) =
      (1 / 2 : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        MvPolynomial.eval ![((Real.cos θ ^ 2 : ℝ) : ℂ), ((Real.sin θ ^ 2 : ℝ) : ℂ)] P *
          ((|Real.sin θ * Real.cos θ| : ℝ) : ℂ)) ∧
    ((1 / 2 : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        MvPolynomial.eval ![((Real.cos θ ^ 2 : ℝ) : ℂ), ((Real.sin θ ^ 2 : ℝ) : ℂ)] P *
          ((|Real.sin θ * Real.cos θ| : ℝ) : ℂ) =
      ∫ x in (0 : ℝ)..1, MvPolynomial.eval ![(x : ℂ), ((1 - x : ℝ) : ℂ)] P) := by
  let f : ℝ → ℝ → ℂ := fun x y ↦ MvPolynomial.eval ![(x : ℂ), (y : ℂ)] P
  have hf : Continuous fun x : ℝ ↦ f x (1 - x) := by
    refine (MvPolynomial.continuous_eval P).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact Complex.continuous_ofReal
    · exact Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)
  simpa only [f, Complex.real_smul, mul_comm, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat] using su2_sphere_integral_eq f hf

/-- Exact Beta integral for nonnegative integer exponents:
`∫ x in 0..1, x ^ a * (1 - x) ^ b = (a! * b!) / (a + b + 1)!`. -/
theorem intervalIntegral_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ b =
      (a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero a), sub_zero,
      Nat.factorial_zero, Nat.cast_one, add_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)]
  | succ b ih =>
    simp_rw [show ∀ x : ℝ, x ^ a * (1 - x) ^ (b + 1) =
      x ^ a * (1 - x) ^ b - x ^ (a + 1) * (1 - x) ^ b from fun x ↦ by ring]
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun x : ℝ ↦ x ^ a * (1 - x) ^ b).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun x : ℝ ↦ x ^ (a + 1) * (1 - x) ^ b).intervalIntegrable 0 1),
      ih a, ih (a + 1),
      show ((a + 1 + b + 1).factorial : ℝ) = ((a + (b + 1) + 1).factorial : ℝ) by congr 2; omega]
    have h1 : ((a + b + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : ((a + (b + 1) + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [h1, h2]
    rw [show a + (b + 1) + 1 = (a + b + 1) + 1 by omega, Nat.factorial_succ (a + b + 1),
      Nat.factorial_succ a, Nat.factorial_succ b]
    push_cast
    ring

end SphereIntegralReduction

end Papers.arxiv_2411_14292
