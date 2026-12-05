module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.Analysis.Calculus.Gradient

/-!
# Core Definitions, Algebraic Identities, and Orthogonal Invariance for Landau and LFD Dissipation

Foundational definitions, orthogonal projection identities, weighted $L^p_q(\mathbb{R}^3)$ norms,
Fisher information, Landau and Landau--Fermi--Dirac collision operators and entropy dissipations,
and linear-isometry invariance on velocity space `EuclideanSpace ℝ (Fin 3)` for Laurent
Desvillettes's note on Fisher-information and entropy-dissipation estimates (`arXiv:2401.02877`).

## Main declarations

- **Orthogonal projection onto $z^\perp$**:
  `Papers.arxiv_2401_02877.orthProjMatrix`, `Papers.arxiv_2401_02877.orthProjPerp`,
  `Papers.arxiv_2401_02877.norm_sq_mul_inner_orthProjPerp`,
  `Papers.arxiv_2401_02877.rpow_two_add_mul_inner_orthProjPerp`,
  `Papers.arxiv_2401_02877.orthProjPerp_map`, `Papers.arxiv_2401_02877.inner_orthProjPerp_map`.
- **Normalization, directional temperatures, and orthogonal diagonalization**:
  `Papers.arxiv_2401_02877.IsNormalizedDensity`, `Papers.arxiv_2401_02877.dirTemp`,
  `Papers.arxiv_2401_02877.sum_dirTemp_eq_three`,
  `Papers.arxiv_2401_02877.exists_linearIsometryEquiv_offDiag_cov_eq_zero`.
- **Weighted $L^p_q(\mathbb{R}^3)$ spaces and norms**:
  `Papers.arxiv_2401_02877.MemWeightedLp`, `Papers.arxiv_2401_02877.weightedLpNorm`,
  `Papers.arxiv_2401_02877.weightedLpNorm_two_six_sq`,
  `Papers.arxiv_2401_02877.toReal_eLpNorm_two_le_weightedLpNorm_two_six`,
  `Papers.arxiv_2401_02877.toReal_eLpNorm_norm_sq_mul_le_weightedLpNorm_two_six`.
- **Fisher information, Landau and Landau--Fermi--Dirac operators and dissipations**:
  `Papers.arxiv_2401_02877.fisherInfoDensity`, `Papers.arxiv_2401_02877.relFisherInfo`,
  `Papers.arxiv_2401_02877.relFisherInfoWRT`, `Papers.arxiv_2401_02877.velDivergence`,
  `Papers.arxiv_2401_02877.landauFlux`, `Papers.arxiv_2401_02877.landauOperator`,
  `Papers.arxiv_2401_02877.landauDissipationIntegrand`,
  `Papers.arxiv_2401_02877.landauDissipation`,
  `Papers.arxiv_2401_02877.landauCrossTerm`,
  `Papers.arxiv_2401_02877.landauDissipation_eq_half_sum_crossTerm`,
  `Papers.arxiv_2401_02877.lfdFlux`, `Papers.arxiv_2401_02877.lfdOperator`,
  `Papers.arxiv_2401_02877.lfdDissipationIntegrand`, `Papers.arxiv_2401_02877.lfdDissipation`,
  `Papers.arxiv_2401_02877.lfdLogIntegral`, `Papers.arxiv_2401_02877.lfdFisherFunctional`,
  `Papers.arxiv_2401_02877.lfdCrossTerm`,
  `Papers.arxiv_2401_02877.lfdDissipation_eq_half_sum_crossTerm`.
- **Linear-isometry invariance**:
  `Papers.arxiv_2401_02877.gradient_comp_linearIsometryEquiv`, plus invariance under `f ∘ U` for
  `IsNormalizedDensity`, fourth-moment integrability, $L^2$, `weightedLpNorm`, `relFisherInfo`,
  `landauDissipation`, `lfdLogIntegral`, `lfdFisherFunctional`, and `lfdDissipation`.

## Source correspondence

- `main.tex` (`arXiv:2401.02877`):
  `\label{operator}`, Remark 1, `\label{qijlfd}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set
open scoped Gradient InnerProductSpace

namespace Papers.arxiv_2401_02877

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Orthogonal projection onto `z^\perp` -/

section OrthProj

/-- Matrix entry `Π_{ij}(z) = δ_{ij} - z_i z_j / ‖z‖²` of the orthogonal projection onto `z^⊥`. -/
def orthProjMatrix (z : E3) (i j : Fin 3) : ℝ :=
  (if i = j then 1 else 0) - z i * z j / ‖z‖ ^ 2

/-- Unfolding lemma for `orthProjMatrix`. -/
theorem orthProjMatrix_def (z : E3) (i j : Fin 3) :
    orthProjMatrix z i j = (if i = j then 1 else 0) - z i * z j / ‖z‖ ^ 2 := rfl

/-- Symmetry `Π_{ij}(z) = Π_{ji}(z)` of the projection matrix. -/
theorem orthProjMatrix_symm (z : E3) (i j : Fin 3) :
    orthProjMatrix z i j = orthProjMatrix z j i := by
  simp only [orthProjMatrix_def, eq_comm, mul_comm]

/-- Orthogonal projection `Π(z)` onto `z^⊥`, equal to the identity when `z = 0` and
`u ↦ u - (⟪z, u⟫ / ‖z‖²) • z` when `z ≠ 0`. -/
def orthProjPerp (z : E3) : E3 →L[ℝ] E3 :=
  if z = 0 then ContinuousLinearMap.id ℝ E3
  else ContinuousLinearMap.id ℝ E3 - (‖z‖ ^ 2)⁻¹ • ((innerSL ℝ z).smulRight z)

/-- Evaluation formula for `orthProjPerp z u`. -/
theorem orthProjPerp_apply (z u : E3) :
    orthProjPerp z u = if z = 0 then u else u - (⟪z, u⟫_ℝ / ‖z‖ ^ 2) • z := by
  by_cases hz : z = 0
  · simp [orthProjPerp, hz]
  · simp only [orthProjPerp, hz, ↓reduceIte, FunLike.coe_sub, Pi.sub_apply,
      ContinuousLinearMap.id_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul, div_eq_inv_mul]

/-- At `z = 0`, `orthProjPerp 0` acts as the identity. -/
@[simp, grind =]
theorem orthProjPerp_zero (u : E3) : orthProjPerp 0 u = u := by
  simp [orthProjPerp_apply]

/-- Evaluation formula for `orthProjPerp z u` when `z ≠ 0`. -/
theorem orthProjPerp_of_ne_zero {z : E3} (hz : z ≠ 0) (u : E3) :
    orthProjPerp z u = u - (⟪z, u⟫_ℝ / ‖z‖ ^ 2) • z := by
  simp [orthProjPerp_apply, hz]

/-- Coordinate formula `(orthProjPerp z u) i = ∑ j, orthProjMatrix z i j * u j` when `z ≠ 0`. -/
theorem orthProjPerp_coord_of_ne_zero {z : E3} (hz : z ≠ 0) (u : E3) (i : Fin 3) :
    (orthProjPerp z u) i = ∑ j : Fin 3, orthProjMatrix z i j * u j := by
  rw [orthProjPerp_of_ne_zero hz, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, orthProjMatrix_def, sub_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Fin.sum_univ_three]
  ring

/-- `orthProjPerp z z = 0` for `z ≠ 0`. -/
@[simp, grind =]
theorem orthProjPerp_self_of_ne_zero {z : E3} (hz : z ≠ 0) : orthProjPerp z z = 0 := by
  have hz_sq : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  rw [orthProjPerp_of_ne_zero hz, real_inner_self_eq_norm_sq, div_self hz_sq, one_smul, sub_self]

/-- `orthProjPerp z u` is orthogonal to `z` whenever `z ≠ 0`. -/
theorem inner_orthProjPerp_self_of_ne_zero {z : E3} (hz : z ≠ 0) (u : E3) :
    ⟪orthProjPerp z u, z⟫_ℝ = 0 := by
  have hz_sq : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  rw [orthProjPerp_of_ne_zero hz, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    real_inner_comm u z]
  field_simp [hz_sq]
  ring

/-- Symmetry of `orthProjPerp z` with respect to the inner product. -/
theorem inner_orthProjPerp_left (z u w : E3) :
    ⟪orthProjPerp z u, w⟫_ℝ = ⟪u, orthProjPerp z w⟫_ℝ := by
  by_cases hz : z = 0
  · simp [hz]
  · simp only [orthProjPerp_of_ne_zero hz, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm w z, real_inner_comm u z]
    ring

/-- Idempotence of `orthProjPerp z`. -/
@[simp, grind =]
theorem orthProjPerp_idem (z u : E3) : orthProjPerp z (orthProjPerp z u) = orthProjPerp z u := by
  by_cases hz : z = 0
  · simp [hz]
  · have hz0 : ⟪z, orthProjPerp z u⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact inner_orthProjPerp_self_of_ne_zero hz u
    rw [orthProjPerp_of_ne_zero hz (orthProjPerp z u), hz0, zero_div, zero_smul, sub_zero]

/-- Positive semidefiniteness `0 ≤ ⟪orthProjPerp z u, u⟫`. -/
theorem inner_orthProjPerp_nonneg (z u : E3) : 0 ≤ ⟪orthProjPerp z u, u⟫_ℝ := by
  have h : ⟪orthProjPerp z u, u⟫_ℝ = ‖orthProjPerp z u‖ ^ 2 := by
    calc ⟪orthProjPerp z u, u⟫_ℝ
        = ⟪orthProjPerp z (orthProjPerp z u), u⟫_ℝ := by rw [orthProjPerp_idem]
      _ = ⟪orthProjPerp z u, orthProjPerp z u⟫_ℝ := inner_orthProjPerp_left z (orthProjPerp z u) u
      _ = ‖orthProjPerp z u‖ ^ 2 := real_inner_self_eq_norm_sq _
  rw [h]
  exact sq_nonneg _

/-- Norm contraction `‖orthProjPerp z u‖ ≤ ‖u‖`. -/
theorem norm_orthProjPerp_le (z u : E3) : ‖orthProjPerp z u‖ ≤ ‖u‖ := by
  have hsq : ‖orthProjPerp z u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    by_cases hz : z = 0
    · simp [hz]
    · have hid : ‖orthProjPerp z u‖ ^ 2 = ⟪orthProjPerp z u, u⟫_ℝ := by
        calc ‖orthProjPerp z u‖ ^ 2
            = ⟪orthProjPerp z u, orthProjPerp z u⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
          _ = ⟪orthProjPerp z (orthProjPerp z u), u⟫_ℝ :=
              (inner_orthProjPerp_left z (orthProjPerp z u) u).symm
          _ = ⟪orthProjPerp z u, u⟫_ℝ := by rw [orthProjPerp_idem]
      rw [hid, orthProjPerp_of_ne_zero hz, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      have hpos : 0 ≤ ⟪z, u⟫_ℝ / ‖z‖ ^ 2 * ⟪z, u⟫_ℝ := by
        rw [div_mul_eq_mul_div, ← sq]; positivity
      linarith
  nlinarith [norm_nonneg (orthProjPerp z u), norm_nonneg u]

/-- Lagrange 3D cross-term identity:
`‖z‖² * ⟪orthProjPerp z u, u⟫ = ∑ i : Fin 3, (z i * u (i + 1) - z (i + 1) * u i)²`. -/
theorem norm_sq_mul_inner_orthProjPerp (z u : E3) :
    ‖z‖ ^ 2 * ⟪orthProjPerp z u, u⟫_ℝ =
      ∑ i : Fin 3, (z i * u (i + 1) - z (i + 1) * u i) ^ 2 := by
  by_cases hz : z = 0
  · simp [hz]
  · have hz_sq : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
    rw [orthProjPerp_of_ne_zero hz, inner_sub_left, real_inner_smul_left, mul_sub]
    have hmul : ‖z‖ ^ 2 * (⟪z, u⟫_ℝ / ‖z‖ ^ 2 * ⟪z, u⟫_ℝ) = ⟪z, u⟫_ℝ ^ 2 := by
      field_simp [hz_sq]
    rw [hmul, ← real_inner_self_eq_norm_sq z]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
    have hidx0 : (0 : Fin 3) + 1 = 1 := rfl
    have hidx1 : (1 : Fin 3) + 1 = 2 := rfl
    have hidx2 : (2 : Fin 3) + 1 = 0 := rfl
    rw [hidx0, hidx1, hidx2]
    ring

/-- Power-weighted Lagrange 3D cross-term identity for `0 ≤ γ`. -/
theorem rpow_two_add_mul_inner_orthProjPerp {γ : ℝ} (hγ : 0 ≤ γ) (z u : E3) :
    ‖z‖ ^ (2 + γ) * ⟪orthProjPerp z u, u⟫_ℝ =
      ‖z‖ ^ γ * ∑ i : Fin 3, (z i * u (i + 1) - z (i + 1) * u i) ^ 2 := by
  by_cases hz : z = 0
  · have hpos : (0 : ℝ) < 2 + γ := by linarith
    simp [hz, Real.zero_rpow hpos.ne']
  · rw [add_comm 2 γ, Real.rpow_add (norm_pos_iff.mpr hz), Real.rpow_two, mul_assoc,
      norm_sq_mul_inner_orthProjPerp]

/-- Equivariance of `orthProjPerp` under any linear isometry equivalence `U`. -/
theorem orthProjPerp_map (U : E3 ≃ₗᵢ[ℝ] E3) (z u : E3) :
    orthProjPerp (U z) (U u) = U (orthProjPerp z u) := by
  by_cases hz : z = 0
  · simp [hz]
  · have hUz : U z ≠ 0 := fun h ↦ hz (U.injective (by simpa using h))
    rw [orthProjPerp_of_ne_zero hUz, orthProjPerp_of_ne_zero hz, U.inner_map_map, U.norm_map,
      map_sub, map_smul]

/-- Invariance of `⟪orthProjPerp z u, w⟫` under any linear isometry equivalence `U`. -/
theorem inner_orthProjPerp_map (U : E3 ≃ₗᵢ[ℝ] E3) (z u w : E3) :
    ⟪orthProjPerp (U z) (U u), U w⟫_ℝ = ⟪orthProjPerp z u, w⟫_ℝ := by
  rw [orthProjPerp_map, U.inner_map_map]

end OrthProj

/-! ### 2. Normalization, directional temperatures & orthogonal diagonalization -/

section Normalization

/-- Normalization condition: unit mass, zero mean velocity, and total second
moment equal to `3`. -/
def IsNormalizedDensity (f : E3 → ℝ) : Prop :=
  (∫ v, f v) = 1 ∧ (∫ v, f v • v) = 0 ∧ (∫ v, ‖v‖ ^ 2 * f v) = 3

/-- Unfolding lemma for `IsNormalizedDensity`. -/
theorem isNormalizedDensity_def (f : E3 → ℝ) :
    IsNormalizedDensity f ↔
      (∫ v, f v) = 1 ∧ (∫ v, f v • v) = 0 ∧ (∫ v, ‖v‖ ^ 2 * f v) = 3 := Iff.rfl

/-- Characterization of `IsNormalizedDensity`. -/
@[simp, grind =]
theorem isNormalizedDensity_iff (f : E3 → ℝ) :
    IsNormalizedDensity f ↔
      (∫ v, f v) = 1 ∧ (∫ v, f v • v) = 0 ∧ (∫ v, ‖v‖ ^ 2 * f v) = 3 := Iff.rfl

/-- A normalized density is integrable, since its integral is `1 ≠ 0`. -/
theorem IsNormalizedDensity.integrable {f : E3 → ℝ} (hf : IsNormalizedDensity f) :
    Integrable f volume := by
  by_contra h
  have h0 : ∫ v, f v = 0 := integral_undef h
  linarith [hf.1]

/-- For a normalized density `f`, `v ↦ ‖v‖² * f v` is integrable, since its integral is `3 ≠ 0`. -/
theorem IsNormalizedDensity.integrable_norm_sq {f : E3 → ℝ} (hf : IsNormalizedDensity f) :
    Integrable (fun v ↦ ‖v‖ ^ 2 * f v) volume := by
  by_contra h
  have h0 : ∫ v, ‖v‖ ^ 2 * f v = 0 := integral_undef h
  linarith [hf.2.2]

/-- For a nonnegative normalized density `f`, each first-moment component `v ↦ v i * f v` is
integrable. -/
theorem IsNormalizedDensity.integrable_coord_mul {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf0 : ∀ v, 0 ≤ f v) (i : Fin 3) :
    Integrable (fun v ↦ v i * f v) volume := by
  have hmeas : AEStronglyMeasurable (fun v : E3 ↦ v i * f v) volume :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable.mul
      hf.integrable.aestronglyMeasurable
  refine (hf.integrable.add hf.integrable_norm_sq).mono' hmeas (ae_of_all _ fun v ↦ ?_)
  have hvi : |v i| ≤ ‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le v i
  have hsq : |v i| ≤ 1 + ‖v‖ ^ 2 := by nlinarith [norm_nonneg v, sq_nonneg (‖v‖ - 1)]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf0 v), Pi.add_apply]
  nlinarith [hf0 v]

/-- For a nonnegative normalized density `f`, each second-moment product `v ↦ f v * v i * v j`
is integrable. -/
theorem IsNormalizedDensity.integrable_coord_mul_coord {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf0 : ∀ v, 0 ≤ f v) (i j : Fin 3) :
    Integrable (fun v ↦ f v * v i * v j) volume := by
  have hmeas : AEStronglyMeasurable (fun v : E3 ↦ f v * v i * v j) volume :=
    ((hf.integrable.aestronglyMeasurable.mul
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable).mul
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable)
  refine hf.integrable_norm_sq.mono' hmeas (ae_of_all _ fun v ↦ ?_)
  have hvi : |v i| ≤ ‖v‖ := by
    rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le v i
  have hvj : |v j| ≤ ‖v‖ := by
    rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le v j
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hf0 v)]
  calc f v * |v i| * |v j|
      ≤ f v * ‖v‖ * ‖v‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hvi (hf0 v)) hvj
          (abs_nonneg _) (mul_nonneg (hf0 v) (norm_nonneg v))
    _ = ‖v‖ ^ 2 * f v := by ring

/-- For a nonnegative normalized density `f`, each coordinate first moment `∫ v, v i * f v`
vanishes. -/
theorem IsNormalizedDensity.integral_coord_eq_zero {f : E3 → ℝ}
    (hf : IsNormalizedDensity f) (hf0 : ∀ v, 0 ≤ f v) (i : Fin 3) :
    ∫ v, v i * f v = 0 := by
  have hsmul : Integrable (fun v : E3 ↦ f v • v) volume := by
    rw [integrable_piLp_iff]
    intro k
    have heq : (fun v : E3 ↦ (f v • v) k) = fun v : E3 ↦ v k * f v := by
      funext v; simp [PiLp.smul_apply, smul_eq_mul, mul_comm]
    rw [heq]
    exact hf.integrable_coord_mul hf0 k
  have hproj : (∫ v : E3, f v • v) i = ∫ v : E3, (f v • v) i := by
    have hcomm := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) hsmul
    simpa [EuclideanSpace.coe_proj] using hcomm.symm
  have heq : (fun v : E3 ↦ v i * f v) = fun v : E3 ↦ (f v • v) i := by
    funext v; simp [PiLp.smul_apply, smul_eq_mul, mul_comm]
  rw [heq, ← hproj, hf.2.1, PiLp.zero_apply]

/-- Directional temperature `I_i(f) = ∫ v, f v * (v i)²`. -/
def dirTemp (f : E3 → ℝ) (i : Fin 3) : ℝ := ∫ v, f v * (v i) ^ 2

/-- Unfolding lemma for `dirTemp`. -/
theorem dirTemp_def (f : E3 → ℝ) (i : Fin 3) :
    dirTemp f i = ∫ v, f v * (v i) ^ 2 := rfl

/-- Nonnegativity of `dirTemp` when `f ≥ 0`. -/
theorem dirTemp_nonneg {f : E3 → ℝ} (hf0 : ∀ v, 0 ≤ f v) (i : Fin 3) :
    0 ≤ dirTemp f i := by
  rw [dirTemp_def]
  exact integral_nonneg fun v ↦ mul_nonneg (hf0 v) (sq_nonneg _)

/-- Sum of directional temperatures `∑ i, I_i(f) = 3` for a nonnegative normalized density `f`. -/
theorem sum_dirTemp_eq_three {f : E3 → ℝ} (hf : IsNormalizedDensity f) (hf0 : ∀ v, 0 ≤ f v) :
    ∑ i : Fin 3, dirTemp f i = 3 := by
  have hint : ∀ i : Fin 3, Integrable (fun v : E3 ↦ f v * (v i) ^ 2) volume := fun i ↦ by
    simpa only [sq, mul_assoc] using hf.integrable_coord_mul_coord hf0 i i
  simp_rw [dirTemp_def]
  rw [← integral_finsetSum Finset.univ (fun i _ ↦ hint i)]
  have hsum : (fun v : E3 ↦ ∑ i : Fin 3, f v * (v i) ^ 2) = fun v ↦ ‖v‖ ^ 2 * f v := by
    funext v
    rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs, mul_comm (f v)]
  rw [hsum, hf.2.2]

private lemma aestronglyMeasurable_of_mul_norm_sq {f : E3 → ℝ}
    (hf_meas : AEStronglyMeasurable (fun v ↦ ‖v‖ ^ 2 * f v) volume) :
    AEStronglyMeasurable f volume := by
  have hzero : (volume : Measure E3) ({(0 : E3)} : Set E3) = 0 := measure_singleton (0 : E3)
  have hae : (fun v : E3 ↦ (‖v‖ ^ 2)⁻¹ * (‖v‖ ^ 2 * f v)) =ᵐ[volume] f := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun v hv ↦ ?_) hzero
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hv ⊢
    by_contra h0
    have hns : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h0)
    exact hv (by field_simp [hns])
  have hmeas_inv : Measurable fun v : E3 ↦ (‖v‖ ^ 2)⁻¹ :=
    (continuous_norm.measurable.pow_const 2).inv
  exact (hmeas_inv.aestronglyMeasurable.mul hf_meas).congr hae

/-- Orthogonal diagonalization of the covariance matrix: given a measurable
density `f` with `v ↦ ‖v‖² * |f v|` integrable, there exists a linear isometry equivalence `U`
such that `∫ v, f (U v) * v i * v j = 0` for all `i ≠ j`. -/
theorem exists_linearIsometryEquiv_offDiag_cov_eq_zero {f : E3 → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf2 : Integrable (fun v ↦ ‖v‖ ^ 2 * |f v|) volume) :
    ∃ U : E3 ≃ₗᵢ[ℝ] E3, ∀ i j : Fin 3, i ≠ j → ∫ v, f (U v) * v i * v j = 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ ∫ v, f v * v i * v j
  have hM_herm : M.IsHermitian := by
    ext i j
    simp only [M, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
    congr 1; funext v; ring
  have hint : ∀ a b : Fin 3, Integrable (fun v : E3 ↦ f v * v a * v b) volume := fun a b ↦ by
    have hmeas : AEStronglyMeasurable (fun v : E3 ↦ f v * v a * v b) volume :=
      ((hf_meas.mul (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.aestronglyMeasurable).mul
        (EuclideanSpace.proj (𝕜 := ℝ) b).continuous.aestronglyMeasurable)
    refine hf2.mono' hmeas (ae_of_all _ fun v ↦ ?_)
    have hva : |v a| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le v a
    have hvb : |v b| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le v b
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |f v| * |v a| * |v b|
        ≤ |f v| * ‖v‖ * ‖v‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hva (abs_nonneg _)) hvb
            (abs_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg v))
      _ = ‖v‖ ^ 2 * |f v| := by ring
  let b := hM_herm.eigenvectorBasis
  refine ⟨b.repr.symm, fun i j hij ↦ ?_⟩
  have hcoord : ∀ k : Fin 3, ∀ w : E3, b.repr w k = ⟪b k, w⟫_ℝ := fun k w ↦
    b.repr_apply_apply w k
  have hcov : ∀ a c : Fin 3,
      ∫ v : E3, f (b.repr.symm v) * v a * v c =
        ∑ p : Fin 3, ∑ q : Fin 3, b a p * b c q * M p q := by
    intro a c
    have hinv : (∫ v : E3, f (b.repr.symm v) * v a * v c) =
        ∫ w : E3, f w * ⟪b a, w⟫_ℝ * ⟪b c, w⟫_ℝ := by
      have hmp_pres :
          MeasurePreserving (b.repr.symm.toHomeomorph.toMeasurableEquiv) volume volume :=
        b.repr.symm.measurePreserving
      rw [← hmp_pres.integral_comp' (g := fun w : E3 ↦ f w * ⟪b a, w⟫_ℝ * ⟪b c, w⟫_ℝ)]
      congr 1; funext v
      have hv_a : ⟪b a, b.repr.symm v⟫_ℝ = v a := by
        rw [← hcoord a (b.repr.symm v), b.repr.apply_symm_apply]
      have hv_c : ⟪b c, b.repr.symm v⟫_ℝ = v c := by
        rw [← hcoord c (b.repr.symm v), b.repr.apply_symm_apply]
      simp only [Homeomorph.toMeasurableEquiv_coe, LinearIsometryEquiv.coe_toHomeomorph]
      rw [hv_a, hv_c]
    rw [hinv]
    have hexp : (fun w : E3 ↦ f w * ⟪b a, w⟫_ℝ * ⟪b c, w⟫_ℝ) =
        fun w : E3 ↦ ∑ p : Fin 3, ∑ q : Fin 3, (b a p * b c q) * (f w * w p * w q) := by
      funext w
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
      ring
    rw [hexp, integral_finsetSum Finset.univ (fun p _ ↦ ?_)]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [integral_finsetSum Finset.univ (fun q _ ↦ (hint p q).const_mul _)]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [integral_const_mul]
      change b a p * b c q * ∫ v : E3, f v * v p * v q = b a p * b c q * M p q
      rfl
    · exact integrable_finsetSum Finset.univ fun q _ ↦ (hint p q).const_mul _
  rw [hcov i j]
  have heig : ∀ p : Fin 3, ∑ q : Fin 3, M p q * b j q = hM_herm.eigenvalues j * b j p := by
    intro p
    have hmul := congrFun (hM_herm.mulVec_eigenvectorBasis j) p
    simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using hmul
  calc ∑ p : Fin 3, ∑ q : Fin 3, b i p * b j q * M p q
      = ∑ p : Fin 3, b i p * ∑ q : Fin 3, M p q * b j q := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ by ring
    _ = ∑ p : Fin 3, b i p * (hM_herm.eigenvalues j * b j p) := by
          refine Finset.sum_congr rfl fun p _ ↦ by rw [heig p]
    _ = hM_herm.eigenvalues j * ⟪b i, b j⟫_ℝ := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ by ring
    _ = 0 := by rw [b.orthonormal.2 hij, mul_zero]

/-- Orthogonal diagonalization wrapper for a nonnegative density `f` satisfying
`Integrable (fun v ↦ ‖v‖ ^ 2 * f v) volume`. -/
theorem exists_linearIsometryEquiv_offDiag_cov_eq_zero_of_nonneg {f : E3 → ℝ}
    (hf0 : ∀ v, 0 ≤ f v) (hf2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v) volume) :
    ∃ U : E3 ≃ₗᵢ[ℝ] E3, ∀ i j : Fin 3, i ≠ j → ∫ v, f (U v) * v i * v j = 0 := by
  have hf_meas : AEStronglyMeasurable f volume :=
    aestronglyMeasurable_of_mul_norm_sq hf2.aestronglyMeasurable
  have hf2_abs : Integrable (fun v ↦ ‖v‖ ^ 2 * |f v|) volume :=
    hf2.congr (ae_of_all _ fun v ↦ by dsimp only; rw [abs_of_nonneg (hf0 v)])
  exact exists_linearIsometryEquiv_offDiag_cov_eq_zero hf_meas hf2_abs

end Normalization

/-! ### 3. Weighted `L^p_q(ℝ³)` spaces and norms (Remark 1) -/

section WeightedLp

/-- Membership in the weighted space `L^p_q(ℝ³)` (Remark 1): `f` is a.e. strongly measurable
and `v ↦ (1 + ‖v‖²) ^ (p * q / 2) * |f v| ^ p` is integrable. -/
def MemWeightedLp (p q : ℝ) (f : E3 → ℝ) : Prop :=
  AEStronglyMeasurable f volume ∧
    Integrable (fun v ↦ (1 + ‖v‖ ^ 2) ^ (p * q / 2) * |f v| ^ p) volume

/-- Unfolding lemma for `MemWeightedLp`. -/
theorem memWeightedLp_def (p q : ℝ) (f : E3 → ℝ) :
    MemWeightedLp p q f ↔
      AEStronglyMeasurable f volume ∧
        Integrable (fun v ↦ (1 + ‖v‖ ^ 2) ^ (p * q / 2) * |f v| ^ p) volume := Iff.rfl

/-- Characterization of `MemWeightedLp`. -/
@[simp, grind =]
theorem memWeightedLp_iff (p q : ℝ) (f : E3 → ℝ) :
    MemWeightedLp p q f ↔
      AEStronglyMeasurable f volume ∧
        Integrable (fun v ↦ (1 + ‖v‖ ^ 2) ^ (p * q / 2) * |f v| ^ p) volume := Iff.rfl

/-- Weighted `L^p_q(ℝ³)` norm `(∫ v, (1 + ‖v‖²) ^ (p * q / 2) * |f v| ^ p) ^ (1 / p)`. -/
def weightedLpNorm (p q : ℝ) (f : E3 → ℝ) : ℝ :=
  (∫ v, (1 + ‖v‖ ^ 2) ^ (p * q / 2) * |f v| ^ p) ^ (1 / p)

/-- Unfolding lemma for `weightedLpNorm`. -/
theorem weightedLpNorm_def (p q : ℝ) (f : E3 → ℝ) :
    weightedLpNorm p q f = (∫ v, (1 + ‖v‖ ^ 2) ^ (p * q / 2) * |f v| ^ p) ^ (1 / p) := rfl

/-- Nonnegativity of `weightedLpNorm`. -/
theorem weightedLpNorm_nonneg (p q : ℝ) (f : E3 → ℝ) : 0 ≤ weightedLpNorm p q f := by
  rw [weightedLpNorm_def]
  refine Real.rpow_nonneg (integral_nonneg fun v ↦ mul_nonneg ?_ ?_) _
  · exact Real.rpow_nonneg (by positivity) _
  · exact Real.rpow_nonneg (abs_nonneg _) _

/-- Exact formula `‖f‖_{L^2_6}² = ∫ v, (1 + ‖v‖²) ^ 6 * f v ^ 2`. -/
theorem weightedLpNorm_two_six_sq (f : E3 → ℝ) :
    weightedLpNorm 2 6 f ^ 2 = ∫ v, (1 + ‖v‖ ^ 2) ^ 6 * f v ^ 2 := by
  rw [weightedLpNorm_def]
  have hint_nonneg : 0 ≤ ∫ v : E3, (1 + ‖v‖ ^ 2) ^ ((2 : ℝ) * 6 / 2) * |f v| ^ (2 : ℝ) :=
    integral_nonneg fun v ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (abs_nonneg _) _)
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hint_nonneg]
  have hexp : (1 / (2 : ℝ)) * ((2 : ℕ) : ℝ) = 1 := by norm_num
  rw [hexp, Real.rpow_one]
  congr 1; funext v
  have h1 : (2 : ℝ) * 6 / 2 = (6 : ℕ) := by norm_num
  rw [h1, Real.rpow_natCast, Real.rpow_two, sq_abs]

private lemma one_le_weight_six (v : E3) : (1 : ℝ) ≤ (1 + ‖v‖ ^ 2) ^ ((2 : ℝ) * 6 / 2) := by
  have h1 : (1 : ℝ) ≤ 1 + ‖v‖ ^ 2 := by linarith [sq_nonneg ‖v‖]
  have h6 : (2 : ℝ) * 6 / 2 = (6 : ℕ) := by norm_num
  rw [h6, Real.rpow_natCast]
  exact one_le_pow₀ h1

private lemma norm_pow_four_le_weight_six (v : E3) :
    ‖v‖ ^ 4 ≤ (1 + ‖v‖ ^ 2) ^ ((2 : ℝ) * 6 / 2) := by
  have h1 : (1 : ℝ) ≤ 1 + ‖v‖ ^ 2 := by linarith [sq_nonneg ‖v‖]
  have h6 : (2 : ℝ) * 6 / 2 = (6 : ℕ) := by norm_num
  rw [h6, Real.rpow_natCast]
  have hle : ‖v‖ ^ 2 ≤ 1 + ‖v‖ ^ 2 := by linarith
  calc ‖v‖ ^ 4
      = (‖v‖ ^ 2) ^ 2 := by ring
    _ ≤ (1 + ‖v‖ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hle 2
    _ ≤ (1 + ‖v‖ ^ 2) ^ 6 := pow_le_pow_right₀ h1 (by decide)

private lemma integrable_sq_of_memWeightedLp_two_six {f : E3 → ℝ} (hf : MemWeightedLp 2 6 f) :
    Integrable (fun v ↦ f v ^ 2) volume := by
  rw [memWeightedLp_iff] at hf
  refine hf.2.mono' (hf.1.pow 2) (ae_of_all _ fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc f v ^ 2
      = 1 * f v ^ 2 := (one_mul _).symm
    _ ≤ (1 + ‖v‖ ^ 2) ^ ((2 : ℝ) * 6 / 2) * |f v| ^ (2 : ℝ) := by
        rw [Real.rpow_two, sq_abs]
        exact mul_le_mul_of_nonneg_right (one_le_weight_six v) (sq_nonneg _)

/-- `MemWeightedLp 2 6 f` implies `MemLp f 2 volume`. -/
theorem memLp_two_of_memWeightedLp_two_six {f : E3 → ℝ} (hf : MemWeightedLp 2 6 f) :
    MemLp f 2 volume :=
  (memLp_two_iff_integrable_sq hf.1).mpr (integrable_sq_of_memWeightedLp_two_six hf)

private lemma integrable_norm_sq_mul_sq_of_memWeightedLp_two_six {f : E3 → ℝ}
    (hf : MemWeightedLp 2 6 f) :
    Integrable (fun v ↦ (‖v‖ ^ 2 * f v) ^ 2) volume := by
  rw [memWeightedLp_iff] at hf
  have hmeas : AEStronglyMeasurable (fun v : E3 ↦ (‖v‖ ^ 2 * f v) ^ 2) volume :=
    ((continuous_norm.aestronglyMeasurable.pow 2).mul hf.1).pow 2
  refine hf.2.mono' hmeas (ae_of_all _ fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc (‖v‖ ^ 2 * f v) ^ 2
      = ‖v‖ ^ 4 * f v ^ 2 := by ring
    _ ≤ (1 + ‖v‖ ^ 2) ^ ((2 : ℝ) * 6 / 2) * |f v| ^ (2 : ℝ) := by
        rw [Real.rpow_two, sq_abs]
        exact mul_le_mul_of_nonneg_right (norm_pow_four_le_weight_six v) (sq_nonneg _)

/-- `MemWeightedLp 2 6 f` implies `MemLp (fun v ↦ ‖v‖² * f v) 2 volume`. -/
theorem memLp_norm_sq_mul_of_memWeightedLp_two_six {f : E3 → ℝ} (hf : MemWeightedLp 2 6 f) :
    MemLp (fun v ↦ ‖v‖ ^ 2 * f v) 2 volume :=
  (memLp_two_iff_integrable_sq ((continuous_norm.aestronglyMeasurable.pow 2).mul hf.1)).mpr
    (integrable_norm_sq_mul_sq_of_memWeightedLp_two_six hf)

/-- Bound `(eLpNorm f 2 volume).toReal ≤ weightedLpNorm 2 6 f`. -/
theorem toReal_eLpNorm_two_le_weightedLpNorm_two_six {f : E3 → ℝ} (hf : MemWeightedLp 2 6 f) :
    (eLpNorm f 2 volume).toReal ≤ weightedLpNorm 2 6 f := by
  have hmem := memLp_two_of_memWeightedLp_two_six hf
  have hint_sq := integrable_sq_of_memWeightedLp_two_six hf
  rw [memWeightedLp_iff] at hf
  have hlp : (eLpNorm f 2 volume).toReal = (∫ v, f v ^ 2) ^ (1 / (2 : ℝ)) := by
    rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
      hmem.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs, one_div]
  rw [hlp, weightedLpNorm_def]
  refine Real.rpow_le_rpow (integral_nonneg fun v ↦ sq_nonneg _) ?_ (by positivity)
  refine integral_mono hint_sq hf.2 fun v ↦ ?_
  calc f v ^ 2
      = 1 * f v ^ 2 := (one_mul _).symm
    _ ≤ (1 + ‖v‖ ^ 2) ^ ((2 : ℝ) * 6 / 2) * |f v| ^ (2 : ℝ) := by
        rw [Real.rpow_two, sq_abs]
        exact mul_le_mul_of_nonneg_right (one_le_weight_six v) (sq_nonneg _)

/-- Bound `(eLpNorm (fun v ↦ ‖v‖² * f v) 2 volume).toReal ≤ weightedLpNorm 2 6 f`. -/
theorem toReal_eLpNorm_norm_sq_mul_le_weightedLpNorm_two_six {f : E3 → ℝ}
    (hf : MemWeightedLp 2 6 f) :
    (eLpNorm (fun v ↦ ‖v‖ ^ 2 * f v) 2 volume).toReal ≤ weightedLpNorm 2 6 f := by
  have hmem := memLp_norm_sq_mul_of_memWeightedLp_two_six hf
  have hint_sq := integrable_norm_sq_mul_sq_of_memWeightedLp_two_six hf
  rw [memWeightedLp_iff] at hf
  have hlp : (eLpNorm (fun v ↦ ‖v‖ ^ 2 * f v) 2 volume).toReal =
      (∫ v, (‖v‖ ^ 2 * f v) ^ 2) ^ (1 / (2 : ℝ)) := by
    rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
      hmem.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs, one_div]
  rw [hlp, weightedLpNorm_def]
  refine Real.rpow_le_rpow (integral_nonneg fun v ↦ sq_nonneg _) ?_ (by positivity)
  refine integral_mono hint_sq hf.2 fun v ↦ ?_
  calc (‖v‖ ^ 2 * f v) ^ 2
      = ‖v‖ ^ 4 * f v ^ 2 := by ring
    _ ≤ (1 + ‖v‖ ^ 2) ^ ((2 : ℝ) * 6 / 2) * |f v| ^ (2 : ℝ) := by
        rw [Real.rpow_two, sq_abs]
        exact mul_le_mul_of_nonneg_right (norm_pow_four_le_weight_six v) (sq_nonneg _)

end WeightedLp

/-! ### 4. Fisher information, Landau and Landau-Fermi-Dirac operators & dissipations -/

section OperatorsAndDissipation

/-- Fisher information `F(f) = ∫ v, ‖∇ f v‖² / f v`. -/
def fisherInfoDensity (f : E3 → ℝ) : ℝ := ∫ v, ‖∇ f v‖ ^ 2 / f v

/-- Unfolding lemma for `fisherInfoDensity`. -/
theorem fisherInfoDensity_def (f : E3 → ℝ) :
    fisherInfoDensity f = ∫ v, ‖∇ f v‖ ^ 2 / f v := rfl

/-- Relative Fisher information with respect to the standard Maxwellian:
`∫ v, ‖(f v)⁻¹ • ∇ f v + v‖² * f v`. -/
def relFisherInfo (f : E3 → ℝ) : ℝ := ∫ v, ‖(f v)⁻¹ • ∇ f v + v‖ ^ 2 * f v

/-- Unfolding lemma for `relFisherInfo`. -/
theorem relFisherInfo_def (f : E3 → ℝ) :
    relFisherInfo f = ∫ v, ‖(f v)⁻¹ • ∇ f v + v‖ ^ 2 * f v := rfl

/-- Relative Fisher information of `f` with respect to a reference density `M`:
`F_rel(f) = ∫ v, ‖(f v)⁻¹ • ∇ f v - (M v)⁻¹ • ∇ M v‖² * f v`. -/
def relFisherInfoWRT (f M : E3 → ℝ) : ℝ :=
  ∫ v, ‖(f v)⁻¹ • ∇ f v - (M v)⁻¹ • ∇ M v‖ ^ 2 * f v

/-- Unfolding lemma for `relFisherInfoWRT`. -/
theorem relFisherInfoWRT_def (f M : E3 → ℝ) :
    relFisherInfoWRT f M = ∫ v, ‖(f v)⁻¹ • ∇ f v - (M v)⁻¹ • ∇ M v‖ ^ 2 * f v := rfl

/-- Velocity divergence `∇_v · F(v) = ∑ i, ∂_i F_i(v)`. -/
def velDivergence (F : E3 → E3) (v : E3) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun u ↦ F u i) v (EuclideanSpace.single i 1)

/-- Unfolding lemma for `velDivergence`. -/
theorem velDivergence_def (F : E3 → E3) (v : E3) :
    velDivergence F v = ∑ i : Fin 3, fderiv ℝ (fun u ↦ F u i) v (EuclideanSpace.single i 1) := rfl

/-- Landau collision flux vector. -/
def landauFlux (γ : ℝ) (f : E3 → ℝ) (v : E3) : E3 :=
  ∫ w, ‖v - w‖ ^ (2 + γ) • orthProjPerp (v - w) (f w • ∇ f v - f v • ∇ f w)

/-- Unfolding lemma for `landauFlux`. -/
theorem landauFlux_def (γ : ℝ) (f : E3 → ℝ) (v : E3) :
    landauFlux γ f v =
      ∫ w, ‖v - w‖ ^ (2 + γ) • orthProjPerp (v - w) (f w • ∇ f v - f v • ∇ f w) := rfl

/-- Landau collision operator `Q_γ(f, f)(v) = ∇_v · (landauFlux γ f)(v)`. -/
def landauOperator (γ : ℝ) (f : E3 → ℝ) (v : E3) : ℝ :=
  velDivergence (landauFlux γ f) v

/-- Unfolding lemma for `landauOperator`. -/
theorem landauOperator_def (γ : ℝ) (f : E3 → ℝ) (v : E3) :
    landauOperator γ f v = velDivergence (landauFlux γ f) v := rfl

/-- Integrand of the Landau entropy dissipation `D_γ(f)`. -/
def landauDissipationIntegrand (γ : ℝ) (f : E3 → ℝ) (p : E3 × E3) : ℝ :=
  (1 / 2) * f p.1 * f p.2 * ‖p.1 - p.2‖ ^ (2 + γ) *
    ⟪orthProjPerp (p.1 - p.2) ((f p.1)⁻¹ • ∇ f p.1 - (f p.2)⁻¹ • ∇ f p.2),
      (f p.1)⁻¹ • ∇ f p.1 - (f p.2)⁻¹ • ∇ f p.2⟫_ℝ

/-- Unfolding lemma for `landauDissipationIntegrand`. -/
theorem landauDissipationIntegrand_def (γ : ℝ) (f : E3 → ℝ) (p : E3 × E3) :
    landauDissipationIntegrand γ f p =
      (1 / 2) * f p.1 * f p.2 * ‖p.1 - p.2‖ ^ (2 + γ) *
        ⟪orthProjPerp (p.1 - p.2) ((f p.1)⁻¹ • ∇ f p.1 - (f p.2)⁻¹ • ∇ f p.2),
          (f p.1)⁻¹ • ∇ f p.1 - (f p.2)⁻¹ • ∇ f p.2⟫_ℝ := rfl

/-- Landau entropy dissipation `D_γ(f)`. -/
def landauDissipation (γ : ℝ) (f : E3 → ℝ) : ℝ :=
  ∫ p, landauDissipationIntegrand γ f p ∂(volume.prod volume)

/-- Unfolding lemma for `landauDissipation`. -/
theorem landauDissipation_def (γ : ℝ) (f : E3 → ℝ) :
    landauDissipation γ f = ∫ p, landauDissipationIntegrand γ f p ∂(volume.prod volume) := rfl

/-- Antisymmetric cross term `q_{i,j}^f(v, w)`. -/
def landauCrossTerm (f : E3 → ℝ) (i j : Fin 3) (v w : E3) : ℝ :=
  (v i - w i) * (∇ f v j / f v - ∇ f w j / f w) -
    (v j - w j) * (∇ f v i / f v - ∇ f w i / f w)

/-- Unfolding lemma for `landauCrossTerm`. -/
theorem landauCrossTerm_def (f : E3 → ℝ) (i j : Fin 3) (v w : E3) :
    landauCrossTerm f i j v w =
      (v i - w i) * (∇ f v j / f v - ∇ f w j / f w) -
        (v j - w j) * (∇ f v i / f v - ∇ f w i / f w) := rfl

/-- Nonnegativity of `landauDissipationIntegrand` when `f ≥ 0`. -/
theorem landauDissipationIntegrand_nonneg {γ : ℝ} {f : E3 → ℝ} (hf0 : ∀ v, 0 ≤ f v)
    (p : E3 × E3) : 0 ≤ landauDissipationIntegrand γ f p := by
  rw [landauDissipationIntegrand_def]
  refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hf0 p.1)) (hf0 p.2))
    (Real.rpow_nonneg (norm_nonneg _) _)) (inner_orthProjPerp_nonneg _ _)

/-- Nonnegativity of `landauDissipation` when `f ≥ 0`. -/
theorem landauDissipation_nonneg {γ : ℝ} {f : E3 → ℝ} (hf0 : ∀ v, 0 ≤ f v) :
    0 ≤ landauDissipation γ f := by
  rw [landauDissipation_def]
  exact integral_nonneg (landauDissipationIntegrand_nonneg hf0)

/-- Antisymmetry of `landauCrossTerm` in indices: `q_{j,i}^f(v, w) = -q_{i,j}^f(v, w)`. -/
theorem landauCrossTerm_swap_idx (f : E3 → ℝ) (i j : Fin 3) (v w : E3) :
    landauCrossTerm f j i v w = -landauCrossTerm f i j v w := by
  simp only [landauCrossTerm_def]; ring

/-- Symmetry of `landauCrossTerm` in velocity arguments: `q_{i,j}^f(w, v) = q_{i,j}^f(v, w)`. -/
theorem landauCrossTerm_comm (f : E3 → ℝ) (i j : Fin 3) (v w : E3) :
    landauCrossTerm f i j w v = landauCrossTerm f i j v w := by
  simp only [landauCrossTerm_def]; ring

/-- Pointwise cross-term decomposition of `landauDissipationIntegrand` for `0 ≤ γ`. -/
theorem landauDissipationIntegrand_eq_crossTerm {γ : ℝ} (hγ : 0 ≤ γ) (f : E3 → ℝ)
    (p : E3 × E3) :
    landauDissipationIntegrand γ f p =
      (1 / 2) * f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ *
        ∑ i : Fin 3, landauCrossTerm f i (i + 1) p.1 p.2 ^ 2 := by
  rw [landauDissipationIntegrand_def, mul_assoc ((1 / 2) * f p.1 * f p.2),
    rpow_two_add_mul_inner_orthProjPerp hγ,
    ← mul_assoc ((1 / 2) * f p.1 * f p.2)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [landauCrossTerm_def]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inv_mul_eq_div]

private lemma aestronglyMeasurable_crossTerm_aux {g : E3 → ℝ}
    (hg_meas : AEStronglyMeasurable g volume) {f : E3 → ℝ} (i j : Fin 3) :
    AEStronglyMeasurable (fun p : E3 × E3 ↦
      (p.1 i - p.2 i) * (∇ f p.1 j / g p.1 - ∇ f p.2 j / g p.2) -
        (p.1 j - p.2 j) * (∇ f p.1 i / g p.1 - ∇ f p.2 i / g p.2)) (volume.prod volume) := by
  have hg1 : AEStronglyMeasurable (fun p : E3 × E3 ↦ g p.1) (volume.prod volume) :=
    hg_meas.comp_quasiMeasurePreserving MeasureTheory.Measure.quasiMeasurePreserving_fst
  have hg2 : AEStronglyMeasurable (fun p : E3 × E3 ↦ g p.2) (volume.prod volume) :=
    hg_meas.comp_quasiMeasurePreserving MeasureTheory.Measure.quasiMeasurePreserving_snd
  have hgrad : Measurable fun v : E3 ↦ ∇ f v := TauCeti.measurable_gradient f
  have hgr1 : ∀ k : Fin 3, AEStronglyMeasurable (fun p : E3 × E3 ↦ ∇ f p.1 k)
      (volume.prod volume) := fun k ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp
      (hgrad.comp measurable_fst)).aestronglyMeasurable
  have hgr2 : ∀ k : Fin 3, AEStronglyMeasurable (fun p : E3 × E3 ↦ ∇ f p.2 k)
      (volume.prod volume) := fun k ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp
      (hgrad.comp measurable_snd)).aestronglyMeasurable
  have hp1 : ∀ k : Fin 3, AEStronglyMeasurable (fun p : E3 × E3 ↦ p.1 k)
      (volume.prod volume) := fun k ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_fst).aestronglyMeasurable
  have hp2 : ∀ k : Fin 3, AEStronglyMeasurable (fun p : E3 × E3 ↦ p.2 k)
      (volume.prod volume) := fun k ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_snd).aestronglyMeasurable
  have hdiv1 : ∀ k : Fin 3, AEStronglyMeasurable (fun p : E3 × E3 ↦ ∇ f p.1 k / g p.1)
      (volume.prod volume) := fun k ↦
    (hgr1 k).aemeasurable.div hg1.aemeasurable |>.aestronglyMeasurable
  have hdiv2 : ∀ k : Fin 3, AEStronglyMeasurable (fun p : E3 × E3 ↦ ∇ f p.2 k / g p.2)
      (volume.prod volume) := fun k ↦
    (hgr2 k).aemeasurable.div hg2.aemeasurable |>.aestronglyMeasurable
  exact (((hp1 i).sub (hp2 i)).mul ((hdiv1 j).sub (hdiv2 j))).sub
    (((hp1 j).sub (hp2 j)).mul ((hdiv1 i).sub (hdiv2 i)))

private lemma crossTerm_sq_le_sum {Q : Fin 3 → Fin 3 → E3 → E3 → ℝ}
    (hswap : ∀ i j v w, Q j i v w = -Q i j v w) {i j : Fin 3} (hij : i ≠ j) (p : E3 × E3) :
    Q i j p.1 p.2 ^ 2 ≤ ∑ k : Fin 3, Q k (k + 1) p.1 p.2 ^ 2 := by
  have hmem : ∀ a : Fin 3, Q a (a + 1) p.1 p.2 ^ 2 ≤ ∑ k : Fin 3, Q k (k + 1) p.1 p.2 ^ 2 :=
    fun a ↦ Finset.single_le_sum (f := fun k ↦ Q k (k + 1) p.1 p.2 ^ 2)
      (fun k _ ↦ sq_nonneg _) (Finset.mem_univ a)
  have hswap_sq : ∀ a b : Fin 3, Q a b p.1 p.2 ^ 2 = Q b a p.1 p.2 ^ 2 := fun a b ↦ by
    rw [hswap b a, neg_sq]
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact hmem 0
  · change Q 0 2 p.1 p.2 ^ 2 ≤ _; rw [hswap_sq 0 2]; exact hmem 2
  · change Q 1 0 p.1 p.2 ^ 2 ≤ _; rw [hswap_sq 1 0]; exact hmem 0
  · exact absurd rfl hij
  · exact hmem 1
  · exact hmem 2
  · change Q 2 1 p.1 p.2 ^ 2 ≤ _; rw [hswap_sq 2 1]; exact hmem 1
  · exact absurd rfl hij

private lemma integrable_crossTerm_sq_of_bound {γ : ℝ} {g : E3 → ℝ}
    {Q : Fin 3 → Fin 3 → E3 → E3 → ℝ}
    {D : E3 × E3 → ℝ} (hg_meas : AEStronglyMeasurable g volume) (hg0 : ∀ v, 0 ≤ g v)
    (hQ_meas : ∀ i j, AEStronglyMeasurable (fun p : E3 × E3 ↦ Q i j p.1 p.2)
      (volume.prod volume))
    (hswap : ∀ i j v w, Q j i v w = -Q i j v w)
    (_hD_nn : ∀ p, 0 ≤ D p) (hD_int : Integrable D (volume.prod volume))
    (hD_eq : ∀ p, D p = (1 / 2) * g p.1 * g p.2 * ‖p.1 - p.2‖ ^ γ *
      ∑ k : Fin 3, Q k (k + 1) p.1 p.2 ^ 2)
    {i j : Fin 3} (hij : i ≠ j) :
    Integrable (fun p : E3 × E3 ↦ g p.1 * g p.2 * ‖p.1 - p.2‖ ^ γ * Q i j p.1 p.2 ^ 2)
      (volume.prod volume) := by
  have hg1 : AEStronglyMeasurable (fun p : E3 × E3 ↦ g p.1) (volume.prod volume) :=
    hg_meas.comp_quasiMeasurePreserving MeasureTheory.Measure.quasiMeasurePreserving_fst
  have hg2 : AEStronglyMeasurable (fun p : E3 × E3 ↦ g p.2) (volume.prod volume) :=
    hg_meas.comp_quasiMeasurePreserving MeasureTheory.Measure.quasiMeasurePreserving_snd
  have hnorm : AEStronglyMeasurable (fun p : E3 × E3 ↦ ‖p.1 - p.2‖ ^ γ) (volume.prod volume) :=
    ((continuous_fst.sub continuous_snd).norm.measurable.pow_const γ).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun p : E3 × E3 ↦
      g p.1 * g p.2 * ‖p.1 - p.2‖ ^ γ * Q i j p.1 p.2 ^ 2) (volume.prod volume) :=
    (((hg1.mul hg2).mul hnorm).mul ((hQ_meas i j).pow 2))
  refine (hD_int.const_mul 2).mono' hmeas (ae_of_all _ fun p ↦ ?_)
  have hnn : 0 ≤ g p.1 * g p.2 * ‖p.1 - p.2‖ ^ γ * Q i j p.1 p.2 ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (hg0 p.1) (hg0 p.2)) (Real.rpow_nonneg (norm_nonneg _) _))
      (sq_nonneg _)
  rw [Real.norm_of_nonneg hnn]
  have hpre : 0 ≤ g p.1 * g p.2 * ‖p.1 - p.2‖ ^ γ :=
    mul_nonneg (mul_nonneg (hg0 p.1) (hg0 p.2)) (Real.rpow_nonneg (norm_nonneg _) _)
  calc g p.1 * g p.2 * ‖p.1 - p.2‖ ^ γ * Q i j p.1 p.2 ^ 2
      ≤ g p.1 * g p.2 * ‖p.1 - p.2‖ ^ γ * ∑ k : Fin 3, Q k (k + 1) p.1 p.2 ^ 2 :=
        mul_le_mul_of_nonneg_left (crossTerm_sq_le_sum hswap hij p) hpre
    _ = ((2 : ℝ) • D) p := by rw [Pi.smul_apply, smul_eq_mul, hD_eq p]; ring

private lemma integral_crossTerm_sq_le_of_bound {γ : ℝ} {g : E3 → ℝ}
    {Q : Fin 3 → Fin 3 → E3 → E3 → ℝ} {D : E3 × E3 → ℝ}
    (hg_meas : AEStronglyMeasurable g volume) (hg0 : ∀ v, 0 ≤ g v)
    (hQ_meas : ∀ i j, AEStronglyMeasurable (fun p : E3 × E3 ↦ Q i j p.1 p.2) (volume.prod volume))
    (hswap : ∀ i j v w, Q j i v w = -Q i j v w)
    (hD_nn : ∀ p, 0 ≤ D p) (hD_int : Integrable D (volume.prod volume))
    (hD_eq : ∀ p, D p = (1 / 2) * g p.1 * g p.2 * ‖p.1 - p.2‖ ^ γ *
      ∑ k : Fin 3, Q k (k + 1) p.1 p.2 ^ 2)
    {i j : Fin 3} (hij : i ≠ j) :
    ∫ p, g p.1 * g p.2 * ‖p.1 - p.2‖ ^ γ * Q i j p.1 p.2 ^ 2 ∂(volume.prod volume) ≤
      2 * ∫ p, D p ∂(volume.prod volume) := by
  have hint_ij := integrable_crossTerm_sq_of_bound hg_meas hg0 hQ_meas hswap hD_nn hD_int hD_eq hij
  rw [← integral_const_mul]
  refine integral_mono hint_ij (hD_int.const_mul 2) fun p ↦ ?_
  rw [hD_eq p]
  have hpre : 0 ≤ g p.1 * g p.2 * ‖p.1 - p.2‖ ^ γ :=
    mul_nonneg (mul_nonneg (hg0 p.1) (hg0 p.2)) (Real.rpow_nonneg (norm_nonneg _) _)
  calc g p.1 * g p.2 * ‖p.1 - p.2‖ ^ γ * Q i j p.1 p.2 ^ 2
      ≤ g p.1 * g p.2 * ‖p.1 - p.2‖ ^ γ * ∑ k : Fin 3, Q k (k + 1) p.1 p.2 ^ 2 :=
        mul_le_mul_of_nonneg_left (crossTerm_sq_le_sum hswap hij p) hpre
    _ = 2 * ((1 / 2) * g p.1 * g p.2 * ‖p.1 - p.2‖ ^ γ *
          ∑ k : Fin 3, Q k (k + 1) p.1 p.2 ^ 2) := by ring

/-- Cross-term formula for Landau entropy dissipation:
`D_γ(f) = (1 / 2) * ∑ i, ∫ p, f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ * (q_{i,i+1}^f(p.1, p.2))²`. -/
theorem landauDissipation_eq_half_sum_crossTerm {γ : ℝ} (hγ : 0 ≤ γ) {f : E3 → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf0 : ∀ v, 0 ≤ f v)
    (hint : Integrable (landauDissipationIntegrand γ f) (volume.prod volume)) :
    landauDissipation γ f =
      (1 / 2) * ∑ i : Fin 3,
        ∫ p, f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ * landauCrossTerm f i (i + 1) p.1 p.2 ^ 2
          ∂(volume.prod volume) := by
  have hterm : ∀ i : Fin 3,
      Integrable (fun p : E3 × E3 ↦
        f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ * landauCrossTerm f i (i + 1) p.1 p.2 ^ 2)
        (volume.prod volume) := fun i ↦
    integrable_crossTerm_sq_of_bound hf_meas hf0
      (fun a b ↦ aestronglyMeasurable_crossTerm_aux hf_meas a b)
      (landauCrossTerm_swap_idx f) (landauDissipationIntegrand_nonneg hf0) hint
      (landauDissipationIntegrand_eq_crossTerm hγ f) (by fin_cases i <;> decide)
  rw [landauDissipation_def]
  have hdecomp : landauDissipationIntegrand γ f =
      fun p : E3 × E3 ↦ ∑ i : Fin 3,
        (1 / 2) * (f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ * landauCrossTerm f i (i + 1) p.1 p.2 ^ 2) := by
    funext p
    rw [landauDissipationIntegrand_eq_crossTerm hγ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdecomp, integral_finsetSum Finset.univ (fun i _ ↦ (hterm i).const_mul (1 / 2)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul]

/-- Integrability of a single cross-term integrand for `i ≠ j` under `0 ≤ γ`. -/
theorem integrable_landauCrossTerm_sq {γ : ℝ} (hγ : 0 ≤ γ) {f : E3 → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf0 : ∀ v, 0 ≤ f v)
    (hint : Integrable (landauDissipationIntegrand γ f) (volume.prod volume))
    {i j : Fin 3} (hij : i ≠ j) :
    Integrable (fun p : E3 × E3 ↦
      f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ * landauCrossTerm f i j p.1 p.2 ^ 2)
      (volume.prod volume) :=
  integrable_crossTerm_sq_of_bound hf_meas hf0
    (fun a b ↦ aestronglyMeasurable_crossTerm_aux hf_meas a b)
    (landauCrossTerm_swap_idx f) (landauDissipationIntegrand_nonneg hf0) hint
    (landauDissipationIntegrand_eq_crossTerm hγ f) hij

/-- Single-pair bound for `i ≠ j`:
`∫ p, f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ * (q_{i,j}^f(p.1, p.2))² ≤ 2 * D_γ(f)`. -/
theorem integral_landauCrossTerm_sq_le {γ : ℝ} (hγ : 0 ≤ γ) {f : E3 → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf0 : ∀ v, 0 ≤ f v)
    (hint : Integrable (landauDissipationIntegrand γ f) (volume.prod volume))
    {i j : Fin 3} (hij : i ≠ j) :
    ∫ p, f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ * landauCrossTerm f i j p.1 p.2 ^ 2
        ∂(volume.prod volume) ≤ 2 * landauDissipation γ f := by
  rw [landauDissipation_def]
  exact integral_crossTerm_sq_le_of_bound hf_meas hf0
    (fun a b ↦ aestronglyMeasurable_crossTerm_aux hf_meas a b)
    (landauCrossTerm_swap_idx f) (landauDissipationIntegrand_nonneg hf0) hint
    (landauDissipationIntegrand_eq_crossTerm hγ f) hij

/-- Landau-Fermi-Dirac collision flux vector. -/
def lfdFlux (γ ε : ℝ) (f : E3 → ℝ) (v : E3) : E3 :=
  ∫ w, ‖v - w‖ ^ (2 + γ) •
    orthProjPerp (v - w) ((f w * (1 - ε * f w)) • ∇ f v - (f v * (1 - ε * f v)) • ∇ f w)

/-- Unfolding lemma for `lfdFlux`. -/
theorem lfdFlux_def (γ ε : ℝ) (f : E3 → ℝ) (v : E3) :
    lfdFlux γ ε f v =
      ∫ w, ‖v - w‖ ^ (2 + γ) •
        orthProjPerp (v - w) ((f w * (1 - ε * f w)) • ∇ f v - (f v * (1 - ε * f v)) • ∇ f w) :=
  rfl

/-- Landau-Fermi-Dirac collision operator. -/
def lfdOperator (γ ε : ℝ) (f : E3 → ℝ) (v : E3) : ℝ :=
  velDivergence (lfdFlux γ ε f) v

/-- Unfolding lemma for `lfdOperator`. -/
theorem lfdOperator_def (γ ε : ℝ) (f : E3 → ℝ) (v : E3) :
    lfdOperator γ ε f v = velDivergence (lfdFlux γ ε f) v := rfl

/-- Integrand of the Landau-Fermi-Dirac entropy dissipation `D_{γ,LFD}(f)`. -/
def lfdDissipationIntegrand (γ ε : ℝ) (f : E3 → ℝ) (p : E3 × E3) : ℝ :=
  (1 / 2) * f p.1 * (1 - ε * f p.1) * f p.2 * (1 - ε * f p.2) * ‖p.1 - p.2‖ ^ (2 + γ) *
    ⟪orthProjPerp (p.1 - p.2)
        ((f p.1 * (1 - ε * f p.1))⁻¹ • ∇ f p.1 - (f p.2 * (1 - ε * f p.2))⁻¹ • ∇ f p.2),
      (f p.1 * (1 - ε * f p.1))⁻¹ • ∇ f p.1 - (f p.2 * (1 - ε * f p.2))⁻¹ • ∇ f p.2⟫_ℝ

/-- Unfolding lemma for `lfdDissipationIntegrand`. -/
theorem lfdDissipationIntegrand_def (γ ε : ℝ) (f : E3 → ℝ) (p : E3 × E3) :
    lfdDissipationIntegrand γ ε f p =
      (1 / 2) * f p.1 * (1 - ε * f p.1) * f p.2 * (1 - ε * f p.2) * ‖p.1 - p.2‖ ^ (2 + γ) *
        ⟪orthProjPerp (p.1 - p.2)
            ((f p.1 * (1 - ε * f p.1))⁻¹ • ∇ f p.1 - (f p.2 * (1 - ε * f p.2))⁻¹ • ∇ f p.2),
          (f p.1 * (1 - ε * f p.1))⁻¹ • ∇ f p.1 -
            (f p.2 * (1 - ε * f p.2))⁻¹ • ∇ f p.2⟫_ℝ := rfl

/-- Landau-Fermi-Dirac entropy dissipation `D_{γ,LFD}(f)`. -/
def lfdDissipation (γ ε : ℝ) (f : E3 → ℝ) : ℝ :=
  ∫ p, lfdDissipationIntegrand γ ε f p ∂(volume.prod volume)

/-- Unfolding lemma for `lfdDissipation`. -/
theorem lfdDissipation_def (γ ε : ℝ) (f : E3 → ℝ) :
    lfdDissipation γ ε f = ∫ p, lfdDissipationIntegrand γ ε f p ∂(volume.prod volume) := rfl

/-- Logarithmic integral `K := ε⁻¹ * ∫ v, log (1 - ε * f v)` in LFD estimates. -/
def lfdLogIntegral (ε : ℝ) (f : E3 → ℝ) : ℝ := ε⁻¹ * ∫ v, Real.log (1 - ε * f v)

/-- Unfolding lemma for `lfdLogIntegral`. -/
theorem lfdLogIntegral_def (ε : ℝ) (f : E3 → ℝ) :
    lfdLogIntegral ε f = ε⁻¹ * ∫ v, Real.log (1 - ε * f v) := rfl

/-- Quantum Fisher-type functional `∫ v, ‖(f v * (1 - ε * f v))⁻¹ • ∇ f v - K • v‖² * f v`. -/
def lfdFisherFunctional (ε : ℝ) (f : E3 → ℝ) : ℝ :=
  ∫ v, ‖(f v * (1 - ε * f v))⁻¹ • ∇ f v - lfdLogIntegral ε f • v‖ ^ 2 * f v

/-- Unfolding lemma for `lfdFisherFunctional`. -/
theorem lfdFisherFunctional_def (ε : ℝ) (f : E3 → ℝ) :
    lfdFisherFunctional ε f =
      ∫ v, ‖(f v * (1 - ε * f v))⁻¹ • ∇ f v - lfdLogIntegral ε f • v‖ ^ 2 * f v := rfl

/-- Antisymmetric LFD cross term `r_{i,j}^f(v, w)`. -/
def lfdCrossTerm (ε : ℝ) (f : E3 → ℝ) (i j : Fin 3) (v w : E3) : ℝ :=
  (v i - w i) * (∇ f v j / (f v * (1 - ε * f v)) - ∇ f w j / (f w * (1 - ε * f w))) -
    (v j - w j) * (∇ f v i / (f v * (1 - ε * f v)) - ∇ f w i / (f w * (1 - ε * f w)))

/-- Unfolding lemma for `lfdCrossTerm`. -/
theorem lfdCrossTerm_def (ε : ℝ) (f : E3 → ℝ) (i j : Fin 3) (v w : E3) :
    lfdCrossTerm ε f i j v w =
      (v i - w i) * (∇ f v j / (f v * (1 - ε * f v)) - ∇ f w j / (f w * (1 - ε * f w))) -
        (v j - w j) * (∇ f v i / (f v * (1 - ε * f v)) - ∇ f w i / (f w * (1 - ε * f w))) := rfl

/-- Nonnegativity of `lfdDissipationIntegrand` when `0 ≤ f` and `0 ≤ 1 - ε * f`. -/
theorem lfdDissipationIntegrand_nonneg {γ ε : ℝ} {f : E3 → ℝ} (hf0 : ∀ v, 0 ≤ f v)
    (hf1 : ∀ v, 0 ≤ 1 - ε * f v) (p : E3 × E3) :
    0 ≤ lfdDissipationIntegrand γ ε f p := by
  rw [lfdDissipationIntegrand_def]
  refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (by norm_num) (hf0 p.1)) (hf1 p.1)) (hf0 p.2)) (hf1 p.2))
    (Real.rpow_nonneg (norm_nonneg _) _)) (inner_orthProjPerp_nonneg _ _)

/-- Nonnegativity of `lfdDissipation` when `0 ≤ f` and `0 ≤ 1 - ε * f`. -/
theorem lfdDissipation_nonneg {γ ε : ℝ} {f : E3 → ℝ} (hf0 : ∀ v, 0 ≤ f v)
    (hf1 : ∀ v, 0 ≤ 1 - ε * f v) : 0 ≤ lfdDissipation γ ε f := by
  rw [lfdDissipation_def]
  exact integral_nonneg (lfdDissipationIntegrand_nonneg hf0 hf1)

/-- Antisymmetry of `lfdCrossTerm` in indices: `r_{j,i}^f(v, w) = -r_{i,j}^f(v, w)`. -/
theorem lfdCrossTerm_swap_idx (ε : ℝ) (f : E3 → ℝ) (i j : Fin 3) (v w : E3) :
    lfdCrossTerm ε f j i v w = -lfdCrossTerm ε f i j v w := by
  simp only [lfdCrossTerm_def]; ring

/-- Symmetry of `lfdCrossTerm` in velocity arguments: `r_{i,j}^f(w, v) = r_{i,j}^f(v, w)`. -/
theorem lfdCrossTerm_comm (ε : ℝ) (f : E3 → ℝ) (i j : Fin 3) (v w : E3) :
    lfdCrossTerm ε f i j w v = lfdCrossTerm ε f i j v w := by
  simp only [lfdCrossTerm_def]; ring

/-- Pointwise cross-term decomposition of `lfdDissipationIntegrand` for `0 ≤ γ`. -/
theorem lfdDissipationIntegrand_eq_crossTerm {γ : ℝ} (hγ : 0 ≤ γ) (ε : ℝ) (f : E3 → ℝ)
    (p : E3 × E3) :
    lfdDissipationIntegrand γ ε f p =
      (1 / 2) * f p.1 * (1 - ε * f p.1) * f p.2 * (1 - ε * f p.2) * ‖p.1 - p.2‖ ^ γ *
        ∑ i : Fin 3, lfdCrossTerm ε f i (i + 1) p.1 p.2 ^ 2 := by
  rw [lfdDissipationIntegrand_def,
    mul_assoc ((1 / 2) * f p.1 * (1 - ε * f p.1) * f p.2 * (1 - ε * f p.2)),
    rpow_two_add_mul_inner_orthProjPerp hγ,
    ← mul_assoc ((1 / 2) * f p.1 * (1 - ε * f p.1) * f p.2 * (1 - ε * f p.2))]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lfdCrossTerm_def]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inv_mul_eq_div]

private lemma lfdDissipationIntegrand_eq_g (γ ε : ℝ) (f : E3 → ℝ) (p : E3 × E3)
    (hγ : 0 ≤ γ) :
    lfdDissipationIntegrand γ ε f p =
      (1 / 2) * (f p.1 * (1 - ε * f p.1)) * (f p.2 * (1 - ε * f p.2)) * ‖p.1 - p.2‖ ^ γ *
        ∑ k : Fin 3, lfdCrossTerm ε f k (k + 1) p.1 p.2 ^ 2 := by
  rw [lfdDissipationIntegrand_eq_crossTerm hγ]; ring

private lemma lfd_g_meas {f : E3 → ℝ} (hf_meas : AEStronglyMeasurable f volume) (ε : ℝ) :
    AEStronglyMeasurable (fun v ↦ f v * (1 - ε * f v)) volume :=
  hf_meas.mul (aestronglyMeasurable_const.sub (hf_meas.const_mul ε))

/-- Cross-term formula for Landau-Fermi-Dirac entropy dissipation:
`D_{γ,LFD}(f) = (1 / 2) * ∑ i, ∫ p, f p.1 * (1 - ε * f p.1) * f p.2 * (1 - ε * f p.2) *
‖p.1 - p.2‖ ^ γ * (r_{i,i+1}^f(p.1, p.2))²`. -/
theorem lfdDissipation_eq_half_sum_crossTerm {γ : ℝ} (hγ : 0 ≤ γ) (ε : ℝ) {f : E3 → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf0 : ∀ v, 0 ≤ f v) (hf1 : ∀ v, 0 ≤ 1 - ε * f v)
    (hint : Integrable (lfdDissipationIntegrand γ ε f) (volume.prod volume)) :
    lfdDissipation γ ε f =
      (1 / 2) * ∑ i : Fin 3,
        ∫ p, f p.1 * (1 - ε * f p.1) * f p.2 * (1 - ε * f p.2) * ‖p.1 - p.2‖ ^ γ *
          lfdCrossTerm ε f i (i + 1) p.1 p.2 ^ 2 ∂(volume.prod volume) := by
  have hg_meas := lfd_g_meas hf_meas ε
  have hg0 : ∀ v, 0 ≤ f v * (1 - ε * f v) := fun v ↦ mul_nonneg (hf0 v) (hf1 v)
  have hQ_meas : ∀ a b, AEStronglyMeasurable (fun p : E3 × E3 ↦ lfdCrossTerm ε f a b p.1 p.2)
      (volume.prod volume) := fun a b ↦ aestronglyMeasurable_crossTerm_aux hg_meas a b
  have hterm : ∀ i : Fin 3,
      Integrable (fun p : E3 × E3 ↦
        f p.1 * (1 - ε * f p.1) * f p.2 * (1 - ε * f p.2) * ‖p.1 - p.2‖ ^ γ *
          lfdCrossTerm ε f i (i + 1) p.1 p.2 ^ 2) (volume.prod volume) := by
    intro i
    refine integrable_crossTerm_sq_of_bound hg_meas hg0 hQ_meas (lfdCrossTerm_swap_idx ε f)
      (lfdDissipationIntegrand_nonneg hf0 hf1) hint
      (fun p ↦ lfdDissipationIntegrand_eq_g γ ε f p hγ) (i := i) (j := i + 1)
      (by fin_cases i <;> decide)
    |>.congr (ae_of_all _ fun p ↦ ?_)
    ring
  rw [lfdDissipation_def]
  have hdecomp : lfdDissipationIntegrand γ ε f =
      fun p : E3 × E3 ↦ ∑ i : Fin 3,
        (1 / 2) * (f p.1 * (1 - ε * f p.1) * f p.2 * (1 - ε * f p.2) * ‖p.1 - p.2‖ ^ γ *
          lfdCrossTerm ε f i (i + 1) p.1 p.2 ^ 2) := by
    funext p
    rw [lfdDissipationIntegrand_eq_crossTerm hγ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdecomp, integral_finsetSum Finset.univ (fun i _ ↦ (hterm i).const_mul (1 / 2)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul]

/-- Integrability of a single LFD weighted cross-term integrand for `i ≠ j` under `0 ≤ γ`. -/
theorem integrable_lfdCrossTerm_sq {γ : ℝ} (hγ : 0 ≤ γ) (ε : ℝ) {f : E3 → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf0 : ∀ v, 0 ≤ f v) (hf1 : ∀ v, 0 ≤ 1 - ε * f v)
    (hint : Integrable (lfdDissipationIntegrand γ ε f) (volume.prod volume))
    {i j : Fin 3} (hij : i ≠ j) :
    Integrable (fun p : E3 × E3 ↦
      f p.1 * (1 - ε * f p.1) * f p.2 * (1 - ε * f p.2) * ‖p.1 - p.2‖ ^ γ *
        lfdCrossTerm ε f i j p.1 p.2 ^ 2) (volume.prod volume) := by
  have h0 := integrable_crossTerm_sq_of_bound (lfd_g_meas hf_meas ε)
    (fun v ↦ mul_nonneg (hf0 v) (hf1 v))
    (fun a b ↦ aestronglyMeasurable_crossTerm_aux (lfd_g_meas hf_meas ε) a b)
    (lfdCrossTerm_swap_idx ε f) (lfdDissipationIntegrand_nonneg hf0 hf1) hint
    (fun p ↦ lfdDissipationIntegrand_eq_g γ ε f p hγ) hij
  refine h0.congr (ae_of_all _ fun p ↦ ?_); ring

/-- Single-pair LFD weighted cross-term bound for `i ≠ j`:
`∫ p, f p.1 * (1 - ε * f p.1) * f p.2 * (1 - ε * f p.2) * ‖p.1 - p.2‖ ^ γ *
(r_{i,j}^f(p.1, p.2))² ≤ 2 * D_{γ,LFD}(f)`. -/
theorem integral_lfdCrossTerm_sq_le {γ : ℝ} (hγ : 0 ≤ γ) (ε : ℝ) {f : E3 → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf0 : ∀ v, 0 ≤ f v) (hf1 : ∀ v, 0 ≤ 1 - ε * f v)
    (hint : Integrable (lfdDissipationIntegrand γ ε f) (volume.prod volume))
    {i j : Fin 3} (hij : i ≠ j) :
    ∫ p, f p.1 * (1 - ε * f p.1) * f p.2 * (1 - ε * f p.2) * ‖p.1 - p.2‖ ^ γ *
        lfdCrossTerm ε f i j p.1 p.2 ^ 2 ∂(volume.prod volume) ≤ 2 * lfdDissipation γ ε f := by
  have h0 := integral_crossTerm_sq_le_of_bound (lfd_g_meas hf_meas ε)
    (fun v ↦ mul_nonneg (hf0 v) (hf1 v))
    (fun a b ↦ aestronglyMeasurable_crossTerm_aux (lfd_g_meas hf_meas ε) a b)
    (lfdCrossTerm_swap_idx ε f) (lfdDissipationIntegrand_nonneg hf0 hf1) hint
    (fun p ↦ lfdDissipationIntegrand_eq_g γ ε f p hγ) hij
  rw [lfdDissipation_def]
  have heq : (fun p : E3 × E3 ↦
      f p.1 * (1 - ε * f p.1) * f p.2 * (1 - ε * f p.2) * ‖p.1 - p.2‖ ^ γ *
        lfdCrossTerm ε f i j p.1 p.2 ^ 2) =
      fun p : E3 × E3 ↦ (f p.1 * (1 - ε * f p.1)) * (f p.2 * (1 - ε * f p.2)) *
        ‖p.1 - p.2‖ ^ γ * lfdCrossTerm ε f i j p.1 p.2 ^ 2 := by
    funext p; ring
  rw [heq]; exact h0

private lemma lfd_unweighted_pt_le {γ ε κ₀ : ℝ} (hκ₀ : 0 < κ₀) {f : E3 → ℝ}
    (hf0 : ∀ v, 0 < f v) (hkap : ∀ v, κ₀ ≤ 1 - ε * f v) (i j : Fin 3) (p : E3 × E3) :
    f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ * lfdCrossTerm ε f i j p.1 p.2 ^ 2 ≤
      (κ₀ ^ 2)⁻¹ * (f p.1 * (1 - ε * f p.1) * f p.2 * (1 - ε * f p.2) * ‖p.1 - p.2‖ ^ γ *
        lfdCrossTerm ε f i j p.1 p.2 ^ 2) := by
  have hf1_nn : ∀ v, 0 ≤ 1 - ε * f v := fun v ↦ hκ₀.le.trans (hkap v)
  have hκ_sq : κ₀ ^ 2 ≤ (1 - ε * f p.1) * (1 - ε * f p.2) := by
    rw [sq]; exact mul_le_mul (hkap p.1) (hkap p.2) hκ₀.le (hf1_nn p.1)
  have hrest : 0 ≤ f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ * lfdCrossTerm ε f i j p.1 p.2 ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (hf0 p.1).le (hf0 p.2).le)
      (Real.rpow_nonneg (norm_nonneg _) _)) (sq_nonneg _)
  calc f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ * lfdCrossTerm ε f i j p.1 p.2 ^ 2
      = (κ₀ ^ 2)⁻¹ * (κ₀ ^ 2 * (f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ *
          lfdCrossTerm ε f i j p.1 p.2 ^ 2)) := by field_simp [hκ₀.ne']
    _ ≤ (κ₀ ^ 2)⁻¹ * (((1 - ε * f p.1) * (1 - ε * f p.2)) *
          (f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ * lfdCrossTerm ε f i j p.1 p.2 ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hκ_sq hrest) (by positivity)
    _ = (κ₀ ^ 2)⁻¹ * (f p.1 * (1 - ε * f p.1) * f p.2 * (1 - ε * f p.2) * ‖p.1 - p.2‖ ^ γ *
          lfdCrossTerm ε f i j p.1 p.2 ^ 2) := by ring

/-- Under `0 < κ₀`, `∀ v, 0 ≤ f v`, and `∀ v, κ₀ ≤ 1 - ε * f v`, the unweighted LFD
cross-term integrand `f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ * (r_{i,j}^f(p.1, p.2))²` is integrable
for `i ≠ j`. -/
theorem integrable_lfdCrossTerm_sq_unweighted {γ : ℝ} (hγ : 0 ≤ γ) {ε κ₀ : ℝ}
    (hκ₀ : 0 < κ₀) {f : E3 → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hf0 : ∀ v, 0 < f v) (hkap : ∀ v, κ₀ ≤ 1 - ε * f v)
    (hint : Integrable (lfdDissipationIntegrand γ ε f) (volume.prod volume))
    {i j : Fin 3} (hij : i ≠ j) :
    Integrable (fun p : E3 × E3 ↦
      f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ * lfdCrossTerm ε f i j p.1 p.2 ^ 2)
      (volume.prod volume) := by
  have hf_nn : ∀ v, 0 ≤ f v := fun v ↦ (hf0 v).le
  have hf1_nn : ∀ v, 0 ≤ 1 - ε * f v := fun v ↦ hκ₀.le.trans (hkap v)
  have hint_w := integrable_lfdCrossTerm_sq hγ ε hf_meas hf_nn hf1_nn hint hij
  have hf1 : AEStronglyMeasurable (fun p : E3 × E3 ↦ f p.1) (volume.prod volume) :=
    hf_meas.comp_quasiMeasurePreserving MeasureTheory.Measure.quasiMeasurePreserving_fst
  have hf2 : AEStronglyMeasurable (fun p : E3 × E3 ↦ f p.2) (volume.prod volume) :=
    hf_meas.comp_quasiMeasurePreserving MeasureTheory.Measure.quasiMeasurePreserving_snd
  have hnorm : AEStronglyMeasurable (fun p : E3 × E3 ↦ ‖p.1 - p.2‖ ^ γ) (volume.prod volume) :=
    ((continuous_fst.sub continuous_snd).norm.measurable.pow_const γ).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun p : E3 × E3 ↦
      f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ * lfdCrossTerm ε f i j p.1 p.2 ^ 2)
      (volume.prod volume) :=
    (((hf1.mul hf2).mul hnorm).mul
      ((aestronglyMeasurable_crossTerm_aux (lfd_g_meas hf_meas ε) i j).pow 2))
  refine (hint_w.const_mul (κ₀ ^ 2)⁻¹).mono' hmeas (ae_of_all _ fun p ↦ ?_)
  have hnonneg : 0 ≤ f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ * lfdCrossTerm ε f i j p.1 p.2 ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (hf_nn p.1) (hf_nn p.2))
      (Real.rpow_nonneg (norm_nonneg _) _)) (sq_nonneg _)
  rw [Real.norm_of_nonneg hnonneg]
  exact lfd_unweighted_pt_le hκ₀ hf0 hkap i j p

/-- Single-pair unweighted LFD cross-term bound for `i ≠ j`:
`∫ p, f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ * (r_{i,j}^f(p.1, p.2))² ≤ 2 * κ₀⁻² * D_{γ,LFD}(f)`. -/
theorem integral_lfdCrossTerm_sq_unweighted_le {γ : ℝ} (hγ : 0 ≤ γ) {ε κ₀ : ℝ}
    (hκ₀ : 0 < κ₀) {f : E3 → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hf0 : ∀ v, 0 < f v) (hkap : ∀ v, κ₀ ≤ 1 - ε * f v)
    (hint : Integrable (lfdDissipationIntegrand γ ε f) (volume.prod volume))
    {i j : Fin 3} (hij : i ≠ j) :
    ∫ p, f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ * lfdCrossTerm ε f i j p.1 p.2 ^ 2
        ∂(volume.prod volume) ≤ 2 * κ₀ ^ (-(2 : ℝ)) * lfdDissipation γ ε f := by
  have hf_nn : ∀ v, 0 ≤ f v := fun v ↦ (hf0 v).le
  have hf1_nn : ∀ v, 0 ≤ 1 - ε * f v := fun v ↦ hκ₀.le.trans (hkap v)
  have hint_u := integrable_lfdCrossTerm_sq_unweighted hγ hκ₀ hf_meas hf0 hkap hint hij
  have hint_w := integrable_lfdCrossTerm_sq hγ ε hf_meas hf_nn hf1_nn hint hij
  have hle_w : ∫ p, f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ * lfdCrossTerm ε f i j p.1 p.2 ^ 2
      ∂(volume.prod volume) ≤
      (κ₀ ^ 2)⁻¹ * ∫ p, f p.1 * (1 - ε * f p.1) * f p.2 * (1 - ε * f p.2) * ‖p.1 - p.2‖ ^ γ *
        lfdCrossTerm ε f i j p.1 p.2 ^ 2 ∂(volume.prod volume) := by
    rw [← integral_const_mul]
    exact integral_mono hint_u (hint_w.const_mul _) (lfd_unweighted_pt_le hκ₀ hf0 hkap i j)
  have hbd := integral_lfdCrossTerm_sq_le hγ ε hf_meas hf_nn hf1_nn hint hij
  have hrpow : κ₀ ^ (-(2 : ℝ)) = (κ₀ ^ 2)⁻¹ := by
    rw [Real.rpow_neg hκ₀.le, Real.rpow_two]
  calc ∫ p, f p.1 * f p.2 * ‖p.1 - p.2‖ ^ γ * lfdCrossTerm ε f i j p.1 p.2 ^ 2
        ∂(volume.prod volume)
      ≤ (κ₀ ^ 2)⁻¹ * ∫ p, f p.1 * (1 - ε * f p.1) * f p.2 * (1 - ε * f p.2) * ‖p.1 - p.2‖ ^ γ *
          lfdCrossTerm ε f i j p.1 p.2 ^ 2 ∂(volume.prod volume) := hle_w
    _ ≤ (κ₀ ^ 2)⁻¹ * (2 * lfdDissipation γ ε f) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = 2 * κ₀ ^ (-(2 : ℝ)) * lfdDissipation γ ε f := by rw [hrpow]; ring

end OperatorsAndDissipation

/-! ### 5. Linear-isometry invariance -/

section LinearIsometryInvariance

/-- Chain rule for the gradient under composition with a linear isometry equivalence:
`∇ (fun x ↦ f (U x)) v = U.symm (∇ f (U v))`. -/
theorem gradient_comp_linearIsometryEquiv {f : E3 → ℝ} {v : E3}
    (U : E3 ≃ₗᵢ[ℝ] E3) (hf : DifferentiableAt ℝ f (U v)) :
    ∇ (fun x ↦ f (U x)) v = U.symm (∇ f (U v)) := by
  have hdiff : HasGradientAt (fun x ↦ f (U x)) (U.symm (∇ f (U v))) v := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := hf.hasGradientAt.hasFDerivAt.comp v U.toContinuousLinearEquiv.hasFDerivAt
    refine h1.congr_fderiv ?_
    ext w
    simp [InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.inner_map_eq_flip]
  exact hdiff.gradient

private def prodMeasurableEquiv (U : E3 ≃ₗᵢ[ℝ] E3) : (E3 × E3) ≃ᵐ (E3 × E3) :=
  MeasurableEquiv.prodCongr U.toHomeomorph.toMeasurableEquiv U.toHomeomorph.toMeasurableEquiv

private lemma prodMeasurableEquiv_apply (U : E3 ≃ₗᵢ[ℝ] E3) (p : E3 × E3) :
    prodMeasurableEquiv U p = (U p.1, U p.2) := rfl

private lemma measurePreserving_prodMeasurableEquiv (U : E3 ≃ₗᵢ[ℝ] E3) :
    MeasurePreserving (prodMeasurableEquiv U) (volume.prod volume) (volume.prod volume) := by
  change MeasurePreserving (Prod.map U U) (volume.prod volume) (volume.prod volume)
  exact U.measurePreserving.prod U.measurePreserving

/-- Invariance of `IsNormalizedDensity` under `f ∘ U`. -/
theorem isNormalizedDensity_comp_linearIsometryEquiv {f : E3 → ℝ}
    (U : E3 ≃ₗᵢ[ℝ] E3) (hf : IsNormalizedDensity f) :
    IsNormalizedDensity (fun x ↦ f (U x)) := by
  have hmp : MeasurePreserving (U.toHomeomorph.toMeasurableEquiv) volume volume :=
    U.measurePreserving
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Homeomorph.toMeasurableEquiv_coe, LinearIsometryEquiv.coe_toHomeomorph] using
      (hmp.integral_comp' f).trans hf.1
  · have h_int : ∫ x : E3, f (U x) • x = U.symm (∫ y : E3, f y • y) := by
      have hcomm :=
        (U.symm.toContinuousLinearEquiv.integral_comp_comm (μ := volume)
          (fun x : E3 ↦ f (U x) • U x)).symm
      have hch := hmp.integral_comp' (fun y : E3 ↦ f y • y)
      simp only [Homeomorph.toMeasurableEquiv_coe, LinearIsometryEquiv.coe_toHomeomorph] at hch
      have hfun : (fun x : E3 ↦ f (U x) • x) =
          fun x : E3 ↦ (U.symm.toContinuousLinearEquiv) (f (U x) • U x) := by
        funext x; simp
      rw [hfun, ← hcomm, hch]
      rfl
    rw [h_int, hf.2.1, map_zero]
  · have heq : (fun x : E3 ↦ ‖x‖ ^ 2 * f (U x)) = fun x : E3 ↦ ‖U x‖ ^ 2 * f (U x) := by
      funext x; simp [U.norm_map]
    rw [heq]
    simpa only [Homeomorph.toMeasurableEquiv_coe, LinearIsometryEquiv.coe_toHomeomorph] using
      (hmp.integral_comp' (fun y : E3 ↦ ‖y‖ ^ 2 * f y)).trans hf.2.2

/-- Invariance of fourth-moment integrability under `f ∘ U`. -/
theorem integrable_norm_pow_four_mul_comp_linearIsometryEquiv {f : E3 → ℝ}
    (U : E3 ≃ₗᵢ[ℝ] E3) (hf4 : Integrable (fun v ↦ ‖v‖ ^ 4 * f v) volume) :
    Integrable (fun x ↦ ‖x‖ ^ 4 * f (U x)) volume := by
  have hmp : MeasurePreserving (U.toHomeomorph.toMeasurableEquiv) volume volume :=
    U.measurePreserving
  have heq : (fun x : E3 ↦ ‖x‖ ^ 4 * f (U x)) =
      (fun v : E3 ↦ ‖v‖ ^ 4 * f v) ∘ U.toHomeomorph.toMeasurableEquiv := by
    funext x; simp [U.norm_map]
  rw [heq]
  exact hmp.integrable_comp_of_integrable hf4

/-- Invariance of the fourth moment `∫ v, ‖v‖ ^ 4 * f v` under `f ∘ U`. -/
theorem integral_norm_pow_four_mul_comp_linearIsometryEquiv {f : E3 → ℝ}
    (U : E3 ≃ₗᵢ[ℝ] E3) :
    ∫ x, ‖x‖ ^ 4 * f (U x) = ∫ v, ‖v‖ ^ 4 * f v := by
  have hmp : MeasurePreserving (U.toHomeomorph.toMeasurableEquiv) volume volume :=
    U.measurePreserving
  have heq : (fun x : E3 ↦ ‖x‖ ^ 4 * f (U x)) =
      (fun v : E3 ↦ ‖v‖ ^ 4 * f v) ∘ U.toHomeomorph.toMeasurableEquiv := by
    funext x; simp [U.norm_map]
  rw [heq]
  exact hmp.integral_comp' (fun v : E3 ↦ ‖v‖ ^ 4 * f v)

/-- Invariance of `MemLp f 2 volume` under `f ∘ U`. -/
theorem memLp_two_comp_linearIsometryEquiv {f : E3 → ℝ}
    (U : E3 ≃ₗᵢ[ℝ] E3) (hf : MemLp f 2 volume) :
    MemLp (fun x ↦ f (U x)) 2 volume :=
  hf.comp_measurePreserving U.measurePreserving

/-- Invariance of `(eLpNorm f 2 volume).toReal` under `f ∘ U`. -/
theorem toReal_eLpNorm_two_comp_linearIsometryEquiv {f : E3 → ℝ}
    (U : E3 ≃ₗᵢ[ℝ] E3) (hf_meas : AEStronglyMeasurable f volume) :
    (eLpNorm (fun x ↦ f (U x)) 2 volume).toReal = (eLpNorm f 2 volume).toReal := by
  rw [show (fun x ↦ f (U x)) = f ∘ U from rfl,
    eLpNorm_comp_measurePreserving hf_meas U.measurePreserving]

/-- Invariance of `MemLp (fun v ↦ ‖v‖² * f v) 2 volume` under `f ∘ U`. -/
theorem memLp_norm_sq_mul_comp_linearIsometryEquiv {f : E3 → ℝ}
    (U : E3 ≃ₗᵢ[ℝ] E3) (hf : MemLp (fun v ↦ ‖v‖ ^ 2 * f v) 2 volume) :
    MemLp (fun x ↦ ‖x‖ ^ 2 * f (U x)) 2 volume := by
  have heq : (fun x : E3 ↦ ‖x‖ ^ 2 * f (U x)) = (fun v : E3 ↦ ‖v‖ ^ 2 * f v) ∘ U := by
    funext x; simp [U.norm_map]
  rw [heq]
  exact hf.comp_measurePreserving U.measurePreserving

/-- Invariance of `(eLpNorm (fun v ↦ ‖v‖² * f v) 2 volume).toReal` under `f ∘ U`. -/
theorem toReal_eLpNorm_norm_sq_mul_comp_linearIsometryEquiv {f : E3 → ℝ}
    (U : E3 ≃ₗᵢ[ℝ] E3) (hf_meas : AEStronglyMeasurable f volume) :
    (eLpNorm (fun x ↦ ‖x‖ ^ 2 * f (U x)) 2 volume).toReal =
      (eLpNorm (fun v ↦ ‖v‖ ^ 2 * f v) 2 volume).toReal := by
  have heq : (fun x : E3 ↦ ‖x‖ ^ 2 * f (U x)) = (fun v : E3 ↦ ‖v‖ ^ 2 * f v) ∘ U := by
    funext x; simp [U.norm_map]
  have hmp := eLpNorm_comp_measurePreserving (p := 2) (f := U) (g := fun v : E3 ↦ ‖v‖ ^ 2 * f v)
    ((continuous_norm.aestronglyMeasurable.pow 2).mul hf_meas) U.measurePreserving
  rw [heq, hmp]

/-- Invariance of `MemWeightedLp p q` under `f ∘ U`. -/
theorem memWeightedLp_comp_linearIsometryEquiv (p q : ℝ) {f : E3 → ℝ}
    (U : E3 ≃ₗᵢ[ℝ] E3) (hf : MemWeightedLp p q f) :
    MemWeightedLp p q (fun x ↦ f (U x)) := by
  have hmp : MeasurePreserving (U.toHomeomorph.toMeasurableEquiv) volume volume :=
    U.measurePreserving
  rw [memWeightedLp_iff] at hf ⊢
  refine ⟨hf.1.comp_measurePreserving U.measurePreserving, ?_⟩
  have heq : (fun x : E3 ↦ (1 + ‖x‖ ^ 2) ^ (p * q / 2) * |f (U x)| ^ p) =
      (fun v : E3 ↦ (1 + ‖v‖ ^ 2) ^ (p * q / 2) * |f v| ^ p) ∘
        U.toHomeomorph.toMeasurableEquiv := by
    funext x; simp [U.norm_map]
  rw [heq]
  exact hmp.integrable_comp_of_integrable hf.2

/-- Invariance of `weightedLpNorm p q` under `f ∘ U`. -/
theorem weightedLpNorm_comp_linearIsometryEquiv (p q : ℝ) {f : E3 → ℝ}
    (U : E3 ≃ₗᵢ[ℝ] E3) :
    weightedLpNorm p q (fun x ↦ f (U x)) = weightedLpNorm p q f := by
  have hmp : MeasurePreserving (U.toHomeomorph.toMeasurableEquiv) volume volume :=
    U.measurePreserving
  rw [weightedLpNorm_def, weightedLpNorm_def]
  congr 1
  have heq : (fun x : E3 ↦ (1 + ‖x‖ ^ 2) ^ (p * q / 2) * |f (U x)| ^ p) =
      (fun v : E3 ↦ (1 + ‖v‖ ^ 2) ^ (p * q / 2) * |f v| ^ p) ∘
        U.toHomeomorph.toMeasurableEquiv := by
    funext x; simp [U.norm_map]
  rw [heq]
  exact hmp.integral_comp' (fun v : E3 ↦ (1 + ‖v‖ ^ 2) ^ (p * q / 2) * |f v| ^ p)

private lemma relFisherInfo_integrand_comp (f : E3 → ℝ) (U : E3 ≃ₗᵢ[ℝ] E3) :
    (fun x : E3 ↦ ‖(f (U x))⁻¹ • ∇ (fun y ↦ f (U y)) x + x‖ ^ 2 * f (U x)) =
      (fun v : E3 ↦ ‖(f v)⁻¹ • ∇ f v + v‖ ^ 2 * f v) ∘ U.toHomeomorph.toMeasurableEquiv := by
  funext x
  have hgrad : ∇ (fun y ↦ f (U y)) x = U.symm (∇ f (U x)) :=
    TauCeti.gradient_comp_linearIsometryEquiv_right U f x
  have hvec : (f (U x))⁻¹ • ∇ (fun y ↦ f (U y)) x + x =
      U.symm ((f (U x))⁻¹ • ∇ f (U x) + U x) := by
    rw [hgrad, map_add, map_smul, U.symm_apply_apply]
  simp only [Function.comp_apply, Homeomorph.toMeasurableEquiv_coe,
    LinearIsometryEquiv.coe_toHomeomorph]
  rw [hvec, U.symm.norm_map]

/-- Invariance of integrability of the `relFisherInfo` integrand under `f ∘ U`. -/
theorem integrable_relFisherInfo_comp_linearIsometryEquiv {f : E3 → ℝ}
    (U : E3 ≃ₗᵢ[ℝ] E3)
    (hint : Integrable (fun v ↦ ‖(f v)⁻¹ • ∇ f v + v‖ ^ 2 * f v) volume) :
    Integrable (fun x ↦ ‖(f (U x))⁻¹ • ∇ (fun y ↦ f (U y)) x + x‖ ^ 2 * f (U x)) volume := by
  rw [relFisherInfo_integrand_comp f U]
  exact U.measurePreserving.integrable_comp_of_integrable hint

/-- Invariance of `relFisherInfo` under `f ∘ U`. -/
theorem relFisherInfo_comp_linearIsometryEquiv {f : E3 → ℝ}
    (U : E3 ≃ₗᵢ[ℝ] E3) :
    relFisherInfo (fun x ↦ f (U x)) = relFisherInfo f := by
  have hmp : MeasurePreserving (U.toHomeomorph.toMeasurableEquiv) volume volume :=
    U.measurePreserving
  rw [relFisherInfo_def, relFisherInfo_def, relFisherInfo_integrand_comp f U]
  exact hmp.integral_comp' (fun v : E3 ↦ ‖(f v)⁻¹ • ∇ f v + v‖ ^ 2 * f v)

private lemma landauDissipationIntegrand_comp (γ : ℝ) (f : E3 → ℝ) (U : E3 ≃ₗᵢ[ℝ] E3) :
    landauDissipationIntegrand γ (fun x ↦ f (U x)) =
      landauDissipationIntegrand γ f ∘ prodMeasurableEquiv U := by
  funext p
  rw [Function.comp_apply, prodMeasurableEquiv_apply, landauDissipationIntegrand_def,
    landauDissipationIntegrand_def]
  have hgrad1 : ∇ (fun x ↦ f (U x)) p.1 = U.symm (∇ f (U p.1)) :=
    TauCeti.gradient_comp_linearIsometryEquiv_right U f p.1
  have hgrad2 : ∇ (fun x ↦ f (U x)) p.2 = U.symm (∇ f (U p.2)) :=
    TauCeti.gradient_comp_linearIsometryEquiv_right U f p.2
  have hsub : p.1 - p.2 = U.symm (U p.1 - U p.2) := by
    rw [map_sub, U.symm_apply_apply, U.symm_apply_apply]
  have hnorm : ‖p.1 - p.2‖ = ‖U p.1 - U p.2‖ := by rw [hsub, U.symm.norm_map]
  have hvec : (f (U p.1))⁻¹ • ∇ (fun x ↦ f (U x)) p.1 -
      (f (U p.2))⁻¹ • ∇ (fun x ↦ f (U x)) p.2 =
      U.symm ((f (U p.1))⁻¹ • ∇ f (U p.1) - (f (U p.2))⁻¹ • ∇ f (U p.2)) := by
    rw [hgrad1, hgrad2, map_sub, map_smul, map_smul]
  rw [hnorm, hvec, hsub, inner_orthProjPerp_map U.symm]

/-- Invariance of integrability of `landauDissipationIntegrand` under `f ∘ U`. -/
theorem integrable_landauDissipationIntegrand_comp_linearIsometryEquiv (γ : ℝ) {f : E3 → ℝ}
    (U : E3 ≃ₗᵢ[ℝ] E3)
    (hint : Integrable (landauDissipationIntegrand γ f) (volume.prod volume)) :
    Integrable (landauDissipationIntegrand γ (fun x ↦ f (U x))) (volume.prod volume) := by
  rw [landauDissipationIntegrand_comp]
  exact (measurePreserving_prodMeasurableEquiv U).integrable_comp_of_integrable hint

/-- Invariance of `landauDissipation` under `f ∘ U`. -/
theorem landauDissipation_comp_linearIsometryEquiv (γ : ℝ) {f : E3 → ℝ}
    (U : E3 ≃ₗᵢ[ℝ] E3) :
    landauDissipation γ (fun x ↦ f (U x)) = landauDissipation γ f := by
  rw [landauDissipation_def, landauDissipation_def, landauDissipationIntegrand_comp]
  exact (measurePreserving_prodMeasurableEquiv U).integral_comp' (landauDissipationIntegrand γ f)

/-- Invariance of `lfdLogIntegral` under `f ∘ U`. -/
theorem lfdLogIntegral_comp_linearIsometryEquiv (ε : ℝ) {f : E3 → ℝ}
    (U : E3 ≃ₗᵢ[ℝ] E3) :
    lfdLogIntegral ε (fun x ↦ f (U x)) = lfdLogIntegral ε f := by
  have hmp : MeasurePreserving (U.toHomeomorph.toMeasurableEquiv) volume volume :=
    U.measurePreserving
  rw [lfdLogIntegral_def, lfdLogIntegral_def]
  congr 1
  exact hmp.integral_comp' (fun v ↦ Real.log (1 - ε * f v))

private lemma lfdFisherFunctional_integrand_comp (ε : ℝ) (f : E3 → ℝ) (U : E3 ≃ₗᵢ[ℝ] E3) :
    (fun x : E3 ↦
      ‖(f (U x) * (1 - ε * f (U x)))⁻¹ • ∇ (fun y ↦ f (U y)) x -
        lfdLogIntegral ε (fun y ↦ f (U y)) • x‖ ^ 2 * f (U x)) =
      (fun v : E3 ↦ ‖(f v * (1 - ε * f v))⁻¹ • ∇ f v - lfdLogIntegral ε f • v‖ ^ 2 * f v) ∘
        U.toHomeomorph.toMeasurableEquiv := by
  funext x
  have hgrad : ∇ (fun y ↦ f (U y)) x = U.symm (∇ f (U x)) :=
    TauCeti.gradient_comp_linearIsometryEquiv_right U f x
  have hK : lfdLogIntegral ε (fun y ↦ f (U y)) = lfdLogIntegral ε f :=
    lfdLogIntegral_comp_linearIsometryEquiv ε U
  have hvec : (f (U x) * (1 - ε * f (U x)))⁻¹ • ∇ (fun y ↦ f (U y)) x -
      lfdLogIntegral ε (fun y ↦ f (U y)) • x =
      U.symm ((f (U x) * (1 - ε * f (U x)))⁻¹ • ∇ f (U x) - lfdLogIntegral ε f • U x) := by
    rw [hgrad, hK, map_sub, map_smul, map_smul, U.symm_apply_apply]
  simp only [Function.comp_apply, Homeomorph.toMeasurableEquiv_coe,
    LinearIsometryEquiv.coe_toHomeomorph]
  rw [hvec, U.symm.norm_map]

/-- Invariance of integrability of the `lfdFisherFunctional` integrand under `f ∘ U`. -/
theorem integrable_lfdFisherFunctional_comp_linearIsometryEquiv (ε : ℝ) {f : E3 → ℝ}
    (U : E3 ≃ₗᵢ[ℝ] E3)
    (hint : Integrable (fun v ↦
      ‖(f v * (1 - ε * f v))⁻¹ • ∇ f v - lfdLogIntegral ε f • v‖ ^ 2 * f v) volume) :
    Integrable (fun x ↦
      ‖(f (U x) * (1 - ε * f (U x)))⁻¹ • ∇ (fun y ↦ f (U y)) x -
        lfdLogIntegral ε (fun y ↦ f (U y)) • x‖ ^ 2 * f (U x)) volume := by
  rw [lfdFisherFunctional_integrand_comp ε f U]
  exact U.measurePreserving.integrable_comp_of_integrable hint

/-- Invariance of `lfdFisherFunctional` under `f ∘ U`. -/
theorem lfdFisherFunctional_comp_linearIsometryEquiv (ε : ℝ) {f : E3 → ℝ}
    (U : E3 ≃ₗᵢ[ℝ] E3) :
    lfdFisherFunctional ε (fun x ↦ f (U x)) = lfdFisherFunctional ε f := by
  have hmp : MeasurePreserving (U.toHomeomorph.toMeasurableEquiv) volume volume :=
    U.measurePreserving
  rw [lfdFisherFunctional_def, lfdFisherFunctional_def, lfdFisherFunctional_integrand_comp ε f U]
  exact hmp.integral_comp'
    (fun v : E3 ↦ ‖(f v * (1 - ε * f v))⁻¹ • ∇ f v - lfdLogIntegral ε f • v‖ ^ 2 * f v)

private lemma lfdDissipationIntegrand_comp (γ ε : ℝ) (f : E3 → ℝ) (U : E3 ≃ₗᵢ[ℝ] E3) :
    lfdDissipationIntegrand γ ε (fun x ↦ f (U x)) =
      lfdDissipationIntegrand γ ε f ∘ prodMeasurableEquiv U := by
  funext p
  rw [Function.comp_apply, prodMeasurableEquiv_apply, lfdDissipationIntegrand_def,
    lfdDissipationIntegrand_def]
  have hgrad1 : ∇ (fun x ↦ f (U x)) p.1 = U.symm (∇ f (U p.1)) :=
    TauCeti.gradient_comp_linearIsometryEquiv_right U f p.1
  have hgrad2 : ∇ (fun x ↦ f (U x)) p.2 = U.symm (∇ f (U p.2)) :=
    TauCeti.gradient_comp_linearIsometryEquiv_right U f p.2
  have hsub : p.1 - p.2 = U.symm (U p.1 - U p.2) := by
    rw [map_sub, U.symm_apply_apply, U.symm_apply_apply]
  have hnorm : ‖p.1 - p.2‖ = ‖U p.1 - U p.2‖ := by rw [hsub, U.symm.norm_map]
  have hvec : (f (U p.1) * (1 - ε * f (U p.1)))⁻¹ • ∇ (fun x ↦ f (U x)) p.1 -
      (f (U p.2) * (1 - ε * f (U p.2)))⁻¹ • ∇ (fun x ↦ f (U x)) p.2 =
      U.symm ((f (U p.1) * (1 - ε * f (U p.1)))⁻¹ • ∇ f (U p.1) -
        (f (U p.2) * (1 - ε * f (U p.2)))⁻¹ • ∇ f (U p.2)) := by
    rw [hgrad1, hgrad2, map_sub, map_smul, map_smul]
  rw [hnorm, hvec, hsub, inner_orthProjPerp_map U.symm]

/-- Invariance of integrability of `lfdDissipationIntegrand` under `f ∘ U`. -/
theorem integrable_lfdDissipationIntegrand_comp_linearIsometryEquiv (γ ε : ℝ) {f : E3 → ℝ}
    (U : E3 ≃ₗᵢ[ℝ] E3)
    (hint : Integrable (lfdDissipationIntegrand γ ε f) (volume.prod volume)) :
    Integrable (lfdDissipationIntegrand γ ε (fun x ↦ f (U x))) (volume.prod volume) := by
  rw [lfdDissipationIntegrand_comp]
  exact (measurePreserving_prodMeasurableEquiv U).integrable_comp_of_integrable hint

/-- Invariance of `lfdDissipation` under `f ∘ U`. -/
theorem lfdDissipation_comp_linearIsometryEquiv (γ ε : ℝ) {f : E3 → ℝ}
    (U : E3 ≃ₗᵢ[ℝ] E3) :
    lfdDissipation γ ε (fun x ↦ f (U x)) = lfdDissipation γ ε f := by
  rw [lfdDissipation_def, lfdDissipation_def, lfdDissipationIntegrand_comp]
  exact (measurePreserving_prodMeasurableEquiv U).integral_comp' (lfdDissipationIntegrand γ ε f)

end LinearIsometryInvariance

end Papers.arxiv_2401_02877

