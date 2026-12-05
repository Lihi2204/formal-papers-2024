module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. F. Lozano, I. Ledoino, B. J. Plohr, D.
   Marchesin, "Structure of undercompressive shock waves in three-phase flow in porous media",
   arXiv:2412.04439, https://arxiv.org/abs/2412.04439. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_04439.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Capillary Diffusion Matrix and General-Viscosity Undercompressive Boundaries

Properties of the realistic capillary viscosity matrix `B(U) = Q(U) P'(U)` (`\eqref{system6}`,
`\eqref{PUprima}`), the adjugate-rescaled traveling-wave ODE relation (`\eqref{V7}`–`\eqref{V9}`),
equilibrium preservation under general positive-determinant viscosity matrices, and the four
general-`B` undercompressive boundaries (`SCB`, `FCB`, `UCB`, `GUB`) from Section 2.4.2 and
Sections 7.1–7.3 of `arXiv:2412.04439`.

## Main declarations

* **Saturation triangle boundary**: `boundarySatTriangle`, `isClosed_satTriangle`,
  `boundarySatTriangle_eq_frontier`, `stateSegment_vertexW_vertexO_subset_boundary`.
* **Capillary diffusion matrices**: `capillaryQ_eq_of_totalMobility_ne_zero`,
  `capillaryQ_isHermitian`, `capillaryQ_det`, `capillaryQ_quadForm`,
  `capillaryQ_posDef_of_mem_satTriangleInterior`, `capillaryP'_isHermitian`, `capillaryP'_det`,
  `capillaryP'_quadForm`, `capillaryP'_posDef_of_mem_satTriangleInterior`,
  `capillaryB_det_pos_of_mem_satTriangleInterior`, `capillaryB_det_eq_zero_on_boundary`,
  `capillaryB_det_eq_zero_of_mem_boundarySatTriangle`, `capillaryB_symmetrized_isHermitian`,
  `capillaryB_symmetrized_posDef_of_mem_satTriangleInterior`,
  `capillaryB_trace_pos_of_mem_satTriangleInterior`,
  `capillaryB_discr_nonneg_of_mem_satTriangleInterior`, `capillaryB_charRoot_real_pos`,
  `capillaryB_not_isHermitian_witness`.
* **Rescaled ODE equivalence**: `rescaledViscousField_eq_det_smul`,
  `viscousField_eq_iff_of_det_ne_zero`, `isRescaledViscousProfile_comp_of_isViscousProfile`,
  `isViscousProfile_comp_of_isRescaledViscousProfile`.
* **General-`B` equilibrium classification and boundaries**: `linearizedRescaledField`,
  `det_adjugate_mul_fin_two`, `linearizedRescaledField_det`,
  `isPlanarSaddle_linearizedRescaledField_iff`, `linearizedRescaledField_det_eq_zero_iff`,
  `crossing_saddles_of_det_pos`, `crossing_saddles_capillaryB_of_mem_satTriangleInterior`,
  `linearizedRescaledField_det_eq_zero_capillaryB_on_boundary`, `generalSCB`, `generalFCB`,
  `generalUCB`, `generalGUB`, `generalGUB_subset_undercompressiveSurface`,
  `generalSCB_disjoint_undercompressiveSurface`, `generalFCB_disjoint_undercompressiveSurface`,
  `generalUCB_disjoint_undercompressiveSurface`, `generalFCB_disjoint_generalUCB`,
  `mem_rightExtension_false_of_mem_generalSCB`, `mem_rightExtension_true_of_mem_generalUCB`,
  `mem_fastDoubleContact_of_fcb_ucb_corner`, `generalSCB_equilibria_of_det_pos`,
  `generalFCB_equilibria_of_det_pos`, `generalUCB_equilibria_of_det_pos`,
  `generalGUB_equilibria_capillaryB`.

## Source correspondence

* `main.tex` Section 2.4.2 (`\eqref{system6}`–`\eqref{V9}`):
  capillary matrices `Q(U)`, `P'(U)`, `B(U)`, and the rescaled ODE `\eqref{V9}`.
* Section 7, Sections 7.1–7.3: saddle-to-saddle preservation,
  saddle-node boundary classification, and general-`B` boundaries `SCB`, `FCB`, `UCB`, `GUB`.

## Formalization Notes

* Line 375 of `main.tex` states that `B(U) = Q(U) P'(U)` is symmetric and positive definite on
  `int(Ω)`. While both factors `Q(U)` and `P'(U)` are individually symmetric positive definite on
  `int(Ω)`, their product `B(U)` is generally non-symmetric (see
  `capillaryB_not_isHermitian_witness` at `U = (1/4, 1/2)` with unit parameters). The sharp true
  property is that `B(U)` is symmetrizable and positive definite in the `P'(U)`-inner product
  (`P'(U) B(U) = P'(U) Q(U) P'(U)` is symmetric positive definite), so all eigenvalues of `B(U)`
  on `int(Ω)` are real and strictly positive.
-/

public section

noncomputable section

open Filter Matrix Set Topology
open scoped Matrix

namespace Papers.arxiv_2412_04439

/-! ### 1. Boundary of the Saturation Triangle -/

section SaturationBoundary

/-- Boundary `∂Ω` of the saturation triangle: states in `Ω` where at least one phase saturation
vanishes (`s_w = 0`, `s_o = 0`, or `s_g = 0`). -/
def boundarySatTriangle : Set (Fin 2 → ℝ) :=
  {U ∈ satTriangle | U 0 = 0 ∨ U 1 = 0 ∨ satGas U = 0}

lemma boundarySatTriangle_def :
    boundarySatTriangle = {U ∈ satTriangle | U 0 = 0 ∨ U 1 = 0 ∨ satGas U = 0} := (rfl)

@[simp] theorem mem_boundarySatTriangle_iff {U : Fin 2 → ℝ} :
    U ∈ boundarySatTriangle ↔ U ∈ satTriangle ∧ (U 0 = 0 ∨ U 1 = 0 ∨ satGas U = 0) := (Iff.rfl)

/-- The boundary `∂Ω` is contained in the saturation triangle `Ω`. -/
theorem boundarySatTriangle_subset : boundarySatTriangle ⊆ satTriangle := fun _ h ↦ h.1

/-- The saturation triangle `Ω` is a closed subset of `ℝ²`. -/
theorem isClosed_satTriangle : IsClosed satTriangle := by
  have h1 : IsClosed {U : Fin 2 → ℝ | 0 ≤ U 0} :=
    isClosed_le continuous_const (continuous_apply 0)
  have h2 : IsClosed {U : Fin 2 → ℝ | 0 ≤ U 1} :=
    isClosed_le continuous_const (continuous_apply 1)
  have h3 : IsClosed {U : Fin 2 → ℝ | U 0 + U 1 ≤ 1} :=
    isClosed_le ((continuous_apply 0).add (continuous_apply 1)) continuous_const
  have heq : satTriangle =
      {U : Fin 2 → ℝ | 0 ≤ U 0} ∩
        ({U : Fin 2 → ℝ | 0 ≤ U 1} ∩ {U : Fin 2 → ℝ | U 0 + U 1 ≤ 1}) := by
    ext U
    simp [mem_satTriangle_iff]
  rw [heq]
  exact h1.inter (h2.inter h3)

/-- The algebraic boundary `boundarySatTriangle` coincides with the topological
`frontier satTriangle`. -/
theorem boundarySatTriangle_eq_frontier : boundarySatTriangle = frontier satTriangle := by
  rw [frontier, isClosed_satTriangle.closure_eq, ← satTriangleInterior_eq_interior]
  ext U
  simp only [mem_boundarySatTriangle_iff, Set.mem_sdiff, mem_satTriangle_iff,
    mem_satTriangleInterior_iff, satGas_apply]
  constructor
  · rintro ⟨⟨hw, ho, hsum⟩, hbd⟩
    refine ⟨⟨hw, ho, hsum⟩, fun h ↦ ?_⟩
    rcases hbd with h0 | h1 | hg <;> linarith [h.1, h.2.1, h.2.2]
  · rintro ⟨⟨hw, ho, hsum⟩, hnot⟩
    refine ⟨⟨hw, ho, hsum⟩, ?_⟩
    by_contra h
    push Not at h
    apply hnot
    exact ⟨lt_of_le_of_ne hw (Ne.symm h.1), lt_of_le_of_ne ho (Ne.symm h.2.1),
      lt_of_le_of_ne hsum (by intro heq; exact h.2.2 (by linarith))⟩

/-- The water-oil edge `[W, O]` lies on the boundary `∂Ω` (`s_g = 0`). -/
theorem stateSegment_vertexW_vertexO_subset_boundary :
    stateSegment vertexW vertexO ⊆ boundarySatTriangle := by
  rw [stateSegment_def]
  rintro U ⟨t, ht, rfl⟩
  rw [mem_boundarySatTriangle_iff]
  refine ⟨?_, Or.inr (Or.inr ?_)⟩
  · refine stateSegment_subset_satTriangle vertexW_mem_satTriangle vertexO_mem_satTriangle ?_
    rw [stateSegment_def]
    exact ⟨t, ht, rfl⟩
  · simp only [satGas_apply, vertexW_zero, vertexW_one, vertexO_zero, vertexO_one]
    ring

end SaturationBoundary

/-! ### 2. Capillary Diffusion Matrices `Q(U)`, `P'(U)`, and `B(U) = Q(U) P'(U)` -/

section CapillaryMatrices

/-- Explicit mobility-ratio form of `Q(U)` (`\eqref{system6}`) when `λ_T(U) ≠ 0`. -/
theorem capillaryQ_eq_of_totalMobility_ne_zero {μw μo μg : ℝ} {U : Fin 2 → ℝ}
    (hT : totalMobility μw μo μg U ≠ 0) :
    let lw := U 0 ^ 2 / μw
    let lo := U 1 ^ 2 / μo
    let lg := satGas U ^ 2 / μg
    let lT := totalMobility μw μo μg U
    capillaryQ μw μo μg U =
      Matrix.of ![![lw * (lo + lg) / lT, -(lw * lo / lT)],
                  ![-(lo * lw / lT), lo * (lw + lg) / lT]] := by
  intro lw lo lg lT
  have hT' : lT ≠ 0 := hT
  have hlT : lT = lw + lo + lg := totalMobility_apply μw μo μg U
  ext i j
  rw [capillaryQ_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      coreyFracW_apply, coreyFracO_apply]
  · change lw * (1 - lw / lT) = lw * (lo + lg) / lT
    rw [hlT] at hT' ⊢
    field_simp [hT']
    ring
  · change -(lw * (lo / lT)) = -(lw * lo / lT)
    ring
  · change -(lo * (lw / lT)) = -(lo * lw / lT)
    ring
  · change lo * (1 - lo / lT) = lo * (lw + lg) / lT
    rw [hlT] at hT' ⊢
    field_simp [hT']
    ring

/-- The mobility factor `Q(U)` is symmetric (`IsHermitian`). -/
theorem capillaryQ_isHermitian (μw μo μg : ℝ) (U : Fin 2 → ℝ) :
    (capillaryQ μw μo μg U).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, star_trivial, capillaryQ_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      coreyFracW_apply, coreyFracO_apply] <;> ring

/-- Determinant of `Q(U)`: `det Q(U) = λ_w λ_o λ_g / λ_T` whenever `λ_T(U) ≠ 0`. -/
theorem capillaryQ_det {μw μo μg : ℝ} {U : Fin 2 → ℝ}
    (hT : totalMobility μw μo μg U ≠ 0) :
    (capillaryQ μw μo μg U).det =
      (U 0 ^ 2 / μw) * (U 1 ^ 2 / μo) * (satGas U ^ 2 / μg) / totalMobility μw μo μg U := by
  rw [capillaryQ_eq_of_totalMobility_ne_zero hT, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  set lw := U 0 ^ 2 / μw
  set lo := U 1 ^ 2 / μo
  set lg := satGas U ^ 2 / μg
  have hlT : totalMobility μw μo μg U = lw + lo + lg := totalMobility_apply μw μo μg U
  rw [hlT] at hT ⊢
  field_simp [hT]
  ring

/-- Sum-of-squares representation of the quadratic form `xᵀ Q(U) x`. -/
theorem capillaryQ_quadForm {μw μo μg : ℝ} {U : Fin 2 → ℝ}
    (hT : totalMobility μw μo μg U ≠ 0) (x : Fin 2 → ℝ) :
    x ⬝ᵥ (capillaryQ μw μo μg U *ᵥ x) =
      ((U 0 ^ 2 / μw) * (satGas U ^ 2 / μg) * x 0 ^ 2 +
        (U 1 ^ 2 / μo) * (satGas U ^ 2 / μg) * x 1 ^ 2 +
        (U 0 ^ 2 / μw) * (U 1 ^ 2 / μo) * (x 0 - x 1) ^ 2) / totalMobility μw μo μg U := by
  rw [capillaryQ_eq_of_totalMobility_ne_zero hT]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- `Q(U)` is symmetric positive definite in the interior `int(Ω)` for positive viscosities. -/
theorem capillaryQ_posDef_of_mem_satTriangleInterior {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg)
    {U : Fin 2 → ℝ} (hU : U ∈ satTriangleInterior) :
    (capillaryQ μw μo μg U).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨capillaryQ_isHermitian μw μo μg U, fun x hx ↦ ?_⟩
  have hT : 0 < totalMobility μw μo μg U := totalMobility_pos hμw hμo hμg U
  rw [star_trivial, capillaryQ_quadForm hT.ne' x]
  have hU' := mem_satTriangleInterior_iff.mp hU
  have hsg : 0 < satGas U := by simp only [satGas_apply]; linarith
  have hlw : 0 < U 0 ^ 2 / μw := div_pos (sq_pos_of_pos hU'.1) hμw
  have hlo : 0 < U 1 ^ 2 / μo := div_pos (sq_pos_of_pos hU'.2.1) hμo
  have hlg : 0 < satGas U ^ 2 / μg := div_pos (sq_pos_of_pos hsg) hμg
  refine div_pos ?_ hT
  have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  have ht3 : 0 ≤ (U 0 ^ 2 / μw) * (U 1 ^ 2 / μo) * (x 0 - x 1) ^ 2 := by positivity
  rcases hx01 with h0 | h1
  · have ht1 : 0 < (U 0 ^ 2 / μw) * (satGas U ^ 2 / μg) * x 0 ^ 2 := by positivity
    have ht2 : 0 ≤ (U 1 ^ 2 / μo) * (satGas U ^ 2 / μg) * x 1 ^ 2 := by positivity
    linarith
  · have ht1 : 0 ≤ (U 0 ^ 2 / μw) * (satGas U ^ 2 / μg) * x 0 ^ 2 := by positivity
    have ht2 : 0 < (U 1 ^ 2 / μo) * (satGas U ^ 2 / μg) * x 1 ^ 2 := by positivity
    linarith

/-- The capillary-pressure Jacobian `P'(U)` (`\eqref{PUprima}`) is symmetric (`IsHermitian`). -/
theorem capillaryP'_isHermitian (cow cog : ℝ) (U : Fin 2 → ℝ) :
    (capillaryP' cow cog U).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, star_trivial, capillaryP'_apply]
  fin_cases i <;> fin_cases j <;> rfl

/-- Determinant of `P'(U)`: `det P'(U) = ς * τ`. -/
theorem capillaryP'_det (cow cog : ℝ) (U : Fin 2 → ℝ) :
    (capillaryP' cow cog U).det =
      ((cow / 2) * (1 + U 0) / (U 0 * Real.sqrt (U 0))) *
        ((cog / 2) * (1 + satGas U) / (satGas U * Real.sqrt (satGas U))) := by
  rw [capillaryP'_apply, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Sum-of-squares representation of the quadratic form `xᵀ P'(U) x`. -/
theorem capillaryP'_quadForm (cow cog : ℝ) (U : Fin 2 → ℝ) (x : Fin 2 → ℝ) :
    x ⬝ᵥ (capillaryP' cow cog U *ᵥ x) =
      ((cow / 2) * (1 + U 0) / (U 0 * Real.sqrt (U 0))) * x 0 ^ 2 +
        ((cog / 2) * (1 + satGas U) / (satGas U * Real.sqrt (satGas U))) * (x 0 + x 1) ^ 2 := by
  rw [capillaryP'_apply]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- `P'(U)` is symmetric positive definite in the interior `int(Ω)` for `c_{ow}, c_{og} > 0`. -/
theorem capillaryP'_posDef_of_mem_satTriangleInterior {cow cog : ℝ}
    (hcow : 0 < cow) (hcog : 0 < cog) {U : Fin 2 → ℝ} (hU : U ∈ satTriangleInterior) :
    (capillaryP' cow cog U).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨capillaryP'_isHermitian cow cog U, fun x hx ↦ ?_⟩
  rw [star_trivial, capillaryP'_quadForm cow cog U x]
  have hU' := mem_satTriangleInterior_iff.mp hU
  have hsg : 0 < satGas U := by simp only [satGas_apply]; linarith
  have hvarsigma : 0 < (cow / 2) * (1 + U 0) / (U 0 * Real.sqrt (U 0)) := by
    have hsw : 0 < U 0 := hU'.1
    have h1 : 0 < 1 + U 0 := by linarith
    have hsq : 0 < Real.sqrt (U 0) := Real.sqrt_pos.mpr hsw
    positivity
  have htau : 0 < (cog / 2) * (1 + satGas U) / (satGas U * Real.sqrt (satGas U)) := by
    have h1 : 0 < 1 + satGas U := by linarith
    have hsq : 0 < Real.sqrt (satGas U) := Real.sqrt_pos.mpr hsg
    positivity
  by_cases hx0 : x 0 = 0
  · have hx1 : x 1 ≠ 0 := by
      intro h1
      apply hx
      ext i
      fin_cases i
      · exact hx0
      · exact h1
    rw [hx0]
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add]
    positivity
  · have ht1 : 0 < ((cow / 2) * (1 + U 0) / (U 0 * Real.sqrt (U 0))) * x 0 ^ 2 := by positivity
    have ht2 : 0 ≤ ((cog / 2) * (1 + satGas U) / (satGas U * Real.sqrt (satGas U))) *
        (x 0 + x 1) ^ 2 := by positivity
    linarith

/-- `det B(U) > 0` throughout the interior `int(Ω)` for positive parameters. -/
theorem capillaryB_det_pos_of_mem_satTriangleInterior {μw μo μg cow cog : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (hcow : 0 < cow) (hcog : 0 < cog)
    {U : Fin 2 → ℝ} (hU : U ∈ satTriangleInterior) :
    0 < (capillaryB μw μo μg cow cog U).det := by
  rw [capillaryB_apply, Matrix.det_mul]
  have hT : 0 < totalMobility μw μo μg U := totalMobility_pos hμw hμo hμg U
  have hU' := mem_satTriangleInterior_iff.mp hU
  have hsg : 0 < satGas U := by simp only [satGas_apply]; linarith
  have hQ : 0 < (capillaryQ μw μo μg U).det := by
    rw [capillaryQ_det hT.ne']
    have hsw : 0 < U 0 := hU'.1
    have hso : 0 < U 1 := hU'.2.1
    positivity
  have hP : 0 < (capillaryP' cow cog U).det := by
    rw [capillaryP'_det]
    have hsw : 0 < U 0 := hU'.1
    have h1w : 0 < 1 + U 0 := by linarith
    have h1g : 0 < 1 + satGas U := by linarith
    have hsqw : 0 < Real.sqrt (U 0) := Real.sqrt_pos.mpr hsw
    have hsqg : 0 < Real.sqrt (satGas U) := Real.sqrt_pos.mpr hsg
    positivity
  exact mul_pos hQ hP

/-- `det B(U) = 0` on the boundary `∂Ω` (`s_w = 0`, `s_o = 0`, or `s_g = 0`, `\eqref{V7}`). -/
theorem capillaryB_det_eq_zero_on_boundary {μw μo μg cow cog : ℝ} {U : Fin 2 → ℝ}
    (hT : totalMobility μw μo μg U ≠ 0) (hbd : U 0 = 0 ∨ U 1 = 0 ∨ satGas U = 0) :
    (capillaryB μw μo μg cow cog U).det = 0 := by
  rw [capillaryB_apply, Matrix.det_mul, capillaryQ_det hT]
  rcases hbd with h0 | h1 | hg
  · rw [h0]; simp
  · rw [h1]; simp
  · rw [hg]; simp

/-- Corollary: `det B(U) = 0` for every state `U ∈ boundarySatTriangle`. -/
theorem capillaryB_det_eq_zero_of_mem_boundarySatTriangle {μw μo μg cow cog : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg)
    {U : Fin 2 → ℝ} (hU : U ∈ boundarySatTriangle) :
    (capillaryB μw μo μg cow cog U).det = 0 :=
  capillaryB_det_eq_zero_on_boundary (totalMobility_pos hμw hμo hμg U).ne' hU.2

/-- Symmetrization of `B(U)`: the product `P'(U) B(U) = P'(U) Q(U) P'(U)` is symmetric. -/
theorem capillaryB_symmetrized_isHermitian (μw μo μg cow cog : ℝ) (U : Fin 2 → ℝ) :
    (capillaryP' cow cog U * capillaryB μw μo μg cow cog U).IsHermitian := by
  rw [capillaryB_apply, ← Matrix.mul_assoc]
  change (capillaryP' cow cog U * capillaryQ μw μo μg U * capillaryP' cow cog U)ᴴ = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (capillaryP'_isHermitian cow cog U).eq, (capillaryQ_isHermitian μw μo μg U).eq,
    Matrix.mul_assoc]

/-- Symmetrized positive-definiteness (L375 repair): `P'(U) B(U) = P'(U) Q(U) P'(U)` is symmetric
positive definite on `int(Ω)`. -/
theorem capillaryB_symmetrized_posDef_of_mem_satTriangleInterior {μw μo μg cow cog : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (hcow : 0 < cow) (hcog : 0 < cog)
    {U : Fin 2 → ℝ} (hU : U ∈ satTriangleInterior) :
    (capillaryP' cow cog U * capillaryB μw μo μg cow cog U).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨capillaryB_symmetrized_isHermitian μw μo μg cow cog U, fun x hx ↦ ?_⟩
  have hQ := (Matrix.posDef_iff_dotProduct_mulVec.mp
    (capillaryQ_posDef_of_mem_satTriangleInterior hμw hμo hμg hU)).2
  have hP := capillaryP'_posDef_of_mem_satTriangleInterior hcow hcog hU
  have hPx_ne : capillaryP' cow cog U *ᵥ x ≠ 0 := by
    intro hzero
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hP).2 hx
    rw [hzero, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have heq : star x ⬝ᵥ ((capillaryP' cow cog U * capillaryB μw μo μg cow cog U) *ᵥ x) =
      star (capillaryP' cow cog U *ᵥ x) ⬝ᵥ
        (capillaryQ μw μo μg U *ᵥ (capillaryP' cow cog U *ᵥ x)) := by
    rw [capillaryB_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, star_trivial,
      star_trivial, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hPt : (capillaryP' cow cog U)ᵀ = capillaryP' cow cog U := by
      ext i j
      simpa [Matrix.conjTranspose_apply] using
        congrFun (congrFun (capillaryP'_isHermitian cow cog U).eq i) j
    rw [hPt]
  rw [heq]
  exact hQ hPx_ne

private lemma posDef_fin_two_entries {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) :
    M 1 0 = M 0 1 ∧ 0 < M 0 0 ∧ 0 < M 1 1 ∧ 0 < M.det := by
  have hH := (Matrix.posDef_iff_dotProduct_mulVec.mp hM).1
  have hq := (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2
  have hsym : M 1 0 = M 0 1 := by
    have := congrFun (congrFun hH.eq 0) 1
    simpa [Matrix.conjTranspose_apply] using this
  have h00 : 0 < M 0 0 := by
    have h := hq (x := ![1, 0]) (by intro h0; exact one_ne_zero (congrFun h0 0))
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h
  have h11 : 0 < M 1 1 := by
    have h := hq (x := ![0, 1]) (by intro h0; exact one_ne_zero (congrFun h0 1))
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h
  have hdet : 0 < M.det := by
    have hv : ![-M 0 1, M 0 0] ≠ (0 : Fin 2 → ℝ) := by
      intro h0
      have := congrFun h0 1
      simp at this
      linarith
    have h := hq (x := ![-M 0 1, M 0 0]) hv
    rw [star_trivial] at h
    rw [Matrix.det_fin_two]
    have hcalc : ![-M 0 1, M 0 0] ⬝ᵥ (M *ᵥ ![-M 0 1, M 0 0]) =
        M 0 0 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, hsym]
      ring
    rw [hcalc] at h
    nlinarith
  exact ⟨hsym, h00, h11, hdet⟩

private lemma posDef_mul_trace_pos_and_discr_nonneg {A C : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.PosDef) (hC : C.PosDef) :
    0 < (A * C).trace ∧ 0 ≤ (A * C).trace ^ 2 - 4 * (A * C).det := by
  obtain ⟨hAsym, hA00, _, hAdet⟩ := posDef_fin_two_entries hA
  obtain ⟨hCsym, hC00, hC11, hCdet⟩ := posDef_fin_two_entries hC
  have htr_eq : (A * C).trace = A 0 0 * C 0 0 + 2 * A 0 1 * C 0 1 + A 1 1 * C 1 1 := by
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hAsym, hCsym]
    ring
  have hdet_eq : (A * C).det =
      (A 0 0 * A 1 1 - A 0 1 ^ 2) * (C 0 0 * C 1 1 - C 0 1 ^ 2) := by
    rw [Matrix.det_mul, Matrix.det_fin_two, Matrix.det_fin_two, hAsym, hCsym]
    ring
  rw [Matrix.det_fin_two, hAsym] at hAdet
  rw [Matrix.det_fin_two, hCsym] at hCdet
  constructor
  · have hid : A 0 0 * C 0 0 * (A * C).trace =
        (A 0 0 * C 0 0 + A 0 1 * C 0 1) ^ 2 +
          (A 0 0 * A 1 1 - A 0 1 * A 0 1) * (C 0 0 * C 1 1) +
          (C 0 0 * C 1 1 - C 0 1 * C 0 1) * A 0 1 ^ 2 := by
      rw [htr_eq]
      ring
    have hrhs : 0 < A 0 0 * C 0 0 * (A * C).trace := by
      rw [hid]
      have ht1 : 0 ≤ (A 0 0 * C 0 0 + A 0 1 * C 0 1) ^ 2 := sq_nonneg _
      have ht2 : 0 < (A 0 0 * A 1 1 - A 0 1 * A 0 1) * (C 0 0 * C 1 1) := by positivity
      have ht3 : 0 ≤ (C 0 0 * C 1 1 - C 0 1 * C 0 1) * A 0 1 ^ 2 := by positivity
      linarith
    have hprod : 0 < A 0 0 * C 0 0 := mul_pos hA00 hC00
    nlinarith
  · have hid : C 0 0 ^ 2 * ((A * C).trace ^ 2 - 4 * (A * C).det) =
        (A 0 0 * C 0 0 ^ 2 + 2 * A 0 1 * C 0 0 * C 0 1 + 2 * A 1 1 * C 0 1 ^ 2 -
            A 1 1 * C 0 0 * C 1 1) ^ 2 +
          4 * (C 0 0 * C 1 1 - C 0 1 * C 0 1) * (A 0 1 * C 0 0 + A 1 1 * C 0 1) ^ 2 := by
      rw [htr_eq, hdet_eq]
      ring
    have hrhs : 0 ≤ C 0 0 ^ 2 * ((A * C).trace ^ 2 - 4 * (A * C).det) := by
      rw [hid]
      positivity
    have hsq : 0 < C 0 0 ^ 2 := sq_pos_of_pos hC00
    nlinarith

/-- Strict positivity of `tr B(U)` on `int(Ω)`. -/
theorem capillaryB_trace_pos_of_mem_satTriangleInterior {μw μo μg cow cog : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (hcow : 0 < cow) (hcog : 0 < cog)
    {U : Fin 2 → ℝ} (hU : U ∈ satTriangleInterior) :
    0 < (capillaryB μw μo μg cow cog U).trace := by
  rw [capillaryB_apply]
  exact (posDef_mul_trace_pos_and_discr_nonneg
    (capillaryQ_posDef_of_mem_satTriangleInterior hμw hμo hμg hU)
    (capillaryP'_posDef_of_mem_satTriangleInterior hcow hcog hU)).1

/-- Non-negativity of the characteristic discriminant `(tr B(U))^2 - 4 det B(U)` on `int(Ω)`. -/
theorem capillaryB_discr_nonneg_of_mem_satTriangleInterior {μw μo μg cow cog : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (hcow : 0 < cow) (hcog : 0 < cog)
    {U : Fin 2 → ℝ} (hU : U ∈ satTriangleInterior) :
    0 ≤ (capillaryB μw μo μg cow cog U).trace ^ 2 - 4 * (capillaryB μw μo μg cow cog U).det := by
  rw [capillaryB_apply]
  exact (posDef_mul_trace_pos_and_discr_nonneg
    (capillaryQ_posDef_of_mem_satTriangleInterior hμw hμo hμg hU)
    (capillaryP'_posDef_of_mem_satTriangleInterior hcow hcog hU)).2

/-- Every eigenvalue of `B(U)` on `int(Ω)` is real and strictly positive. -/
theorem capillaryB_charRoot_real_pos {μw μo μg cow cog : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (hcow : 0 < cow) (hcog : 0 < cog)
    {U : Fin 2 → ℝ} (hU : U ∈ satTriangleInterior) {μ : ℂ}
    (hμ : let B := capillaryB μw μo μg cow cog U
      ODE.IsPlanarCharRoot (B 0 0) (B 0 1) (B 1 0) (B 1 1) μ) :
    μ.im = 0 ∧ 0 < μ.re := by
  set B := capillaryB μw μo μg cow cog U
  have htr : 0 < B.trace :=
    capillaryB_trace_pos_of_mem_satTriangleInterior hμw hμo hμg hcow hcog hU
  have hdet : 0 < B.det :=
    capillaryB_det_pos_of_mem_satTriangleInterior hμw hμo hμg hcow hcog hU
  have hdisc : 0 ≤ B.trace ^ 2 - 4 * B.det :=
    capillaryB_discr_nonneg_of_mem_satTriangleInterior hμw hμo hμg hcow hcog hU
  rw [ODE.isPlanarCharRoot_iff] at hμ
  have htr' : B 0 0 + B 1 1 = B.trace := (Matrix.trace_fin_two B).symm
  have hdet' : B 0 0 * B 1 1 - B 0 1 * B 1 0 = B.det := (Matrix.det_fin_two B).symm
  rw [htr', hdet'] at hμ
  set s : ℝ := Real.sqrt (B.trace ^ 2 - 4 * B.det)
  have hs_sq : s ^ 2 = B.trace ^ 2 - 4 * B.det := Real.sq_sqrt hdisc
  have hfac : (2 * μ - (B.trace : ℂ) - (s : ℂ)) * (2 * μ - (B.trace : ℂ) + (s : ℂ)) = 0 := by
    have hsC : (s : ℂ) ^ 2 = (B.trace : ℂ) ^ 2 - 4 * (B.det : ℂ) := by exact_mod_cast hs_sq
    linear_combination 4 * hμ - hsC
  have hs_lt : s < B.trace := by
    have hsq_lt : s ^ 2 < B.trace ^ 2 := by linarith
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    nlinarith
  rcases mul_eq_zero.mp hfac with h1 | h2
  · have hμeq : μ = (((B.trace + s) / 2 : ℝ) : ℂ) := by
      push_cast
      linear_combination h1 / 2
    rw [hμeq, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, by linarith [Real.sqrt_nonneg (B.trace ^ 2 - 4 * B.det)]⟩
  · have hμeq : μ = (((B.trace - s) / 2 : ℝ) : ℂ) := by
      push_cast
      linear_combination h2 / 2
    rw [hμeq, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, by linarith⟩

/-- Explicit counterexample to the symmetry claim in `main.tex` line 375: even for equal unit
parameters (`μ_w = μ_o = μ_g = c_{ow} = c_{og} = 1`), `B(1/4, 1/2)` is not symmetric. -/
theorem capillaryB_not_isHermitian_witness :
    (![(1 / 4 : ℝ), 1 / 2] : Fin 2 → ℝ) ∈ satTriangleInterior ∧
      ¬ (capillaryB 1 1 1 1 1 ![(1 / 4 : ℝ), 1 / 2]).IsHermitian := by
  refine ⟨by rw [mem_satTriangleInterior_iff]; norm_num, fun hH ↦ ?_⟩
  have hentry := congrFun (congrFun hH.eq 0) 1
  rw [Matrix.conjTranspose_apply, star_trivial, capillaryB_apply, capillaryQ_apply,
    capillaryP'_apply] at hentry
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, coreyFracW_apply, coreyFracO_apply, totalMobility_apply,
    satGas_apply] at hentry
  norm_num [hsqrt] at hentry

end CapillaryMatrices

/-! ### 3. Rescaled vs. Unrescaled Traveling-Wave ODE (`\eqref{V7}`–`\eqref{V9}`) -/

section RescaledODE

/-- Adjugate cancellation identity `\eqref{V7}`–`\eqref{V9}`:
`B(U) *ᵥ V_res(U) = det(B(U)) • (F(U) - F(U⁻) - σ (U - U⁻))`. -/
theorem rescaledViscousField_eq_det_smul (F : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (Uminus : Fin 2 → ℝ) (σ : ℝ)
    (U : Fin 2 → ℝ) :
    B U *ᵥ rescaledViscousField F B Uminus σ U =
      (B U).det • (F U - F Uminus - σ • (U - Uminus)) := by
  rw [rescaledViscousField_apply, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
    Matrix.one_mulVec]

/-- Whenever `det B(U) ≠ 0`, the unrescaled ODE `\eqref{V8}` is equivalent to scaling the
adjugate-rescaled vector field `\eqref{V9}` by `(det B(U))⁻¹`. -/
theorem viscousField_eq_iff_of_det_ne_zero (F : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) {Uminus U dγ : Fin 2 → ℝ} {σ : ℝ}
    (hdet : (B U).det ≠ 0) :
    B U *ᵥ dγ = F U - F Uminus - σ • (U - Uminus) ↔
      dγ = (B U).det⁻¹ • rescaledViscousField F B Uminus σ U := by
  constructor
  · intro h
    have hmul : (B U).adjugate *ᵥ (B U *ᵥ dγ) = rescaledViscousField F B Uminus σ U := by
      rw [h, rescaledViscousField_apply]
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
    rw [← hmul, inv_smul_smul₀ hdet]
  · intro h
    rw [h, Matrix.mulVec_smul, rescaledViscousField_eq_det_smul, smul_smul,
      inv_mul_cancel₀ hdet, one_smul]

/-- Reparametrizing an unrescaled viscous profile (`\eqref{V8}`) by `dξ/dη = det B(U)`
(`\eqref{V7}`) produces a solution of the adjugate-rescaled ODE `\eqref{V9}`. -/
theorem isRescaledViscousProfile_comp_of_isViscousProfile (F : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) {σ : ℝ} {Uminus Uplus : Fin 2 → ℝ}
    {γ : ℝ → Fin 2 → ℝ} {ξ : ℝ → ℝ}
    (hγ : IsViscousProfile F B σ Uminus Uplus γ)
    (hξ : ∀ η : ℝ, HasDerivAt ξ (B (γ (ξ η))).det η)
    (hbot : Tendsto ξ atBot atBot) (htop : Tendsto ξ atTop atTop) :
    IsRescaledViscousProfile F B σ Uminus Uplus (γ ∘ ξ) := by
  rw [isViscousProfile_iff] at hγ
  rw [isRescaledViscousProfile_iff]
  obtain ⟨hode, hγbot, hγtop⟩ := hγ
  refine ⟨fun η ↦ ?_, hγbot.comp hbot, hγtop.comp htop⟩
  obtain ⟨hmem, dγ, hdγ, heq⟩ := hode (ξ η)
  refine ⟨hmem, ?_⟩
  have hcomp : HasDerivAt (γ ∘ ξ) ((B (γ (ξ η))).det • dγ) η := hdγ.scomp η (hξ η)
  have hval : (B (γ (ξ η))).det • dγ = rescaledViscousField F B Uminus σ ((γ ∘ ξ) η) := by
    calc
      (B (γ (ξ η))).det • dγ
          = ((B (γ (ξ η))).adjugate * B (γ (ξ η))) *ᵥ dγ := by
            rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (B (γ (ξ η))).adjugate *ᵥ (B (γ (ξ η)) *ᵥ dγ) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = rescaledViscousField F B Uminus σ ((γ ∘ ξ) η) := by
            rw [heq, rescaledViscousField_apply]; rfl
  rwa [hval] at hcomp

/-- Conversely, reparametrizing a rescaled viscous profile (`\eqref{V9}`) on a non-singular locus
`det B(U) ≠ 0` by `dη/dξ = (det B(U))⁻¹` recovers a solution of `\eqref{V8}`. -/
theorem isViscousProfile_comp_of_isRescaledViscousProfile (F : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) {σ : ℝ} {Uminus Uplus : Fin 2 → ℝ}
    {γ : ℝ → Fin 2 → ℝ} {η : ℝ → ℝ}
    (hγ : IsRescaledViscousProfile F B σ Uminus Uplus γ)
    (hη : ∀ ξ : ℝ, (B (γ (η ξ))).det ≠ 0 ∧ HasDerivAt η (B (γ (η ξ))).det⁻¹ ξ)
    (hbot : Tendsto η atBot atBot) (htop : Tendsto η atTop atTop) :
    IsViscousProfile F B σ Uminus Uplus (γ ∘ η) := by
  rw [isRescaledViscousProfile_iff] at hγ
  rw [isViscousProfile_iff]
  obtain ⟨hode, hγbot, hγtop⟩ := hγ
  refine ⟨fun ξ ↦ ?_, hγbot.comp hbot, hγtop.comp htop⟩
  obtain ⟨hmem, hdγ⟩ := hode (η ξ)
  obtain ⟨hdet, hdη⟩ := hη ξ
  refine ⟨hmem, (B (γ (η ξ))).det⁻¹ • rescaledViscousField F B Uminus σ (γ (η ξ)),
    hdγ.scomp ξ hdη, ?_⟩
  exact (viscousField_eq_iff_of_det_ne_zero F B hdet).mpr rfl

end RescaledODE

/-! ### 4. Equilibrium Preservation under General `B` (Section 7.1) -/

section GeneralBEquilibria

/-- Linearized matrix `adj(B(U)) (DF(U) - σ I)` of the adjugate-rescaled ODE `\eqref{V9}` at an
equilibrium `U`. -/
def linearizedRescaledField (μw μo μg : ℝ)
    (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (σ : ℝ) (U : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (B U).adjugate * linearizedIdField μw μo μg σ U

lemma linearizedRescaledField_def (μw μo μg : ℝ)
    (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (σ : ℝ) :
    linearizedRescaledField μw μo μg B σ =
      fun U ↦ (B U).adjugate * linearizedIdField μw μo μg σ U := (rfl)

@[simp] lemma linearizedRescaledField_apply (μw μo μg : ℝ)
    (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (σ : ℝ) (U : Fin 2 → ℝ) :
    linearizedRescaledField μw μo μg B σ U =
      (B U).adjugate * linearizedIdField μw μo μg σ U := (rfl)

/-- For `2 × 2` matrices, `det(adj(M) A) = det(M) det(A)`. -/
theorem det_adjugate_mul_fin_two (M A : Matrix (Fin 2) (Fin 2) ℝ) :
    (M.adjugate * A).det = M.det * A.det := by
  rw [Matrix.det_mul, Matrix.det_adjugate]
  simp

/-- Determinant factorization for the linearized rescaled vector field `\eqref{V9}`:
`det(adj(B(U)) (DF(U) - σ I)) = det(B(U)) * det(DF(U) - σ I)`. -/
theorem linearizedRescaledField_det (μw μo μg : ℝ)
    (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (σ : ℝ) (U : Fin 2 → ℝ) :
    (linearizedRescaledField μw μo μg B σ U).det =
      (B U).det * (linearizedIdField μw μo μg σ U).det :=
  det_adjugate_mul_fin_two (B U) (linearizedIdField μw μo μg σ U)

/-- Whenever `det B(U) > 0`, planar saddles of `\eqref{V9}` coincide identically with planar
saddles of the identity-viscosity system `DF(U) - σ I` (Section 7.1). -/
theorem isPlanarSaddle_linearizedRescaledField_iff {μw μo μg : ℝ}
    {B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {σ : ℝ} {U : Fin 2 → ℝ}
    (hdet : 0 < (B U).det) :
    IsPlanarSaddle (linearizedRescaledField μw μo μg B σ U) ↔
      IsPlanarSaddle (linearizedIdField μw μo μg σ U) := by
  rw [isPlanarSaddle_iff, isPlanarSaddle_iff, linearizedRescaledField_det]
  exact ⟨fun h ↦ neg_of_mul_neg_right h hdet.le, fun h ↦ mul_neg_of_pos_of_neg hdet h⟩

/-- Whenever `det B(U) > 0`, zero-determinant (non-hyperbolic / characteristic) equilibria of
`\eqref{V9}` coincide with those of `DF(U) - σ I`. -/
theorem linearizedRescaledField_det_eq_zero_iff {μw μo μg : ℝ}
    {B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {σ : ℝ} {U : Fin 2 → ℝ}
    (hdet : 0 < (B U).det) :
    (linearizedRescaledField μw μo μg B σ U).det = 0 ↔
      (linearizedIdField μw μo μg σ U).det = 0 := by
  rw [linearizedRescaledField_det, mul_eq_zero]
  simp [hdet.ne']

/-- Every crossing discontinuity between states with `det B > 0` forms a pair of planar saddles
for the rescaled ODE `\eqref{V9}` (Section 7.1). -/
theorem crossing_saddles_of_det_pos {μw μo μg σ : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg)
    {B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {Uminus Uplus : Fin 2 → ℝ}
    (hBm : 0 < (B Uminus).det) (hBp : 0 < (B Uplus).det)
    (hcross : IsCrossingDiscontinuity μw μo μg σ Uminus Uplus) :
    IsPlanarSaddle (linearizedRescaledField μw μo μg B σ Uminus) ∧
      IsPlanarSaddle (linearizedRescaledField μw μo μg B σ Uplus) := by
  have hid := (typeEqui_of_lax_id
    (jacDiscr_nonneg_of_mem_satTriangle hμw hμo hμg Uminus)
    (jacDiscr_nonneg_of_mem_satTriangle hμw hμo hμg Uplus)).2.2.1 hcross
  exact ⟨(isPlanarSaddle_linearizedRescaledField_iff hBm).mpr hid.1,
    (isPlanarSaddle_linearizedRescaledField_iff hBp).mpr hid.2⟩

/-- For the realistic capillary viscosity matrix `capillaryB`, any crossing discontinuity between
interior states `U⁻, U⁺ ∈ int(Ω)` yields a pair of planar saddles of `\eqref{V9}`. -/
theorem crossing_saddles_capillaryB_of_mem_satTriangleInterior {μw μo μg cow cog σ : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (hcow : 0 < cow) (hcog : 0 < cog)
    {Uminus Uplus : Fin 2 → ℝ}
    (hUm : Uminus ∈ satTriangleInterior) (hUp : Uplus ∈ satTriangleInterior)
    (hcross : IsCrossingDiscontinuity μw μo μg σ Uminus Uplus) :
    IsPlanarSaddle (linearizedRescaledField μw μo μg (capillaryB μw μo μg cow cog) σ Uminus) ∧
      IsPlanarSaddle (linearizedRescaledField μw μo μg (capillaryB μw μo μg cow cog) σ Uplus) :=
  crossing_saddles_of_det_pos hμw hμo hμg
    (capillaryB_det_pos_of_mem_satTriangleInterior hμw hμo hμg hcow hcog hUm)
    (capillaryB_det_pos_of_mem_satTriangleInterior hμw hμo hμg hcow hcog hUp)
    hcross

/-- On the triangle boundary `∂Ω`, the linearized rescaled vector field for `capillaryB` has
vanishing determinant because `det B(U) = 0`. -/
theorem linearizedRescaledField_det_eq_zero_capillaryB_on_boundary {μw μo μg cow cog σ : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg)
    {U : Fin 2 → ℝ} (hU : U ∈ boundarySatTriangle) :
    (linearizedRescaledField μw μo μg (capillaryB μw μo μg cow cog) σ U).det = 0 := by
  rw [linearizedRescaledField_det,
    capillaryB_det_eq_zero_of_mem_boundarySatTriangle hμw hμo hμg hU, zero_mul]

end GeneralBEquilibria

/-! ### 5. General-`B` Undercompressive Boundaries (Sections 7.2–7.3) -/

section GeneralBoundaries

/-- Slow characteristic boundary (`SCB`) for a general viscosity matrix `B` (Sections 7.2–7.3):
triples `(U⁻, U⁺, σ)` in `Ω × Ω × ℝ` forming an admissible left-characteristic `s`-shock with a
rescaled viscous profile (`\eqref{V9}`). -/
def generalSCB (μw μo μg : ℝ)
    (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) :
    Set ((Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) :=
  {p | p.1 ∈ satTriangle ∧ p.2.1 ∈ satTriangle ∧
    IsLeftCharSShock μw μo μg p.2.2 p.1 p.2.1 ∧
    ∃ γ : ℝ → Fin 2 → ℝ, IsRescaledViscousProfile (coreyFlux μw μo μg) B p.2.2 p.1 p.2.1 γ}

/-- Fast characteristic boundary (`FCB`) for a general viscosity matrix `B` (Sections 7.2–7.3):
triples `(U⁻, U⁺, σ)` in `Ω × Ω × ℝ` forming an admissible right-characteristic `f`-shock with a
rescaled viscous profile (`\eqref{V9}`). -/
def generalFCB (μw μo μg : ℝ)
    (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) :
    Set ((Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) :=
  {p | p.1 ∈ satTriangle ∧ p.2.1 ∈ satTriangle ∧
    IsRightCharFShock μw μo μg p.2.2 p.1 p.2.1 ∧
    ∃ γ : ℝ → Fin 2 → ℝ, IsRescaledViscousProfile (coreyFlux μw μo μg) B p.2.2 p.1 p.2.1 γ}

/-- Undercompressive characteristic boundary (`UCB`) for a general viscosity matrix `B`
(Sections 7.2–7.3): triples `(U⁻, U⁺, σ)` in `Ω × Ω × ℝ` forming an admissible left-characteristic
`u`-shock with a rescaled viscous profile (`\eqref{V9}`). -/
def generalUCB (μw μo μg : ℝ)
    (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) :
    Set ((Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) :=
  {p | p.1 ∈ satTriangle ∧ p.2.1 ∈ satTriangle ∧
    IsLeftCharUShock μw μo μg p.2.2 p.1 p.2.1 ∧
    ∃ γ : ℝ → Fin 2 → ℝ, IsRescaledViscousProfile (coreyFlux μw μo μg) B p.2.2 p.1 p.2.1 γ}

/-- Genuine undercompressive boundary (`GUB`) for a general viscosity matrix `B`
(Sections 7.2–7.3): admissible undercompressive shocks `(U⁻, U⁺, σ)` whose right state `U⁺`
lies on the boundary `∂Ω` of the saturation triangle. -/
def generalGUB (μw μo μg : ℝ)
    (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) :
    Set ((Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) :=
  {p | IsAdmissibleUndercompressiveShock μw μo μg B p.2.2 p.1 p.2.1 ∧
    p.2.1 ∈ boundarySatTriangle}

lemma generalSCB_def (μw μo μg : ℝ) (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) :
    generalSCB μw μo μg B =
      {p | p.1 ∈ satTriangle ∧ p.2.1 ∈ satTriangle ∧
        IsLeftCharSShock μw μo μg p.2.2 p.1 p.2.1 ∧
        ∃ γ : ℝ → Fin 2 → ℝ,
          IsRescaledViscousProfile (coreyFlux μw μo μg) B p.2.2 p.1 p.2.1 γ} := (rfl)

lemma generalFCB_def (μw μo μg : ℝ) (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) :
    generalFCB μw μo μg B =
      {p | p.1 ∈ satTriangle ∧ p.2.1 ∈ satTriangle ∧
        IsRightCharFShock μw μo μg p.2.2 p.1 p.2.1 ∧
        ∃ γ : ℝ → Fin 2 → ℝ,
          IsRescaledViscousProfile (coreyFlux μw μo μg) B p.2.2 p.1 p.2.1 γ} := (rfl)

lemma generalUCB_def (μw μo μg : ℝ) (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) :
    generalUCB μw μo μg B =
      {p | p.1 ∈ satTriangle ∧ p.2.1 ∈ satTriangle ∧
        IsLeftCharUShock μw μo μg p.2.2 p.1 p.2.1 ∧
        ∃ γ : ℝ → Fin 2 → ℝ,
          IsRescaledViscousProfile (coreyFlux μw μo μg) B p.2.2 p.1 p.2.1 γ} := (rfl)

lemma generalGUB_def (μw μo μg : ℝ) (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) :
    generalGUB μw μo μg B =
      {p | IsAdmissibleUndercompressiveShock μw μo μg B p.2.2 p.1 p.2.1 ∧
        p.2.1 ∈ boundarySatTriangle} := (rfl)

@[simp] theorem mem_generalSCB_iff {μw μo μg : ℝ}
    {B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ} :
    p ∈ generalSCB μw μo μg B ↔
      p.1 ∈ satTriangle ∧ p.2.1 ∈ satTriangle ∧
        IsLeftCharSShock μw μo μg p.2.2 p.1 p.2.1 ∧
        ∃ γ : ℝ → Fin 2 → ℝ,
          IsRescaledViscousProfile (coreyFlux μw μo μg) B p.2.2 p.1 p.2.1 γ := (Iff.rfl)

@[simp] theorem mem_generalFCB_iff {μw μo μg : ℝ}
    {B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ} :
    p ∈ generalFCB μw μo μg B ↔
      p.1 ∈ satTriangle ∧ p.2.1 ∈ satTriangle ∧
        IsRightCharFShock μw μo μg p.2.2 p.1 p.2.1 ∧
        ∃ γ : ℝ → Fin 2 → ℝ,
          IsRescaledViscousProfile (coreyFlux μw μo μg) B p.2.2 p.1 p.2.1 γ := (Iff.rfl)

@[simp] theorem mem_generalUCB_iff {μw μo μg : ℝ}
    {B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ} :
    p ∈ generalUCB μw μo μg B ↔
      p.1 ∈ satTriangle ∧ p.2.1 ∈ satTriangle ∧
        IsLeftCharUShock μw μo μg p.2.2 p.1 p.2.1 ∧
        ∃ γ : ℝ → Fin 2 → ℝ,
          IsRescaledViscousProfile (coreyFlux μw μo μg) B p.2.2 p.1 p.2.1 γ := (Iff.rfl)

@[simp] theorem mem_generalGUB_iff {μw μo μg : ℝ}
    {B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ} :
    p ∈ generalGUB μw μo μg B ↔
      IsAdmissibleUndercompressiveShock μw μo μg B p.2.2 p.1 p.2.1 ∧
        p.2.1 ∈ boundarySatTriangle := (Iff.rfl)

/-- Every genuine undercompressive boundary point lies on the undercompressive surface `T`. -/
theorem generalGUB_subset_undercompressiveSurface (μw μo μg : ℝ)
    (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) :
    generalGUB μw μo μg B ⊆ undercompressiveSurface μw μo μg B := by
  intro p hp
  rw [mem_generalGUB_iff] at hp
  rw [mem_undercompressiveSurface_iff]
  exact hp.1

/-- The slow characteristic boundary `SCB` is disjoint from the open crossing surface `T`. -/
theorem generalSCB_disjoint_undercompressiveSurface (μw μo μg : ℝ)
    (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) :
    Disjoint (generalSCB μw μo μg B) (undercompressiveSurface μw μo μg B) := by
  rw [Set.disjoint_left]
  intro p hscb hT
  rw [mem_generalSCB_iff, isLeftCharSShock_iff] at hscb
  rw [mem_undercompressiveSurface_iff, isAdmissibleUndercompressiveShock_iff,
    isCrossingDiscontinuity_iff] at hT
  have heq : p.2.2 = slowSpeed μw μo μg p.1 := hscb.2.2.1.2.2.1
  have hlt : slowSpeed μw μo μg p.1 < p.2.2 := hT.2.2.1.2.2.1
  linarith

/-- The fast characteristic boundary `FCB` is disjoint from the open crossing surface `T`. -/
theorem generalFCB_disjoint_undercompressiveSurface (μw μo μg : ℝ)
    (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) :
    Disjoint (generalFCB μw μo μg B) (undercompressiveSurface μw μo μg B) := by
  rw [Set.disjoint_left]
  intro p hfcb hT
  rw [mem_generalFCB_iff, isRightCharFShock_iff] at hfcb
  rw [mem_undercompressiveSurface_iff, isAdmissibleUndercompressiveShock_iff,
    isCrossingDiscontinuity_iff] at hT
  have heq : fastSpeed μw μo μg p.2.1 = p.2.2 := hfcb.2.2.1.2.1
  have hlt : p.2.2 < fastSpeed μw μo μg p.2.1 := hT.2.2.1.2.2.2.2.2
  linarith

/-- The undercompressive characteristic boundary `UCB` is disjoint from the open crossing
surface `T`. -/
theorem generalUCB_disjoint_undercompressiveSurface (μw μo μg : ℝ)
    (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) :
    Disjoint (generalUCB μw μo μg B) (undercompressiveSurface μw μo μg B) := by
  rw [Set.disjoint_left]
  intro p hucb hT
  rw [mem_generalUCB_iff, isLeftCharUShock_iff] at hucb
  rw [mem_undercompressiveSurface_iff, isAdmissibleUndercompressiveShock_iff,
    isCrossingDiscontinuity_iff] at hT
  have heq : p.2.2 = fastSpeed μw μo μg p.1 := hucb.2.2.1.2.2.1
  have hlt : p.2.2 < fastSpeed μw μo μg p.1 := hT.2.2.1.2.2.2.1
  linarith

/-- The strict characteristic boundaries `FCB` and `UCB` are disjoint (they meet at the fast
double contact corner `λ_f(U⁻) = σ = λ_f(U⁺)`). -/
theorem generalFCB_disjoint_generalUCB (μw μo μg : ℝ)
    (B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) :
    Disjoint (generalFCB μw μo μg B) (generalUCB μw μo μg B) := by
  rw [Set.disjoint_left]
  intro p hfcb hucb
  rw [mem_generalFCB_iff, isRightCharFShock_iff] at hfcb
  rw [mem_generalUCB_iff, isLeftCharUShock_iff] at hucb
  have hlt : p.2.2 < fastSpeed μw μo μg p.1 := hfcb.2.2.1.2.2.1
  have heq : p.2.2 = fastSpeed μw μo μg p.1 := hucb.2.2.1.2.2.1
  linarith

private lemma satisfiesRankineHugoniot_symm {F : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {σ : ℝ}
    {Uminus Uplus : Fin 2 → ℝ}
    (h : MeasureTheory.SatisfiesRankineHugoniot F σ Uminus Uplus) :
    MeasureTheory.SatisfiesRankineHugoniot F σ Uplus Uminus := by
  rw [MeasureTheory.satisfiesRankineHugoniot_iff] at h ⊢
  calc
    F Uminus - F Uplus = -(F Uplus - F Uminus) := (neg_sub _ _).symm
    _ = -(σ • (Uplus - Uminus)) := by rw [h]
    _ = σ • (Uminus - Uplus) := by rw [← smul_neg, neg_sub]

/-- Any `SCB` point whose right state lies in `C` (e.g., `∂Ω` or `[W, O]`) has its left state in
the `s`-right-extension of `C` (characterizing `mathfrak{A}_1` in Sections 7.2–7.3). -/
theorem mem_rightExtension_false_of_mem_generalSCB {μw μo μg : ℝ}
    {B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {C : Set (Fin 2 → ℝ)}
    {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ}
    (hp : p ∈ generalSCB μw μo μg B) (hC : p.2.1 ∈ C) :
    p.1 ∈ rightExtension μw μo μg false C := by
  rw [mem_generalSCB_iff, isLeftCharSShock_iff] at hp
  rw [mem_rightExtension_iff]
  exact ⟨hp.1, p.2.1, hC, p.2.2, satisfiesRankineHugoniot_symm hp.2.2.1.1,
    by simpa [familySpeed_false] using hp.2.2.1.2.2.1⟩

/-- Any `UCB` point whose right state lies in `C` (e.g., `∂Ω` or `[W, O]`) has its left state in
the `f`-right-extension of `C` (characterizing `mathfrak{A}_2` in Sections 7.2–7.3). -/
theorem mem_rightExtension_true_of_mem_generalUCB {μw μo μg : ℝ}
    {B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {C : Set (Fin 2 → ℝ)}
    {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ}
    (hp : p ∈ generalUCB μw μo μg B) (hC : p.2.1 ∈ C) :
    p.1 ∈ rightExtension μw μo μg true C := by
  rw [mem_generalUCB_iff, isLeftCharUShock_iff] at hp
  rw [mem_rightExtension_iff]
  exact ⟨hp.1, p.2.1, hC, p.2.2, satisfiesRankineHugoniot_symm hp.2.2.1.1,
    by simpa [familySpeed_true] using hp.2.2.1.2.2.1⟩

/-- At the meeting corner of `FCB` and `UCB` (`λ_f(U⁻) = σ = λ_f(U⁺)` with `U⁻ ≠ U⁺`), both
`U⁻` and `U⁺` lie on the fast double contact locus (characterizing `mathfrak{Y}^Γ` and
`mathscr{Y}^Γ` in Sections 7.2–7.3). -/
theorem mem_fastDoubleContact_of_fcb_ucb_corner {μw μo μg σ : ℝ} {Uminus Uplus : Fin 2 → ℝ}
    (hUm : Uminus ∈ satTriangle) (hUp : Uplus ∈ satTriangle) (hne : Uminus ≠ Uplus)
    (hRH : MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ Uminus Uplus)
    (hfm : fastSpeed μw μo μg Uminus = σ) (hfp : σ = fastSpeed μw μo μg Uplus) :
    InFastDoubleContactLocus μw μo μg Uminus ∧ InFastDoubleContactLocus μw μo μg Uplus := by
  rw [inFastDoubleContactLocus_iff, inDoubleContactLocus_iff, inFastDoubleContactLocus_iff,
    inDoubleContactLocus_iff]
  exact ⟨⟨hUm, Uplus, hUp, hne.symm, σ, hRH, by simpa [familySpeed_true] using hfm,
      by simpa [familySpeed_true] using hfp⟩,
    ⟨hUp, Uminus, hUm, hne, σ, satisfiesRankineHugoniot_symm hRH,
      by simpa [familySpeed_true] using hfp.symm,
      by simpa [familySpeed_true] using hfm.symm⟩⟩

private lemma linearizedIdField_det_eq_mul {μw μo μg σ : ℝ} {U : Fin 2 → ℝ}
    (hdisc : 0 ≤ jacDiscr μw μo μg U) :
    (linearizedIdField μw μo μg σ U).det =
      (slowSpeed μw μo μg U - σ) * (fastSpeed μw μo μg U - σ) := by
  have htr : (coreyJacobian μw μo μg U).trace =
      slowSpeed μw μo μg U + fastSpeed μw μo μg U := by
    simp only [slowSpeed_apply, fastSpeed_apply]; ring
  have hdet : (coreyJacobian μw μo μg U).det =
      slowSpeed μw μo μg U * fastSpeed μw μo μg U := by
    simp only [slowSpeed_apply, fastSpeed_apply, jacDiscr_apply] at hdisc ⊢
    have hsq := Real.sq_sqrt hdisc
    nlinarith
  rw [linearizedIdField_apply]
  have h0 : (coreyJacobian μw μo μg U - σ • 1).det =
      (coreyJacobian μw μo μg U).det - (coreyJacobian μw μo μg U).trace * σ + σ ^ 2 := by
    simp [Matrix.det_fin_two, Matrix.trace_fin_two]; ring
  rw [h0, htr, hdet]
  ring

/-- Equilibrium structure along `generalSCB`: `U⁻` is non-hyperbolic (`det = 0`) and `U⁺` is a
planar saddle of `\eqref{V9}` whenever `det B(U⁺) > 0`. -/
theorem generalSCB_equilibria_of_det_pos {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg)
    {B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ}
    (hp : p ∈ generalSCB μw μo μg B) (hBp : 0 < (B p.2.1).det) :
    (linearizedRescaledField μw μo μg B p.2.2 p.1).det = 0 ∧
      IsPlanarSaddle (linearizedRescaledField μw μo μg B p.2.2 p.2.1) := by
  rw [mem_generalSCB_iff, isLeftCharSShock_iff] at hp
  have hdiscM := jacDiscr_nonneg_of_mem_satTriangle hμw hμo hμg p.1
  have hdiscP := jacDiscr_nonneg_of_mem_satTriangle hμw hμo hμg p.2.1
  have hdetM : (linearizedIdField μw μo μg p.2.2 p.1).det = 0 := by
    rw [linearizedIdField_det_eq_mul hdiscM, hp.2.2.1.2.2.1, sub_self, zero_mul]
  have hsadP : IsPlanarSaddle (linearizedIdField μw μo μg p.2.2 p.2.1) := by
    rw [isPlanarSaddle_iff, linearizedIdField_det_eq_mul hdiscP]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hp.2.2.1.2.1) (sub_pos.mpr hp.2.2.1.2.2.2)
  exact ⟨by rw [linearizedRescaledField_det, hdetM, mul_zero],
    (isPlanarSaddle_linearizedRescaledField_iff hBp).mpr hsadP⟩

/-- Equilibrium structure along `generalFCB`: `U⁻` is a planar saddle of `\eqref{V9}` whenever
`det B(U⁻) > 0`, and `U⁺` is non-hyperbolic (`det = 0`). -/
theorem generalFCB_equilibria_of_det_pos {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg)
    {B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ}
    (hp : p ∈ generalFCB μw μo μg B) (hBm : 0 < (B p.1).det) :
    IsPlanarSaddle (linearizedRescaledField μw μo μg B p.2.2 p.1) ∧
      (linearizedRescaledField μw μo μg B p.2.2 p.2.1).det = 0 := by
  rw [mem_generalFCB_iff, isRightCharFShock_iff] at hp
  have hdiscM := jacDiscr_nonneg_of_mem_satTriangle hμw hμo hμg p.1
  have hdiscP := jacDiscr_nonneg_of_mem_satTriangle hμw hμo hμg p.2.1
  have hsadM : IsPlanarSaddle (linearizedIdField μw μo μg p.2.2 p.1) := by
    rw [isPlanarSaddle_iff, linearizedIdField_det_eq_mul hdiscM]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hp.2.2.1.2.2.2) (sub_pos.mpr hp.2.2.1.2.2.1)
  have hdetP : (linearizedIdField μw μo μg p.2.2 p.2.1).det = 0 := by
    rw [linearizedIdField_det_eq_mul hdiscP, hp.2.2.1.2.1, sub_self, mul_zero]
  exact ⟨(isPlanarSaddle_linearizedRescaledField_iff hBm).mpr hsadM,
    by rw [linearizedRescaledField_det, hdetP, mul_zero]⟩

/-- Equilibrium structure along `generalUCB`: `U⁻` is non-hyperbolic (`det = 0`) and `U⁺` is a
planar saddle of `\eqref{V9}` whenever `det B(U⁺) > 0`. -/
theorem generalUCB_equilibria_of_det_pos {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg)
    {B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ}
    (hp : p ∈ generalUCB μw μo μg B) (hBp : 0 < (B p.2.1).det) :
    (linearizedRescaledField μw μo μg B p.2.2 p.1).det = 0 ∧
      IsPlanarSaddle (linearizedRescaledField μw μo μg B p.2.2 p.2.1) := by
  rw [mem_generalUCB_iff] at hp
  have hid := (typeEqui_of_char_id
    (jacDiscr_nonneg_of_mem_satTriangle hμw hμo hμg p.1)
    (jacDiscr_nonneg_of_mem_satTriangle hμw hμo hμg p.2.1)).2.2 hp.2.2.1
  rw [isPlanarSaddleAttractor_iff] at hid
  exact ⟨by rw [linearizedRescaledField_det, hid.1.1, mul_zero],
    (isPlanarSaddle_linearizedRescaledField_iff hBp).mpr hid.2⟩

/-- Equilibrium structure along `generalGUB` for `capillaryB`: an interior left state `U⁻` is a
planar saddle of `\eqref{V9}`, while the boundary right state `U⁺ ∈ ∂Ω` has vanishing
determinant. -/
theorem generalGUB_equilibria_capillaryB {μw μo μg cow cog : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (hcow : 0 < cow) (hcog : 0 < cog)
    {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ}
    (hp : p ∈ generalGUB μw μo μg (capillaryB μw μo μg cow cog))
    (hUm : p.1 ∈ satTriangleInterior) :
    IsPlanarSaddle (linearizedRescaledField μw μo μg (capillaryB μw μo μg cow cog) p.2.2 p.1) ∧
      (linearizedRescaledField μw μo μg (capillaryB μw μo μg cow cog) p.2.2 p.2.1).det = 0 := by
  rw [mem_generalGUB_iff, isAdmissibleUndercompressiveShock_iff] at hp
  have hid := (typeEqui_of_lax_id
    (jacDiscr_nonneg_of_mem_satTriangle hμw hμo hμg p.1)
    (jacDiscr_nonneg_of_mem_satTriangle hμw hμo hμg p.2.1)).2.2.1 hp.1.2.2.1
  exact ⟨(isPlanarSaddle_linearizedRescaledField_iff
      (capillaryB_det_pos_of_mem_satTriangleInterior hμw hμo hμg hcow hcog hUm)).mpr hid.1,
    linearizedRescaledField_det_eq_zero_capillaryB_on_boundary hμw hμo hμg hp.2⟩

end GeneralBoundaries

end Papers.arxiv_2412_04439
