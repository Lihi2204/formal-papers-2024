module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei V. Talalov, "The system of the
   vortex-like structures: the viewpoint on a turbulence modelling", arXiv:2406.01325 (v1),
   https://arxiv.org/abs/2406.01325, DOI: https://doi.org/10.1016/j.chaos.2024.115097. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Closed Vortex Filament Geometry and Linear Impulse Identity

This module formalizes the geometric and kinematical foundations of closed thin vortex filaments
from Section 2 of Sergei V. Talalov, *"The system of the vortex-like structures: the viewpoint
on a turbulence modelling"* (`arXiv:2406.01325v1`):

1. **Dimensional scales** (`R₀`, `t₀`, `ℰ₀`) built from the mass constant `m₀`, fluid density
   `ϱ₀`, and speed of sound `v₀`.
2. **Periodic integer-part kernel** `[x] = ⌊x / (2π)⌋` and its piecewise evaluation on
   `[0, 2π)`.
3. **Closed filament reconstruction** `r(ξ) = q + R ∫₀^{2π} [ξ - η] j(η) dη`, periodicity,
   fundamental-theorem derivative `∂_ξ r(ξ) = R j(ξ)`, and center-of-mass formula.
4. **Local induction equation (LIE)**, its core-flow extension, and the gauge-equivalent
   **continuous Heisenberg spin chain (CHSC)** `∂_τ j = α j × ∂_ξ² j`.
5. **Hydrodynamical linear impulse** `p = (ϱ₀ Γ / 2) ∫₀^{2π} r × ∂_ξ r dξ = ϱ₀ R² Γ f`
   expressed purely in terms of the tangent field `j`.

All statements and proofs use standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

noncomputable section

public section

namespace Papers.arxiv_2406_01325

open MeasureTheory intervalIntegral
open scoped Real Matrix

/-! ### Three-Dimensional Euclidean Space and Cross Product -/

/-- Three-dimensional Euclidean space `E₃ ≃ ℝ³`. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- Cross product on `EuclideanSpace ℝ (Fin 3)` induced from `Fin 3 → ℝ`. -/
def crossVec3 (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)

theorem crossVec3_def (u v : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 u v = WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v) := by
  exact crossVec3.eq_def u v

@[simp]
theorem crossVec3_apply_zero (u v : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 u v 0 = u 1 * v 2 - u 2 * v 1 := by
  simp [crossVec3, cross_apply]

@[simp]
theorem crossVec3_apply_one (u v : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 u v 1 = u 2 * v 0 - u 0 * v 2 := by
  simp [crossVec3, cross_apply]

@[simp]
theorem crossVec3_apply_two (u v : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 u v 2 = u 0 * v 1 - u 1 * v 0 := by
  simp [crossVec3, cross_apply]

@[simp]
theorem crossVec3_self (u : EuclideanSpace ℝ (Fin 3)) : crossVec3 u u = 0 := by
  ext i
  fin_cases i <;> simp <;> ring

@[simp]
theorem crossVec3_anticomm (u v : EuclideanSpace ℝ (Fin 3)) :
    -crossVec3 u v = crossVec3 v u := by
  ext i
  fin_cases i <;> simp <;> ring

@[simp]
theorem crossVec3_zero_left (v : EuclideanSpace ℝ (Fin 3)) : crossVec3 0 v = 0 := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem crossVec3_zero_right (u : EuclideanSpace ℝ (Fin 3)) : crossVec3 u 0 = 0 := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem crossVec3_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 (u₁ + u₂) v = crossVec3 u₁ v + crossVec3 u₂ v := by
  ext i
  fin_cases i <;> simp <;> ring

@[simp]
theorem crossVec3_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 u (v₁ + v₂) = crossVec3 u v₁ + crossVec3 u v₂ := by
  ext i
  fin_cases i <;> simp <;> ring

@[simp]
theorem crossVec3_sub_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 (u₁ - u₂) v = crossVec3 u₁ v - crossVec3 u₂ v := by
  ext i
  fin_cases i <;> simp <;> ring

@[simp]
theorem crossVec3_sub_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 u (v₁ - v₂) = crossVec3 u v₁ - crossVec3 u v₂ := by
  ext i
  fin_cases i <;> simp <;> ring

@[simp]
theorem crossVec3_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 (c • u) v = c • crossVec3 u v := by
  ext i
  fin_cases i <;> simp <;> ring

@[simp]
theorem crossVec3_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 u (c • v) = c • crossVec3 u v := by
  ext i
  fin_cases i <;> simp <;> ring

@[simp]
theorem inner_crossVec3_self_left (u v : EuclideanSpace ℝ (Fin 3)) :
    @inner ℝ _ _ u (crossVec3 u v) = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  simp only [crossVec3_apply_zero, crossVec3_apply_one, crossVec3_apply_two]
  ring

@[simp]
theorem inner_crossVec3_self_right (u v : EuclideanSpace ℝ (Fin 3)) :
    @inner ℝ _ _ v (crossVec3 u v) = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  simp only [crossVec3_apply_zero, crossVec3_apply_one, crossVec3_apply_two]
  ring

/-- Left-multiplication by `u` under `crossVec3` as a continuous `ℝ`-linear map. -/
def crossVec3LeftCLM (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := crossVec3 u
      map_add' := crossVec3_add_right u
      map_smul' := fun c v ↦ crossVec3_smul_right c u v }

@[simp]
theorem crossVec3LeftCLM_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    crossVec3LeftCLM u v = crossVec3 u v := by
  simp [crossVec3LeftCLM]

/-- Right-multiplication by `v` under `crossVec3` as a continuous `ℝ`-linear map. -/
def crossVec3RightCLM (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ crossVec3 u v
      map_add' := fun u₁ u₂ ↦ crossVec3_add_left u₁ u₂ v
      map_smul' := fun c u ↦ crossVec3_smul_left c u v }

@[simp]
theorem crossVec3RightCLM_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    crossVec3RightCLM v u = crossVec3 u v := by
  simp [crossVec3RightCLM]

/-! ### Dimensional Scales (`R₀`, `t₀`, `ℰ₀`) -/

/-- Auxiliary length scale `R₀ = (m₀ / ϱ₀)^{1/3}` constructed from the mass constant `m₀` and
fluid density `ϱ₀`. -/
def scaleRadius (m₀ ϱ₀ : ℝ) : ℝ :=
  (m₀ / ϱ₀) ^ ((1 : ℝ) / 3)

theorem scaleRadius_def (m₀ ϱ₀ : ℝ) :
    scaleRadius m₀ ϱ₀ = (m₀ / ϱ₀) ^ ((1 : ℝ) / 3) := by
  exact scaleRadius.eq_def m₀ ϱ₀

/-- Auxiliary time scale `t₀ = R₀ / v₀` constructed from `R₀` and the speed of sound `v₀`. -/
def scaleTime (m₀ ϱ₀ v₀ : ℝ) : ℝ :=
  scaleRadius m₀ ϱ₀ / v₀

theorem scaleTime_def (m₀ ϱ₀ v₀ : ℝ) :
    scaleTime m₀ ϱ₀ v₀ = scaleRadius m₀ ϱ₀ / v₀ := by
  exact scaleTime.eq_def m₀ ϱ₀ v₀

/-- Auxiliary energy scale `ℰ₀ = m₀ v₀²`. -/
def scaleEnergy (m₀ v₀ : ℝ) : ℝ :=
  m₀ * v₀ ^ 2

theorem scaleEnergy_def (m₀ v₀ : ℝ) :
    scaleEnergy m₀ v₀ = m₀ * v₀ ^ 2 := by
  exact scaleEnergy.eq_def m₀ v₀

theorem scaleRadius_pos {m₀ ϱ₀ : ℝ} (hm : 0 < m₀) (hϱ : 0 < ϱ₀) :
    0 < scaleRadius m₀ ϱ₀ :=
  Real.rpow_pos_of_pos (div_pos hm hϱ) _

theorem scaleRadius_pow_three {m₀ ϱ₀ : ℝ} (h : 0 ≤ m₀ / ϱ₀) :
    scaleRadius m₀ ϱ₀ ^ 3 = m₀ / ϱ₀ := by
  unfold scaleRadius
  rw [← Real.rpow_natCast ((m₀ / ϱ₀) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul h]
  norm_num

theorem scaleEnergy_div_action {m₀ ϱ₀ v₀ : ℝ} (hm : 0 < m₀) (hϱ : 0 < ϱ₀) (hv : 0 < v₀) :
    scaleEnergy m₀ v₀ / (m₀ * scaleRadius m₀ ϱ₀ * v₀) = 1 / scaleTime m₀ ϱ₀ v₀ := by
  have hR : scaleRadius m₀ ϱ₀ ≠ 0 := (scaleRadius_pos hm hϱ).ne'
  have hm' : m₀ ≠ 0 := hm.ne'
  have hv' : v₀ ≠ 0 := hv.ne'
  simp only [scaleEnergy_def, scaleTime_def]
  field_simp [hm', hR, hv']

/-! ### Periodic Integer-Part Kernel -/

/-- Periodic integer-part kernel `[x] = ⌊x / (2π)⌋` governing the closed filament reconstruction. -/
def floorPartTwoPi (x : ℝ) : ℤ :=
  ⌊x / (2 * Real.pi)⌋

theorem floorPartTwoPi_def (x : ℝ) :
    floorPartTwoPi x = ⌊x / (2 * Real.pi)⌋ := by
  exact floorPartTwoPi.eq_def x

@[simp]
theorem floorPartTwoPi_zero : floorPartTwoPi 0 = 0 := by
  simp [floorPartTwoPi]

@[simp]
theorem floorPartTwoPi_add_two_pi (x : ℝ) :
    floorPartTwoPi (x + 2 * Real.pi) = floorPartTwoPi x + 1 := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  simp only [floorPartTwoPi, add_div, div_self hpi]
  exact Int.floor_add_one (x / (2 * Real.pi))

@[simp]
theorem floorPartTwoPi_sub_two_pi (x : ℝ) :
    floorPartTwoPi (x - 2 * Real.pi) = floorPartTwoPi x - 1 := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  simp only [floorPartTwoPi, sub_div, div_self hpi]
  exact Int.floor_sub_one (x / (2 * Real.pi))

theorem floorPartTwoPi_sub_eq_zero {ξ η : ℝ} (hξ : ξ < 2 * Real.pi) (hη : 0 ≤ η) (h : η ≤ ξ) :
    floorPartTwoPi (ξ - η) = 0 := by
  rw [floorPartTwoPi, Int.floor_eq_zero_iff]
  refine ⟨div_nonneg (sub_nonneg.mpr h) Real.two_pi_pos.le, ?_⟩
  rw [div_lt_one Real.two_pi_pos]
  linarith

theorem floorPartTwoPi_sub_eq_neg_one {ξ η : ℝ} (hξ : 0 ≤ ξ) (hη : η < 2 * Real.pi) (h : ξ < η) :
    floorPartTwoPi (ξ - η) = -1 := by
  rw [floorPartTwoPi, Int.floor_eq_iff]
  norm_num
  refine ⟨?_, div_neg_of_neg_of_pos (sub_neg.mpr h) Real.two_pi_pos⟩
  rw [le_div_iff₀ Real.two_pi_pos]
  linarith

/-! ### Closed Vortex Filament Reconstruction -/

/-- Reconstruction of a closed vortex filament `r(ξ)` of radius `R = S / (2π)` and reference
position `q` from its tangent field `j : ℝ → Vec3`. -/
def reconstructFilament (q : EuclideanSpace ℝ (Fin 3)) (R : ℝ)
    (j : ℝ → EuclideanSpace ℝ (Fin 3)) (ξ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  q + R • ∫ η in (0 : ℝ)..(2 * Real.pi), (floorPartTwoPi (ξ - η) : ℝ) • j η

theorem reconstructFilament_def (q : EuclideanSpace ℝ (Fin 3)) (R : ℝ)
    (j : ℝ → EuclideanSpace ℝ (Fin 3)) (ξ : ℝ) :
    reconstructFilament q R j ξ =
      q + R • ∫ η in (0 : ℝ)..(2 * Real.pi), (floorPartTwoPi (ξ - η) : ℝ) • j η := by
  exact reconstructFilament.eq_def q R j ξ

private theorem intervalIntegrable_floorPartTwoPi_smul {j : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hj : IntervalIntegrable j volume 0 (2 * Real.pi)) (ξ : ℝ) :
    IntervalIntegrable (fun η ↦ (floorPartTwoPi (ξ - η) : ℝ) • j η) volume 0 (2 * Real.pi) := by
  have hmono : Antitone (fun η ↦ (floorPartTwoPi (ξ - η) : ℝ)) := by
    intro a b hab
    exact Int.cast_le.mpr (Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_left hab ξ)
      Real.two_pi_pos.le))
  have hmeas : AEStronglyMeasurable (fun η ↦ (floorPartTwoPi (ξ - η) : ℝ))
      (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    hmono.measurable.aestronglyMeasurable
  let C : ℝ := |(floorPartTwoPi ξ : ℝ)| + |(floorPartTwoPi (ξ - 2 * Real.pi) : ℝ)|
  have hbdd : ∀ᵐ η ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))),
      ‖(floorPartTwoPi (ξ - η) : ℝ)‖ ≤ C := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun η hη ↦ ?_
    have hhi : (floorPartTwoPi (ξ - η) : ℝ) ≤ (floorPartTwoPi ξ : ℝ) := by
      simpa using hmono hη.1.le
    have hlo : (floorPartTwoPi (ξ - 2 * Real.pi) : ℝ) ≤ (floorPartTwoPi (ξ - η) : ℝ) :=
      hmono hη.2
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, le_trans hhi (le_add_of_le_of_nonneg (le_abs_self _) (abs_nonneg _))⟩
    have h1 : -C ≤ (floorPartTwoPi (ξ - 2 * Real.pi) : ℝ) := by
      dsimp only [C]
      linarith [neg_abs_le (floorPartTwoPi (ξ - 2 * Real.pi) : ℝ),
        abs_nonneg (floorPartTwoPi ξ : ℝ)]
    exact le_trans h1 hlo
  refine ⟨hj.1.bdd_smul C hmeas hbdd, ?_⟩
  rw [Set.Ioc_eq_empty_of_le Real.two_pi_pos.le]
  exact integrableOn_empty

/-- Periodicity `r(ξ + 2π) = r(ξ)` when the tangent field `j` has zero mean over `[0, 2π]`. -/
theorem reconstructFilament_periodic {q : EuclideanSpace ℝ (Fin 3)} {R : ℝ}
    {j : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hj : IntervalIntegrable j volume 0 (2 * Real.pi))
    (h0 : ∫ η in (0 : ℝ)..(2 * Real.pi), j η = 0) (ξ : ℝ) :
    reconstructFilament q R j (ξ + 2 * Real.pi) = reconstructFilament q R j ξ := by
  simp only [reconstructFilament]
  congr 2
  have hcongr : ∀ η,
      (floorPartTwoPi (ξ + 2 * Real.pi - η) : ℝ) • j η =
        (floorPartTwoPi (ξ - η) : ℝ) • j η + j η := by
    intro η
    have hsub : ξ + 2 * Real.pi - η = (ξ - η) + 2 * Real.pi := by ring
    rw [hsub, floorPartTwoPi_add_two_pi, Int.cast_add, Int.cast_one, add_smul, one_smul]
  simp_rw [hcongr]
  rw [integral_add (intervalIntegrable_floorPartTwoPi_smul hj ξ) hj, h0, add_zero]

private theorem integral_floorPartTwoPi_Ioo {j : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hj : IntervalIntegrable j volume 0 (2 * Real.pi))
    (h0 : ∫ η in (0 : ℝ)..(2 * Real.pi), j η = 0)
    {ξ : ℝ} (hξ : ξ ∈ Set.Ioo 0 (2 * Real.pi)) :
    (∫ η in (0 : ℝ)..(2 * Real.pi), (floorPartTwoPi (ξ - η) : ℝ) • j η) =
      ∫ η in (0 : ℝ)..ξ, j η := by
  have hint_ker := intervalIntegrable_floorPartTwoPi_smul hj ξ
  have hmem : ξ ∈ Set.uIcc 0 (2 * Real.pi) := by
    rw [Set.uIcc_of_le Real.two_pi_pos.le]
    exact ⟨hξ.1.le, hξ.2.le⟩
  have hsplit_ker := integral_add_adjacent_intervals
    (hint_ker.mono_set (Set.uIcc_subset_uIcc_left hmem))
    (hint_ker.mono_set (Set.uIcc_subset_uIcc_right hmem))
  have hleft : ∫ η in (0 : ℝ)..ξ, (floorPartTwoPi (ξ - η) : ℝ) • j η = 0 := by
    have hcongr : (∫ η in (0 : ℝ)..ξ, (floorPartTwoPi (ξ - η) : ℝ) • j η) =
        ∫ _ in (0 : ℝ)..ξ, (0 : Vec3) := by
      apply intervalIntegral.integral_congr_ae
      refine Filter.Eventually.of_forall fun η hη ↦ ?_
      rw [Set.uIoc_of_le hξ.1.le] at hη
      simp [floorPartTwoPi_sub_eq_zero hξ.2 hη.1.le hη.2]
    rw [hcongr, intervalIntegral.integral_zero]
  have hright :
      (∫ η in ξ..(2 * Real.pi), (floorPartTwoPi (ξ - η) : ℝ) • j η) =
        - ∫ η in ξ..(2 * Real.pi), j η := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ η ∂volume, η ≠ 2 * Real.pi := by
      simp [ae_iff]
    filter_upwards [hne] with η hη_ne hη
    rw [Set.uIoc_of_le hξ.2.le] at hη
    have hη_lt : η < 2 * Real.pi := lt_of_le_of_ne hη.2 hη_ne
    simp [floorPartTwoPi_sub_eq_neg_one hξ.1.le hη_lt hη.1]
  have hsplit_j := integral_add_adjacent_intervals
    (hj.mono_set (Set.uIcc_subset_uIcc_left hmem))
    (hj.mono_set (Set.uIcc_subset_uIcc_right hmem))
  rw [h0] at hsplit_j
  rw [← hsplit_ker, hleft, hright, zero_add]
  calc
    -∫ η in ξ..(2 * Real.pi), j η =
        -((∫ η in (0 : ℝ)..ξ, j η) + ∫ η in ξ..(2 * Real.pi), j η) +
          ∫ η in (0 : ℝ)..ξ, j η := by
      abel
    _ = ∫ η in (0 : ℝ)..ξ, j η := by
      rw [hsplit_j, neg_zero, zero_add]

/-- On the open period `(0, 2π)`, the periodic kernel simplifies `r(ξ)` to the cumulative
integral `q + R ∫₀^ξ j(η) dη` whenever `∫₀^{2π} j(η) dη = 0`. -/
theorem reconstructFilament_eq_integral_on_Ioo {q : EuclideanSpace ℝ (Fin 3)} {R : ℝ}
    {j : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hj : IntervalIntegrable j volume 0 (2 * Real.pi))
    (h0 : ∫ η in (0 : ℝ)..(2 * Real.pi), j η = 0)
    {ξ : ℝ} (hξ : ξ ∈ Set.Ioo 0 (2 * Real.pi)) :
    reconstructFilament q R j ξ = q + R • ∫ η in (0 : ℝ)..ξ, j η := by
  rw [reconstructFilament_def, integral_floorPartTwoPi_Ioo hj h0 hξ]

private theorem hasDerivAt_integral_of_continuousOn {j : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hj : ContinuousOn j (Set.Icc 0 (2 * Real.pi)))
    {ξ : ℝ} (hξ : ξ ∈ Set.Ioo 0 (2 * Real.pi)) :
    HasDerivAt (fun ξ' ↦ ∫ η in (0 : ℝ)..ξ', j η) (j ξ) ξ := by
  have hj_int : IntervalIntegrable j volume 0 (2 * Real.pi) :=
    hj.intervalIntegrable_of_Icc Real.two_pi_pos.le
  have hmem : ξ ∈ Set.uIcc 0 (2 * Real.pi) := by
    rw [Set.uIcc_of_le Real.two_pi_pos.le]
    exact ⟨hξ.1.le, hξ.2.le⟩
  have hcontAt : ContinuousAt j ξ :=
    hj.continuousAt (Icc_mem_nhds hξ.1 hξ.2)
  have hmeas : StronglyMeasurableAtFilter j (nhds ξ) volume :=
    ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
      (fun y hy ↦ hj.continuousAt (Icc_mem_nhds hy.1 hy.2)) ξ hξ
  exact integral_hasDerivAt_right (hj_int.mono_set (Set.uIcc_subset_uIcc_left hmem))
    hmeas hcontAt

/-- Differentiability of the reconstructed closed filament on `(0, 2π)` with derivative
`∂_ξ r(ξ) = R • j(ξ)`. -/
theorem hasDerivAt_reconstructFilament {q : EuclideanSpace ℝ (Fin 3)} {R : ℝ}
    {j : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hj : ContinuousOn j (Set.Icc 0 (2 * Real.pi)))
    (h0 : ∫ η in (0 : ℝ)..(2 * Real.pi), j η = 0)
    {ξ : ℝ} (hξ : ξ ∈ Set.Ioo 0 (2 * Real.pi)) :
    HasDerivAt (reconstructFilament q R j) (R • j ξ) ξ := by
  have hj_int : IntervalIntegrable j volume 0 (2 * Real.pi) :=
    hj.intervalIntegrable_of_Icc Real.two_pi_pos.le
  have hev : reconstructFilament q R j =ᶠ[nhds ξ] fun ξ' ↦ q + R • ∫ η in (0 : ℝ)..ξ', j η := by
    refine Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hξ) fun ξ' hξ' ↦ ?_
    exact reconstructFilament_eq_integral_on_Ioo hj_int h0 hξ'
  have hd : HasDerivAt (fun ξ' ↦ q + R • ∫ η in (0 : ℝ)..ξ', j η) (R • j ξ) ξ :=
    ((hasDerivAt_integral_of_continuousOn hj hξ).const_smul R).const_add q
  exact hd.congr_of_eventuallyEq hev

/-- Derivative identity `deriv (reconstructFilament q R j) ξ = R • j ξ` for `ξ ∈ (0, 2π)`. -/
theorem deriv_reconstructFilament {q : EuclideanSpace ℝ (Fin 3)} {R : ℝ}
    {j : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hj : ContinuousOn j (Set.Icc 0 (2 * Real.pi)))
    (h0 : ∫ η in (0 : ℝ)..(2 * Real.pi), j η = 0)
    {ξ : ℝ} (hξ : ξ ∈ Set.Ioo 0 (2 * Real.pi)) :
    deriv (reconstructFilament q R j) ξ = R • j ξ :=
  (hasDerivAt_reconstructFilament hj h0 hξ).deriv

private theorem continuousOn_primitive_zero {j : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hj : ContinuousOn j (Set.Icc 0 (2 * Real.pi))) :
    ContinuousOn (fun ξ ↦ ∫ η in (0 : ℝ)..ξ, j η) (Set.Icc 0 (2 * Real.pi)) := by
  have h := continuousOn_primitive_interval (μ := volume) (a := 0) (b := 2 * Real.pi)
    (by rw [Set.uIcc_of_le Real.two_pi_pos.le]; exact hj.integrableOn_Icc)
  rwa [Set.uIcc_of_le Real.two_pi_pos.le] at h

/-- Center-of-mass formula `(2π)⁻¹ ∫₀^{2π} r(ξ) dξ = q - (R / (2π)) ∫₀^{2π} η j(η) dη`. -/
theorem reconstructFilament_average {q : EuclideanSpace ℝ (Fin 3)} {R : ℝ}
    {j : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hj : ContinuousOn j (Set.Icc 0 (2 * Real.pi)))
    (h0 : ∫ η in (0 : ℝ)..(2 * Real.pi), j η = 0) :
    (2 * Real.pi)⁻¹ • ∫ ξ in (0 : ℝ)..(2 * Real.pi), reconstructFilament q R j ξ =
      q - (R / (2 * Real.pi)) • ∫ η in (0 : ℝ)..(2 * Real.pi), η • j η := by
  have hj_int : IntervalIntegrable j volume 0 (2 * Real.pi) :=
    hj.intervalIntegrable_of_Icc Real.two_pi_pos.le
  let F : ℝ → Vec3 := fun ξ ↦ ∫ η in (0 : ℝ)..ξ, j η
  have hF_cont : ContinuousOn F (Set.Icc 0 (2 * Real.pi)) :=
    continuousOn_primitive_zero hj
  have hF_int : IntervalIntegrable F volume 0 (2 * Real.pi) :=
    hF_cont.intervalIntegrable_of_Icc Real.two_pi_pos.le
  have hxj_cont : ContinuousOn (fun ξ ↦ ξ • j ξ) (Set.Icc 0 (2 * Real.pi)) :=
    continuous_id.continuousOn.smul hj
  have hxj_int : IntervalIntegrable (fun ξ ↦ ξ • j ξ) volume 0 (2 * Real.pi) :=
    hxj_cont.intervalIntegrable_of_Icc Real.two_pi_pos.le
  have hibp :
      (∫ ξ in (0 : ℝ)..(2 * Real.pi), (F ξ + ξ • j ξ)) =
        (2 * Real.pi) • F (2 * Real.pi) - (0 : ℝ) • F 0 := by
    refine integral_eq_sub_of_hasDerivAt_of_le Real.two_pi_pos.le
      (continuous_id.continuousOn.smul hF_cont) ?_ (hF_int.add hxj_int)
    intro ξ hξ
    have hd := (hasDerivAt_id ξ).smul (hasDerivAt_integral_of_continuousOn hj hξ)
    have hmul : id ξ • j ξ + (1 : ℝ) • ∫ η in (0 : ℝ)..ξ, j η = F ξ + ξ • j ξ := by
      simp only [id_eq, one_smul, F]
      exact add_comm _ _
    rwa [hmul] at hd
  have hF_sum : (∫ ξ in (0 : ℝ)..(2 * Real.pi), F ξ) =
      - ∫ ξ in (0 : ℝ)..(2 * Real.pi), ξ • j ξ := by
    have hF_end : F (2 * Real.pi) = 0 := h0
    rw [integral_add hF_int hxj_int, hF_end, smul_zero, zero_smul, sub_zero] at hibp
    exact eq_neg_of_add_eq_zero_left hibp
  have hr_int :
      (∫ ξ in (0 : ℝ)..(2 * Real.pi), reconstructFilament q R j ξ) =
        (2 * Real.pi) • q - R • ∫ η in (0 : ℝ)..(2 * Real.pi), η • j η := by
    have hcongr :
        (∫ ξ in (0 : ℝ)..(2 * Real.pi), reconstructFilament q R j ξ) =
          ∫ ξ in (0 : ℝ)..(2 * Real.pi), (q + R • F ξ) := by
      apply intervalIntegral.integral_congr_ae
      have hne0 : ∀ᵐ ξ ∂volume, ξ ≠ (0 : ℝ) := by simp [ae_iff]
      have hne2 : ∀ᵐ ξ ∂volume, ξ ≠ 2 * Real.pi := by simp [ae_iff]
      filter_upwards [hne0, hne2] with ξ h0' h2' hξ
      rw [Set.uIoc_of_le Real.two_pi_pos.le] at hξ
      have hξ_ioo : ξ ∈ Set.Ioo 0 (2 * Real.pi) :=
        ⟨lt_of_le_of_ne hξ.1.le (Ne.symm h0'), lt_of_le_of_ne hξ.2 h2'⟩
      exact reconstructFilament_eq_integral_on_Ioo hj_int h0 hξ_ioo
    have hRF_int : IntervalIntegrable (fun ξ ↦ R • F ξ) volume 0 (2 * Real.pi) :=
      ((continuousOn_const (c := R)).smul hF_cont).intervalIntegrable_of_Icc Real.two_pi_pos.le
    rw [hcongr,
      intervalIntegral.integral_add intervalIntegrable_const hRF_int,
      intervalIntegral.integral_const, sub_zero, intervalIntegral.integral_smul, hF_sum,
      smul_neg, ← sub_eq_add_neg]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  rw [hr_int, smul_sub, smul_smul, inv_mul_cancel₀ hpi, one_smul, smul_smul, inv_mul_eq_div]

/-! ### Local Induction Equation (LIE), Core-Flow Extension, and CHSC -/

/-- Local induction equation (LIE) `∂_{t*} r = A (∂_s r × ∂_s² r)`. -/
def SolvesLIE (A : ℝ) (r : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ t s : ℝ,
    DifferentiableAt ℝ (fun t' ↦ r t' s) t ∧
    DifferentiableAt ℝ (fun s' ↦ r t s') s ∧
    DifferentiableAt ℝ (deriv (fun s' ↦ r t s')) s ∧
    deriv (fun t' ↦ r t' s) t =
      A • crossVec3 (deriv (fun s' ↦ r t s') s) (iteratedDeriv 2 (fun s' ↦ r t s') s)

theorem solvesLIE_def (A : ℝ) (r : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) :
    SolvesLIE A r =
      (∀ t s : ℝ,
        DifferentiableAt ℝ (fun t' ↦ r t' s) t ∧
        DifferentiableAt ℝ (fun s' ↦ r t s') s ∧
        DifferentiableAt ℝ (deriv (fun s' ↦ r t s')) s ∧
        deriv (fun t' ↦ r t' s) t =
          A • crossVec3 (deriv (fun s' ↦ r t s') s) (iteratedDeriv 2 (fun s' ↦ r t s') s)) := by
  exact SolvesLIE.eq_def A r

/-- Extended local induction equation with axial core flow (`B ≠ 0`):
`∂_{t*} r = A (∂_s r × ∂_s² r) + B (∂_s³ r + (3/2) ‖∂_s² r‖² ∂_s r)`. -/
def SolvesExtendedLIE (A B : ℝ) (r : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ t s : ℝ,
    DifferentiableAt ℝ (fun t' ↦ r t' s) t ∧
    DifferentiableAt ℝ (fun s' ↦ r t s') s ∧
    DifferentiableAt ℝ (deriv (fun s' ↦ r t s')) s ∧
    DifferentiableAt ℝ (iteratedDeriv 2 (fun s' ↦ r t s')) s ∧
    deriv (fun t' ↦ r t' s) t =
      A • crossVec3 (deriv (fun s' ↦ r t s') s) (iteratedDeriv 2 (fun s' ↦ r t s') s) +
        B • (iteratedDeriv 3 (fun s' ↦ r t s') s +
          ((3 / 2 : ℝ) * ‖iteratedDeriv 2 (fun s' ↦ r t s') s‖ ^ 2) •
            deriv (fun s' ↦ r t s') s)

theorem solvesExtendedLIE_def (A B : ℝ) (r : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) :
    SolvesExtendedLIE A B r =
      (∀ t s : ℝ,
        DifferentiableAt ℝ (fun t' ↦ r t' s) t ∧
        DifferentiableAt ℝ (fun s' ↦ r t s') s ∧
        DifferentiableAt ℝ (deriv (fun s' ↦ r t s')) s ∧
        DifferentiableAt ℝ (iteratedDeriv 2 (fun s' ↦ r t s')) s ∧
        deriv (fun t' ↦ r t' s) t =
          A • crossVec3 (deriv (fun s' ↦ r t s') s) (iteratedDeriv 2 (fun s' ↦ r t s') s) +
            B • (iteratedDeriv 3 (fun s' ↦ r t s') s +
              ((3 / 2 : ℝ) * ‖iteratedDeriv 2 (fun s' ↦ r t s') s‖ ^ 2) •
                deriv (fun s' ↦ r t s') s)) := by
  exact SolvesExtendedLIE.eq_def A B r

/-- Continuous Heisenberg spin chain (CHSC) equation `∂_τ j = α (j × ∂_ξ² j)`. -/
def SolvesCHSC (α : ℝ) (j : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ τ ξ : ℝ,
    DifferentiableAt ℝ (fun τ' ↦ j τ' ξ) τ ∧
    DifferentiableAt ℝ (fun ξ' ↦ j τ ξ') ξ ∧
    DifferentiableAt ℝ (deriv (fun ξ' ↦ j τ ξ')) ξ ∧
    deriv (fun τ' ↦ j τ' ξ) τ =
      α • crossVec3 (j τ ξ) (iteratedDeriv 2 (fun ξ' ↦ j τ ξ') ξ)

theorem solvesCHSC_def (α : ℝ) (j : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) :
    SolvesCHSC α j =
      (∀ τ ξ : ℝ,
        DifferentiableAt ℝ (fun τ' ↦ j τ' ξ) τ ∧
        DifferentiableAt ℝ (fun ξ' ↦ j τ ξ') ξ ∧
        DifferentiableAt ℝ (deriv (fun ξ' ↦ j τ ξ')) ξ ∧
        deriv (fun τ' ↦ j τ' ξ) τ =
          α • crossVec3 (j τ ξ) (iteratedDeriv 2 (fun ξ' ↦ j τ ξ') ξ)) := by
  exact SolvesCHSC.eq_def α j

private theorem vec3_eq_sum_single (w : Vec3) :
    w =
      (WithLp.ofLp w 0) • EuclideanSpace.single 0 1 +
        (WithLp.ofLp w 1) • EuclideanSpace.single 1 1 +
        (WithLp.ofLp w 2) • EuclideanSpace.single 2 1 := by
  ext i
  fin_cases i <;> simp

private theorem hasDerivAt_fst_uncurry {g : ℝ → ℝ → Vec3}
    (hg : Differentiable ℝ (Function.uncurry g)) (t s : ℝ) :
    HasDerivAt (fun t' ↦ g t' s) (fderiv ℝ (Function.uncurry g) (t, s) (1, 0)) t := by
  have hpair : HasDerivAt (fun t' : ℝ ↦ (t', s)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t s)
  exact (hg (t, s)).hasFDerivAt.comp_hasDerivAt t hpair

private theorem hasDerivAt_snd_uncurry {g : ℝ → ℝ → Vec3}
    (hg : Differentiable ℝ (Function.uncurry g)) (t s : ℝ) :
    HasDerivAt (fun s' ↦ g t s') (fderiv ℝ (Function.uncurry g) (t, s) (0, 1)) s := by
  have hpair : HasDerivAt (fun s' : ℝ ↦ (t, s')) (0, 1) s :=
    (hasDerivAt_const s t).prodMk (hasDerivAt_id s)
  exact (hg (t, s)).hasFDerivAt.comp_hasDerivAt s hpair

private theorem hasDerivAt_crossVec3 {u v : ℝ → Vec3} {u' v' : Vec3} {x : ℝ}
    (hu : HasDerivAt u u' x) (hv : HasDerivAt v v' x) :
    HasDerivAt (fun y ↦ crossVec3 (u y) (v y)) (crossVec3 u' (v x) + crossVec3 (u x) v') x := by
  have hu_i : ∀ k : Fin 3, HasDerivAt (fun y ↦ (WithLp.ofLp (u y)) k) ((WithLp.ofLp u') k) x :=
    fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k).hasFDerivAt.comp_hasDerivAt x hu
  have hv_i : ∀ k : Fin 3, HasDerivAt (fun y ↦ (WithLp.ofLp (v y)) k) ((WithLp.ofLp v') k) x :=
    fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k).hasFDerivAt.comp_hasDerivAt x hv
  have h0 := (((hu_i 1).mul (hv_i 2)).sub ((hu_i 2).mul (hv_i 1))).smul_const
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have h1 := (((hu_i 2).mul (hv_i 0)).sub ((hu_i 0).mul (hv_i 2))).smul_const
    (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  have h2 := (((hu_i 0).mul (hv_i 1)).sub ((hu_i 1).mul (hv_i 0))).smul_const
    (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  have hsum := (h0.add h1).add h2
  have hval :
      (((WithLp.ofLp u' 1 * WithLp.ofLp (v x) 2 + WithLp.ofLp (u x) 1 * WithLp.ofLp v' 2 -
          (WithLp.ofLp u' 2 * WithLp.ofLp (v x) 1 + WithLp.ofLp (u x) 2 * WithLp.ofLp v' 1)) •
          EuclideanSpace.single 0 1) +
        ((WithLp.ofLp u' 2 * WithLp.ofLp (v x) 0 + WithLp.ofLp (u x) 2 * WithLp.ofLp v' 0 -
          (WithLp.ofLp u' 0 * WithLp.ofLp (v x) 2 + WithLp.ofLp (u x) 0 * WithLp.ofLp v' 2)) •
          EuclideanSpace.single 1 1)) +
        ((WithLp.ofLp u' 0 * WithLp.ofLp (v x) 1 + WithLp.ofLp (u x) 0 * WithLp.ofLp v' 1 -
          (WithLp.ofLp u' 1 * WithLp.ofLp (v x) 0 + WithLp.ofLp (u x) 1 * WithLp.ofLp v' 0)) •
          EuclideanSpace.single 2 1) =
        crossVec3 u' (v x) + crossVec3 (u x) v' := by
    ext i
    fin_cases i <;> simp <;> ring
  rw [hval] at hsum
  exact hsum.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ vec3_eq_sum_single (crossVec3 (u y) (v y)))

private theorem hasDerivAt_scale_arg {f : ℝ → Vec3} {f' : Vec3} {c x : ℝ}
    (hf : HasDerivAt f f' (c * x)) :
    HasDerivAt (fun y ↦ f (c * y)) (c • f') x := by
  have hmul : HasDerivAt (fun y ↦ c * y) c x := by
    simpa using (hasDerivAt_id x).const_mul c
  exact hf.scomp x hmul

/-- Gauge equivalence between LIE and the continuous Heisenberg spin chain: if `r` is a `C³`
solution of `SolvesLIE A r` and `R ≠ 0`, then the rescaled tangent field
`j(τ, ξ) = R⁻¹ ∂_ξ (r(R² τ, R ξ))` solves `SolvesCHSC A j`. -/
theorem lie_implies_chsc {A R : ℝ} {r : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hr : ContDiff ℝ 3 (Function.uncurry r)) (hR : R ≠ 0) (hlie : SolvesLIE A r) :
    let r_scaled : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun τ ξ ↦ r (R ^ 2 * τ) (R * ξ)
    let j : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun τ ξ ↦ R⁻¹ • deriv (r_scaled τ) ξ
    SolvesCHSC A j := by
  dsimp only
  let rt : ℝ → ℝ → Vec3 := fun t s ↦ deriv (fun t' ↦ r t' s) t
  let rs : ℝ → ℝ → Vec3 := fun t s ↦ deriv (fun s' ↦ r t s') s
  let rss : ℝ → ℝ → Vec3 := fun t s ↦ iteratedDeriv 2 (fun s' ↦ r t s') s
  let rsss : ℝ → ℝ → Vec3 := fun t s ↦ iteratedDeriv 3 (fun s' ↦ r t s') s
  have hr_diff : Differentiable ℝ (Function.uncurry r) :=
    hr.differentiable (by norm_num)
  have hrt_eq : Function.uncurry rt = fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry r) p (1, 0) := by
    funext ⟨t, s⟩
    exact (hasDerivAt_fst_uncurry hr_diff t s).deriv
  have hrs_eq : Function.uncurry rs = fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry r) p (0, 1) := by
    funext ⟨t, s⟩
    exact (hasDerivAt_snd_uncurry hr_diff t s).deriv
  have hrs_cd : ContDiff ℝ 2 (Function.uncurry rs) := by
    rw [hrs_eq]
    exact (hr.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hrs_diff : Differentiable ℝ (Function.uncurry rs) :=
    hrs_cd.differentiable (by norm_num)
  have hrss_eq : ∀ t s, rss t s = deriv (fun s' ↦ rs t s') s := by
    intro t s
    simp only [rss, rs, iteratedDeriv_succ, iteratedDeriv_zero]
  have hrss_eq_fderiv :
      Function.uncurry rss = fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry rs) p (0, 1) := by
    funext ⟨t, s⟩
    rw [Function.uncurry_apply_pair, hrss_eq]
    exact (hasDerivAt_snd_uncurry hrs_diff t s).deriv
  have hrss_cd : ContDiff ℝ 1 (Function.uncurry rss) := by
    rw [hrss_eq_fderiv]
    exact (hrs_cd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hrss_diff : Differentiable ℝ (Function.uncurry rss) :=
    hrss_cd.differentiable (by norm_num)
  have hrsss_eq : ∀ t s, rsss t s = deriv (fun s' ↦ rss t s') s := by
    intro t s
    simp only [rsss, rss, iteratedDeriv_succ]
  have hj_eq : ∀ τ ξ, R⁻¹ • deriv (fun ξ' ↦ r (R ^ 2 * τ) (R * ξ')) ξ = rs (R ^ 2 * τ) (R * ξ) := by
    intro τ ξ
    have hd : HasDerivAt (fun ξ' ↦ r (R ^ 2 * τ) (R * ξ'))
        (R • rs (R ^ 2 * τ) (R * ξ)) ξ := by
      have h1 := hasDerivAt_snd_uncurry hr_diff (R ^ 2 * τ) (R * ξ)
      rw [← (hasDerivAt_snd_uncurry hr_diff (R ^ 2 * τ) (R * ξ)).deriv] at h1
      exact hasDerivAt_scale_arg h1
    rw [hd.deriv, smul_smul, inv_mul_cancel₀ hR, one_smul]
  have hclairaut : ∀ t s,
      deriv (fun t' ↦ rs t' s) t = deriv (fun s' ↦ rt t s') s := by
    intro t s
    have hrt_cd : ContDiff ℝ 2 (Function.uncurry rt) := by
      rw [hrt_eq]
      exact (hr.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
    have h1 := (hasDerivAt_fst_uncurry hrs_diff t s).deriv
    have h2 := (hasDerivAt_snd_uncurry (hrt_cd.differentiable (by norm_num)) t s).deriv
    rw [h1, h2]
    have hfd2 : HasFDerivAt (fderiv ℝ (Function.uncurry r))
        (fderiv ℝ (fderiv ℝ (Function.uncurry r)) (t, s)) (t, s) :=
      ((hr.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num) (t, s)).hasFDerivAt
    have hfd_rs : fderiv ℝ (Function.uncurry rs) (t, s) =
        (fderiv ℝ (fderiv ℝ (Function.uncurry r)) (t, s)).flip (0, 1) := by
      rw [hrs_eq]
      simpa using (hfd2.clm_apply (hasFDerivAt_const (0, 1) (t, s))).fderiv
    have hfd_rt : fderiv ℝ (Function.uncurry rt) (t, s) =
        (fderiv ℝ (fderiv ℝ (Function.uncurry r)) (t, s)).flip (1, 0) := by
      rw [hrt_eq]
      simpa using (hfd2.clm_apply (hasFDerivAt_const (1, 0) (t, s))).fderiv
    rw [hfd_rs, hfd_rt, ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply]
    exact (hr.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, 1)
  have hlie_diff : ∀ t s,
      deriv (fun s' ↦ rt t s') s = A • crossVec3 (rs t s) (rsss t s) := by
    intro t s
    have hfun : (fun s' ↦ rt t s') = fun s' ↦ A • crossVec3 (rs t s') (rss t s') := by
      funext s'
      exact (hlie t s').2.2.2
    have hd_rs : HasDerivAt (fun s' ↦ rs t s') (rss t s) s := by
      have h := hasDerivAt_snd_uncurry hrs_diff t s
      rwa [← h.deriv, ← hrss_eq] at h
    have hd_rss : HasDerivAt (fun s' ↦ rss t s') (rsss t s) s := by
      have h := hasDerivAt_snd_uncurry hrss_diff t s
      rwa [← h.deriv, ← hrsss_eq] at h
    have hd_rhs : HasDerivAt (fun s' ↦ A • crossVec3 (rs t s') (rss t s'))
        (A • (crossVec3 (rss t s) (rss t s) + crossVec3 (rs t s) (rsss t s))) s :=
      (hasDerivAt_crossVec3 hd_rs hd_rss).const_smul A
    rw [hfun, hd_rhs.deriv, crossVec3_self, zero_add]
  intro τ ξ
  have hj_fun_t : (fun τ' ↦ R⁻¹ • deriv (fun ξ' ↦ r (R ^ 2 * τ') (R * ξ')) ξ) =
      fun τ' ↦ rs (R ^ 2 * τ') (R * ξ) := by
    funext τ'
    exact hj_eq τ' ξ
  have hj_fun_s : (fun ξ' ↦ R⁻¹ • deriv (fun ξ'' ↦ r (R ^ 2 * τ) (R * ξ'')) ξ') =
      fun ξ' ↦ rs (R ^ 2 * τ) (R * ξ') := by
    funext ξ'
    exact hj_eq τ ξ'
  have hj_diff_t : DifferentiableAt ℝ
      (fun τ' ↦ R⁻¹ • deriv (fun ξ' ↦ r (R ^ 2 * τ') (R * ξ')) ξ) τ := by
    rw [hj_fun_t]
    have hd := hasDerivAt_fst_uncurry hrs_diff (R ^ 2 * τ) (R * ξ)
    rw [← hd.deriv] at hd
    exact (hasDerivAt_scale_arg hd).differentiableAt
  have hd1 : deriv (fun ξ' ↦ rs (R ^ 2 * τ) (R * ξ')) =
      fun ξ' ↦ R • rss (R ^ 2 * τ) (R * ξ') := by
    funext ξ'
    have h := hasDerivAt_snd_uncurry hrs_diff (R ^ 2 * τ) (R * ξ')
    rw [← h.deriv, ← hrss_eq] at h
    exact (hasDerivAt_scale_arg h).deriv
  have hj_diff_s : DifferentiableAt ℝ
      (fun ξ' ↦ R⁻¹ • deriv (fun ξ'' ↦ r (R ^ 2 * τ) (R * ξ'')) ξ') ξ := by
    rw [hj_fun_s]
    have h := hasDerivAt_snd_uncurry hrs_diff (R ^ 2 * τ) (R * ξ)
    rw [← h.deriv, ← hrss_eq] at h
    exact (hasDerivAt_scale_arg h).differentiableAt
  have hj_diff_ss : DifferentiableAt ℝ
      (deriv (fun ξ' ↦ R⁻¹ • deriv (fun ξ'' ↦ r (R ^ 2 * τ) (R * ξ'')) ξ')) ξ := by
    rw [hj_fun_s, hd1]
    have h := hasDerivAt_snd_uncurry hrss_diff (R ^ 2 * τ) (R * ξ)
    rw [← h.deriv, ← hrsss_eq] at h
    exact ((hasDerivAt_scale_arg h).const_smul R).differentiableAt
  have hj_lhs : deriv (fun τ' ↦ R⁻¹ • deriv (fun ξ' ↦ r (R ^ 2 * τ') (R * ξ')) ξ) τ =
      R ^ 2 • deriv (fun t' ↦ rs t' (R * ξ)) (R ^ 2 * τ) := by
    rw [hj_fun_t]
    have hd := hasDerivAt_fst_uncurry hrs_diff (R ^ 2 * τ) (R * ξ)
    rw [← hd.deriv] at hd
    exact (hasDerivAt_scale_arg hd).deriv
  have hj_rhs : iteratedDeriv 2
      (fun ξ' ↦ R⁻¹ • deriv (fun ξ'' ↦ r (R ^ 2 * τ) (R * ξ'')) ξ') ξ =
      R ^ 2 • rsss (R ^ 2 * τ) (R * ξ) := by
    rw [hj_fun_s, iteratedDeriv_succ, iteratedDeriv_one, hd1]
    have hd2 : HasDerivAt (fun ξ' ↦ R • rss (R ^ 2 * τ) (R * ξ'))
        (R • (R • rsss (R ^ 2 * τ) (R * ξ))) ξ := by
      have h := hasDerivAt_snd_uncurry hrss_diff (R ^ 2 * τ) (R * ξ)
      rw [← h.deriv, ← hrsss_eq] at h
      exact (hasDerivAt_scale_arg h).const_smul R
    rw [hd2.deriv, smul_smul, ← sq]
  refine ⟨hj_diff_t, hj_diff_s, hj_diff_ss, ?_⟩
  dsimp only
  rw [hj_lhs, hj_eq, hj_rhs, hclairaut, hlie_diff, crossVec3_smul_right, smul_smul, smul_smul,
    mul_comm (R ^ 2) A]

/-! ### Hydrodynamical Linear Impulse Identity -/

/-- Hydrodynamical linear momentum `p = ((ϱ₀ Γ) / 2) ∫₀^{2π} r(ξ) × ∂_ξ r(ξ) dξ` of a closed
vortex filament `r`. -/
def filamentMomentum (ϱ₀ Γ : ℝ) (r : ℝ → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  ((ϱ₀ * Γ) / 2) • ∫ ξ in (0 : ℝ)..(2 * Real.pi), crossVec3 (r ξ) (deriv r ξ)

theorem filamentMomentum_def (ϱ₀ Γ : ℝ) (r : ℝ → EuclideanSpace ℝ (Fin 3)) :
    filamentMomentum ϱ₀ Γ r =
      ((ϱ₀ * Γ) / 2) • ∫ ξ in (0 : ℝ)..(2 * Real.pi), crossVec3 (r ξ) (deriv r ξ) := by
  exact filamentMomentum.eq_def ϱ₀ Γ r

/-- Dimensionless impulse vector `f = (1/2) ∬₀^{2π} [ξ - η] j(η) × j(ξ) dη dξ`. -/
def dimensionlessImpulseVector (j : ℝ → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 / 2 : ℝ) •
    ∫ ξ in (0 : ℝ)..(2 * Real.pi),
      ∫ η in (0 : ℝ)..(2 * Real.pi), (floorPartTwoPi (ξ - η) : ℝ) • crossVec3 (j η) (j ξ)

theorem dimensionlessImpulseVector_def (j : ℝ → EuclideanSpace ℝ (Fin 3)) :
    dimensionlessImpulseVector j =
      (1 / 2 : ℝ) •
        ∫ ξ in (0 : ℝ)..(2 * Real.pi),
          ∫ η in (0 : ℝ)..(2 * Real.pi),
            (floorPartTwoPi (ξ - η) : ℝ) • crossVec3 (j η) (j ξ) := by
  exact dimensionlessImpulseVector.eq_def j

private theorem continuousOn_crossVec3 {u v : ℝ → Vec3} {s : Set ℝ}
    (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (fun ξ ↦ crossVec3 (u ξ) (v ξ)) s := by
  have hu_i : ∀ k : Fin 3, ContinuousOn (fun ξ ↦ (WithLp.ofLp (u ξ)) k) s := fun k ↦
    (EuclideanSpace.proj k).continuous.comp_continuousOn hu
  have hv_i : ∀ k : Fin 3, ContinuousOn (fun ξ ↦ (WithLp.ofLp (v ξ)) k) s := fun k ↦
    (EuclideanSpace.proj k).continuous.comp_continuousOn hv
  have h0 : ContinuousOn
      (fun ξ ↦ (WithLp.ofLp (u ξ) 1 * WithLp.ofLp (v ξ) 2 -
        WithLp.ofLp (u ξ) 2 * WithLp.ofLp (v ξ) 1) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) s :=
    (((hu_i 1).mul (hv_i 2)).sub ((hu_i 2).mul (hv_i 1))).smul continuousOn_const
  have h1 : ContinuousOn
      (fun ξ ↦ (WithLp.ofLp (u ξ) 2 * WithLp.ofLp (v ξ) 0 -
        WithLp.ofLp (u ξ) 0 * WithLp.ofLp (v ξ) 2) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) s :=
    (((hu_i 2).mul (hv_i 0)).sub ((hu_i 0).mul (hv_i 2))).smul continuousOn_const
  have h2 : ContinuousOn
      (fun ξ ↦ (WithLp.ofLp (u ξ) 0 * WithLp.ofLp (v ξ) 1 -
        WithLp.ofLp (u ξ) 1 * WithLp.ofLp (v ξ) 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) s :=
    (((hu_i 0).mul (hv_i 1)).sub ((hu_i 1).mul (hv_i 0))).smul continuousOn_const
  have hsum := (h0.add h1).add h2
  exact hsum.congr fun ξ _ ↦ vec3_eq_sum_single (crossVec3 (u ξ) (v ξ))

/-- Hydrodynamical linear impulse identity `p = ϱ₀ R² Γ f` expressing the linear momentum of
the reconstructed filament `r = reconstructFilament q R j` solely in terms of `j`. -/
theorem filamentMomentum_eq_impuls_def {ϱ₀ Γ R : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    {j : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hj : ContinuousOn j (Set.Icc 0 (2 * Real.pi)))
    (h0 : ∫ η in (0 : ℝ)..(2 * Real.pi), j η = 0) :
    filamentMomentum ϱ₀ Γ (reconstructFilament q R j) =
      (ϱ₀ * R ^ 2 * Γ) • dimensionlessImpulseVector j := by
  have hj_int : IntervalIntegrable j volume 0 (2 * Real.pi) :=
    hj.intervalIntegrable_of_Icc Real.two_pi_pos.le
  let F : ℝ → Vec3 := fun ξ ↦ ∫ η in (0 : ℝ)..ξ, j η
  have hF_cont : ContinuousOn F (Set.Icc 0 (2 * Real.pi)) :=
    continuousOn_primitive_zero hj
  have hterm1_cont : ContinuousOn (fun ξ ↦ R • crossVec3 q (j ξ)) (Set.Icc 0 (2 * Real.pi)) :=
    (continuousOn_const (c := R)).smul
      (continuousOn_crossVec3 (continuousOn_const (c := q)) hj)
  have hterm1_int :
      IntervalIntegrable (fun ξ ↦ R • crossVec3 q (j ξ)) volume 0 (2 * Real.pi) :=
    hterm1_cont.intervalIntegrable_of_Icc Real.two_pi_pos.le
  have hterm2_cont :
      ContinuousOn (fun ξ ↦ R ^ 2 • crossVec3 (F ξ) (j ξ)) (Set.Icc 0 (2 * Real.pi)) :=
    (continuousOn_const (c := R ^ 2)).smul (continuousOn_crossVec3 hF_cont hj)
  have hterm2_int :
      IntervalIntegrable (fun ξ ↦ R ^ 2 • crossVec3 (F ξ) (j ξ)) volume 0 (2 * Real.pi) :=
    hterm2_cont.intervalIntegrable_of_Icc Real.two_pi_pos.le
  have hinner_eq : ∀ ξ : ℝ,
      crossVec3
        (∫ η in (0 : ℝ)..(2 * Real.pi), (floorPartTwoPi (ξ - η) : ℝ) • j η) (j ξ) =
      ∫ η in (0 : ℝ)..(2 * Real.pi),
        (floorPartTwoPi (ξ - η) : ℝ) • crossVec3 (j η) (j ξ) := by
    intro ξ
    rw [← crossVec3RightCLM_apply,
      ← (crossVec3RightCLM (j ξ)).intervalIntegral_comp_comm
        (intervalIntegrable_floorPartTwoPi_smul hj_int ξ)]
    congr 1
    funext η
    simp [crossVec3RightCLM_apply]
  have hae_deriv :
      ∀ᵐ ξ ∂volume, ξ ∈ Set.uIoc 0 (2 * Real.pi) →
        crossVec3 (reconstructFilament q R j ξ) (deriv (reconstructFilament q R j) ξ) =
          R • crossVec3 q (j ξ) + R ^ 2 • crossVec3 (F ξ) (j ξ) := by
    have hne0 : ∀ᵐ ξ ∂volume, ξ ≠ (0 : ℝ) := by simp [ae_iff]
    have hne2 : ∀ᵐ ξ ∂volume, ξ ≠ 2 * Real.pi := by simp [ae_iff]
    filter_upwards [hne0, hne2] with ξ h0' h2' hξ
    rw [Set.uIoc_of_le Real.two_pi_pos.le] at hξ
    have hξ_ioo : ξ ∈ Set.Ioo 0 (2 * Real.pi) :=
      ⟨lt_of_le_of_ne hξ.1.le (Ne.symm h0'), lt_of_le_of_ne hξ.2 h2'⟩
    rw [deriv_reconstructFilament hj h0 hξ_ioo,
      reconstructFilament_eq_integral_on_Ioo hj_int h0 hξ_ioo,
      crossVec3_add_left, crossVec3_smul_right, crossVec3_smul_left, crossVec3_smul_right,
      smul_smul, ← sq]
  have hae_fj :
      ∀ᵐ ξ ∂volume, ξ ∈ Set.uIoc 0 (2 * Real.pi) →
        crossVec3 (F ξ) (j ξ) =
          ∫ η in (0 : ℝ)..(2 * Real.pi),
            (floorPartTwoPi (ξ - η) : ℝ) • crossVec3 (j η) (j ξ) := by
    have hne0 : ∀ᵐ ξ ∂volume, ξ ≠ (0 : ℝ) := by simp [ae_iff]
    have hne2 : ∀ᵐ ξ ∂volume, ξ ≠ 2 * Real.pi := by simp [ae_iff]
    filter_upwards [hne0, hne2] with ξ h0' h2' hξ
    rw [Set.uIoc_of_le Real.two_pi_pos.le] at hξ
    have hξ_ioo : ξ ∈ Set.Ioo 0 (2 * Real.pi) :=
      ⟨lt_of_le_of_ne hξ.1.le (Ne.symm h0'), lt_of_le_of_ne hξ.2 h2'⟩
    dsimp only [F]
    rw [← integral_floorPartTwoPi_Ioo hj_int h0 hξ_ioo, hinner_eq]
  have hterm1_zero : (∫ ξ in (0 : ℝ)..(2 * Real.pi), R • crossVec3 q (j ξ)) = 0 := by
    rw [intervalIntegral.integral_smul]
    have hq : (∫ ξ in (0 : ℝ)..(2 * Real.pi), crossVec3 q (j ξ)) =
        crossVec3 q (∫ ξ in (0 : ℝ)..(2 * Real.pi), j ξ) := by
      simpa [crossVec3LeftCLM_apply] using
        (crossVec3LeftCLM q).intervalIntegral_comp_comm hj_int
    rw [hq, h0, crossVec3_zero_right, smul_zero]
  rw [filamentMomentum_def, dimensionlessImpulseVector_def,
    intervalIntegral.integral_congr_ae hae_deriv, integral_add hterm1_int hterm2_int,
    hterm1_zero, zero_add, intervalIntegral.integral_smul,
    intervalIntegral.integral_congr_ae hae_fj, smul_smul, smul_smul]
  congr 1
  ring

end Papers.arxiv_2406_01325

end
