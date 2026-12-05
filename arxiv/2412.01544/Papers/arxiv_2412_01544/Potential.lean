module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Håkan Andréasson, Markus Kunze, Gerhard
   Rein, "Steady states of the spherically symmetric Vlasov-Poisson system as fixed points of a
   mass-preserving algorithm", arXiv:2412.01544 (arXiv:2412.01544v1),
   https://arxiv.org/abs/2412.01544. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01544.Defs
public import Papers.arxiv_2412_01544.PolytropeSpace
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Potential
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Gravitational Potential, Newton's Spherical Shell Theorem, and Poisson's Equation

This module formalizes the radial gravitational potential properties and Poisson equation from
Section 3 of Håkan Andréasson, Markus Kunze, and Gerhard Rein, *Steady states of the spherically
symmetric Vlasov-Poisson system as fixed points of a mass-preserving algorithm*
(`arXiv:2412.01544v1`), under standard Lean axioms:

1. Zero extension `extendZeroLp` of elements in `L^p(B)` (`B = ball 0 1 ⊆ ℝ³`) to all of `ℝ³`.
2. Orthogonal invariance of the spherical integral of `G₃(x - s u)` on `S²` via Householder
   reflections, combined with the harmonic mean-value property
   (`InnerProductSpace.HarmonicOnNhd.integral_toSphere_eq`), yielding **Newton's theorem** in `ℝ³`:
   `U_ρ(x) = -(4π / r) ∫_0^r s² ρ(s) ds - 4π ∫_r^∞ s ρ(s) ds` for `r = ‖x‖ > 0`.
3. Radial monotonicity of `U_ρ`, the boundary value `U_ρ(x) = -1` on `‖x‖ = 1`, and `U_ρ(x) > -1`
   for `‖x‖ > 1` when `4π ∫_0^1 s² ρ(s) ds = 1`.
4. Distributional and classical Poisson equation `Δ U_ρ = 4π ρ`.

## Main declarations

* `Papers.«arxiv-2412.01544».extendZeroBall`, `extendZeroLp`, `radialExtendZero`
* `Papers.«arxiv-2412.01544».exists_linearIsometryEquiv_map_eq`,
  `sphere_newtonianKernel_integral_eq`, `gravPotential_radial_formula`
* `Papers.«arxiv-2412.01544».gravPotential_radial_eq_neg_inv_norm_of_one_le`,
  `gravPotential_radial_sphere_one`, `gravPotential_radial_gt_neg_one_of_one_lt`,
  `gravPotential_radial_mono`
* `Papers.«arxiv-2412.01544».integral_laplacian_mul_gravPotential_extendZeroLp`,
  `laplacian_gravPotential_of_contDiff`

## Source correspondence

* `main.tex` (`arXiv:2412.01544v1`):
  * Section 3 (`\label{sect_T}`, lines 231–241, 253): zero extension to `ℝ³`, radial Newtonian
    formula, monotonicity in `r`, exterior formula `-1 / r`, boundary value `U_ρ(1) = -1`,
    exterior bound `U_ρ(x) > -1`, and Poisson equation `Δ U = 4π ρ`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2412_01544

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Convolution

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### 1. Zero Extension from `B = ball 0 1` to `ℝ³` -/

section ZeroExtension

/-- Extend a function on `ℝ³` by zero outside the open unit ball `ball 0 1`. -/
def extendZeroBall (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) : EuclideanSpace ℝ (Fin 3) → ℝ :=
  Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ρ

/-- Extend an element of `L^p(B)` by zero outside `B = ball 0 1` to all of `ℝ³`. -/
def extendZeroLp {p : ℝ≥0∞}
    (ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))) :
    EuclideanSpace ℝ (Fin 3) → ℝ :=
  extendZeroBall (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)

/-- Extend a radial profile `g : ℝ → ℝ` by zero outside `(0, 1)`. -/
def radialExtendZero (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  if 0 < r ∧ r < 1 then g r else 0

theorem radialExtendZero_def (g : ℝ → ℝ) (r : ℝ) :
    radialExtendZero g r = if 0 < r ∧ r < 1 then g r else 0 := rfl

@[simp]
theorem radialExtendZero_of_mem (g : ℝ → ℝ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    radialExtendZero g r = g r := by
  dsimp only [radialExtendZero]
  split_ifs with h
  · rfl
  · exact (h hr).elim

@[simp]
theorem radialExtendZero_of_notMem (g : ℝ → ℝ) {r : ℝ} (hr : r ∉ Set.Ioo (0 : ℝ) 1) :
    radialExtendZero g r = 0 := by
  dsimp only [radialExtendZero]
  split_ifs with h
  · exact (hr h).elim
  · rfl

theorem extendZeroBall_of_mem_ball {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    extendZeroBall ρ x = ρ x :=
  Set.indicator_of_mem hx ρ

theorem extendZeroBall_of_notMem_ball {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    extendZeroBall ρ x = 0 :=
  Set.indicator_of_notMem hx ρ

theorem extendZeroLp_of_mem_ball {p : ℝ≥0∞}
    (ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    extendZeroLp ρ x = (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) x :=
  extendZeroBall_of_mem_ball hx

theorem extendZeroLp_of_notMem_ball {p : ℝ≥0∞}
    (ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    extendZeroLp ρ x = 0 :=
  extendZeroBall_of_notMem_ball hx

theorem integrable_extendZeroLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))) :
    Integrable (extendZeroLp ρ) volume := by
  have : Fact (volume (ball (0 : E3) 1) < ⊤) := ⟨measure_ball_lt_top⟩
  have hint : Integrable (ρ : E3 → ℝ) (volume.restrict (ball (0 : E3) 1)) :=
    ((Lp.memLp ρ).mono_exponent (Fact.out : (1 : ℝ≥0∞) ≤ p)).integrable le_rfl
  exact (integrableOn_iff_integrable_of_support_subset
    (fun x hx ↦ by_contra fun hnb ↦ hx (extendZeroLp_of_notMem_ball ρ hnb))).mp
    (IntegrableOn.congr_fun hint (fun x hx ↦ (extendZeroBall_of_mem_ball hx).symm)
      measurableSet_ball)

theorem integral_extendZeroLp {p : ℝ≥0∞}
    (ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))) :
    ∫ x : EuclideanSpace ℝ (Fin 3), extendZeroLp ρ x =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
  rw [← integral_indicator measurableSet_ball]
  rfl

theorem extendZeroLp_ae_eq_radialExtendZero {p : ℝ≥0∞}
    (ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)))
    {g : ℝ → ℝ}
    (hfg : (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict (Metric.ball 0 1)]
      fun x ↦ g ‖x‖) :
    extendZeroLp ρ =ᵐ[volume] fun x : EuclideanSpace ℝ (Fin 3) ↦ radialExtendZero g ‖x‖ := by
  have hzero : volume ({(0 : E3)} : Set E3) = 0 := measure_singleton (0 : E3)
  have hball := (ae_restrict_iff' measurableSet_ball).mp hfg
  filter_upwards [hball, compl_mem_ae_iff.mpr hzero] with x hxb hx0
  have hx0' : x ≠ 0 := hx0
  by_cases hmem : x ∈ ball (0 : E3) 1
  · have hnorm : 0 < ‖x‖ ∧ ‖x‖ < 1 := ⟨norm_pos_iff.mpr hx0', mem_ball_zero_iff.mp hmem⟩
    simp [extendZeroLp, extendZeroBall_of_mem_ball hmem, hxb hmem, radialExtendZero, hnorm]
  · simp only [extendZeroLp, extendZeroBall_of_notMem_ball hmem, radialExtendZero]
    split_ifs with hnorm
    · exact (hmem (mem_ball_zero_iff.mpr hnorm.2)).elim
    · rfl

theorem gravPotential_congr_ae {ρ₁ ρ₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : ρ₁ =ᵐ[volume] ρ₂) (x : EuclideanSpace ℝ (Fin 3)) :
    gravPotential ρ₁ x = gravPotential ρ₂ x := by
  rw [gravPotential_def, gravPotential_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

end ZeroExtension

/-! ### 2. Orthogonal Invariance and Newton's Theorem in `ℝ³` -/

section NewtonTheorem

private def householderFun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w z : E) : E :=
  z - ((2 * ⟪z, w⟫) / ‖w‖ ^ 2) • w

private theorem householderFun_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w : E} (hw : w ≠ 0) (z : E) : ‖householderFun w z‖ = ‖z‖ := by
  have hw_sq : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hsq : ‖householderFun w z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    dsimp only [householderFun]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    rw [real_inner_comm w z, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    field_simp [hw_sq]
    ring
  nlinarith [norm_nonneg (householderFun w z), norm_nonneg z]

private theorem householderFun_invol {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w : E} (hw : w ≠ 0) (z : E) : householderFun w (householderFun w z) = z := by
  have hw_sq : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  dsimp only [householderFun]
  simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  have hscalar :
      (2 * (⟪z, w⟫ - 2 * ⟪z, w⟫ / ‖w‖ ^ 2 * ‖w‖ ^ 2)) / ‖w‖ ^ 2 =
        -(2 * ⟪z, w⟫ / ‖w‖ ^ 2) := by
    field_simp [hw_sq]
    ring
  rw [hscalar, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- Householder reflection sending a unit vector `a` to a unit vector `b` in an inner product
space over `ℝ`. -/
private def householderEquiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) (_ha : ‖a‖ = 1) (_hb : ‖b‖ = 1) : E ≃ₗᵢ[ℝ] E := by
  classical
  by_cases hab : a = b
  · subst hab
    exact LinearIsometryEquiv.refl ℝ E
  · set w : E := a - b
    have hw : w ≠ 0 := sub_ne_zero.mpr hab
    exact
      { toLinearEquiv :=
          { toFun := householderFun w
            invFun := householderFun w
            left_inv := householderFun_invol hw
            right_inv := householderFun_invol hw
            map_add' := fun z₁ z₂ ↦ by
              dsimp only [householderFun]
              simp only [inner_add_left]
              ring_nf
              module
            map_smul' := fun c z ↦ by
              dsimp only [householderFun]
              simp only [inner_smul_left, RCLike.conj_to_real, RingHom.id_apply]
              ring_nf
              module }
        norm_map' := householderFun_norm hw }

private theorem householderEquiv_apply_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a b : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    householderEquiv a b ha hb a = b := by
  classical
  by_cases hab : a = b
  · subst hab
    simp [householderEquiv]
  · simp only [householderEquiv, hab, ↓reduceDIte, LinearIsometryEquiv.coe_mk,
      LinearEquiv.coe_mk]
    set w : E := a - b
    change householderFun w a = b
    dsimp only [householderFun]
    have hw : w ≠ 0 := sub_ne_zero.mpr hab
    have hw_sq : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    have h1 : ‖w‖ ^ 2 = 2 * (1 - ⟪a, b⟫) := by
      calc ‖w‖ ^ 2 = ⟪a - b, a - b⟫ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪a, a⟫ - ⟪a, b⟫ - ⟪b, a⟫ + ⟪b, b⟫ := by
            simp only [inner_sub_left, inner_sub_right]; ring
        _ = ‖a‖ ^ 2 - 2 * ⟪a, b⟫ + ‖b‖ ^ 2 := by
            rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm b a]; ring
        _ = 2 * (1 - ⟪a, b⟫) := by rw [ha, hb]; ring
    have h2 : 2 * ⟪a, w⟫ = ‖w‖ ^ 2 := by
      calc 2 * ⟪a, w⟫ = 2 * (⟪a, a⟫ - ⟪a, b⟫) := by simp only [w, inner_sub_right]
        _ = 2 * (‖a‖ ^ 2 - ⟪a, b⟫) := by rw [real_inner_self_eq_norm_sq]
        _ = ‖w‖ ^ 2 := by rw [ha, h1]; ring
    rw [h2, div_self hw_sq, one_smul, sub_sub_cancel]

/-- Any two points of equal Euclidean norm in `ℝ³` are mapped to each other by a linear isometry
equivalence. -/
theorem exists_linearIsometryEquiv_map_eq {x y : EuclideanSpace ℝ (Fin 3)} (hxy : ‖x‖ = ‖y‖) :
    ∃ e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3), e x = y := by
  by_cases hx : x = 0
  · subst hx
    have hy : y = 0 := norm_eq_zero.mp (by simpa using hxy.symm)
    subst hy
    exact ⟨LinearIsometryEquiv.refl ℝ E3, rfl⟩
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hypos : 0 < ‖y‖ := hxy ▸ hxpos
    let a : E3 := ‖x‖⁻¹ • x
    let b : E3 := ‖y‖⁻¹ • y
    have ha : ‖a‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le), inv_mul_cancel₀ hxpos.ne']
    have hb : ‖b‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hypos.le), inv_mul_cancel₀ hypos.ne']
    refine ⟨householderEquiv a b ha hb, ?_⟩
    have hx' : x = ‖x‖ • a := by
      simp [a, smul_smul, mul_inv_cancel₀ hxpos.ne']
    rw [hx', map_smul, householderEquiv_apply_left, hxy]
    simp [b, smul_smul, mul_inv_cancel₀ hypos.ne']

/-- Spherical average of the 3D Newtonian kernel `u ↦ G₃(x - s u)` is rotationally invariant. -/
private theorem sphere_newtonianKernel_integral_eq_of_norm_eq {x₁ x₂ : E3}
    (hnorm : ‖x₁‖ = ‖x₂‖) (s : ℝ) :
    ∫ u : sphere (0 : E3) 1, TauCeti.newtonianKernel 3 (x₁ - s • (u : E3)) ∂volume.toSphere =
      ∫ u : sphere (0 : E3) 1, TauCeti.newtonianKernel 3 (x₂ - s • (u : E3)) ∂volume.toSphere := by
  obtain ⟨e, rfl⟩ := exists_linearIsometryEquiv_map_eq hnorm
  let φ : sphere (0 : E3) 1 ≃ᵐ sphere (0 : E3) 1 :=
    { toEquiv :=
        { toFun := fun u ↦ ⟨e (u : E3), by simp⟩
          invFun := fun u ↦ ⟨e.symm (u : E3), by simp⟩
          left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply _)
          right_inv := fun u ↦ Subtype.ext (e.apply_symm_apply _) }
      measurable_toFun :=
        ((e.continuous.comp continuous_subtype_val).subtype_mk (fun u ↦ by simp)).measurable
      measurable_invFun :=
        ((e.symm.continuous.comp continuous_subtype_val).subtype_mk (fun u ↦ by simp)).measurable }
  have hmp : MeasurePreserving φ (volume : Measure E3).toSphere (volume : Measure E3).toSphere := by
    have hmap : Measure.map e (volume : Measure E3) = volume :=
      e.measurePreserving.map_eq
    have heq := e.map_toSphere (μ := (volume : Measure E3))
    rw [hmap] at heq
    exact ⟨φ.measurable, heq⟩
  rw [← hmp.integral_comp' (fun u : sphere (0 : E3) 1 ↦
    TauCeti.newtonianKernel 3 (e x₁ - s • (u : E3)))]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  have hφu : (φ u : E3) = e (u : E3) := rfl
  rw [hφu, ← map_smul e s (u : E3), ← map_sub e x₁ (s • (u : E3)),
    TauCeti.newtonianKernel_map_linearIsometryEquiv]

/-- **Newton's spherical shell identity in `ℝ³`**: for `x ≠ 0` and `0 < s ≠ ‖x‖`,
`∫_{S²} G₃(x - s u) dσ(u) = (max ‖x‖ s)⁻¹`. -/
theorem sphere_newtonianKernel_integral_eq {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    {s : ℝ} (hs : 0 < s) (hsx : s ≠ ‖x‖) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      TauCeti.newtonianKernel 3 (x - s • (u : EuclideanSpace ℝ (Fin 3)))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      (max ‖x‖ s)⁻¹ := by
  rcases lt_or_gt_of_ne hsx with hlt | hgt
  · have hharm : HarmonicOnNhd (fun y : E3 ↦ TauCeti.newtonianKernel 3 (x - y))
        (closedBall (0 : E3) s) := by
      intro y hy
      have hyx : y ≠ x := by
        intro h
        subst h
        linarith [mem_closedBall_zero_iff.mp hy]
      have h1 : HarmonicAt (fun z : E3 ↦ TauCeti.newtonianKernel 3 (z - x)) y :=
        TauCeti.harmonicAt_newtonianKernel_sub 3 hyx
      have hfun : (fun z : E3 ↦ TauCeti.newtonianKernel 3 (x - z)) =
          (fun z : E3 ↦ TauCeti.newtonianKernel 3 (z - x)) := by
        ext z; exact TauCeti.newtonianKernel_sub_comm 3 x z
      rwa [hfun]
    have hmvp := hharm.integral_toSphere_eq (μ := (volume : Measure E3)) hs.le
    simp only [zero_add, smul_eq_mul, sub_zero, toSphere_real_univ_fin_three] at hmvp
    rw [hmvp, TauCeti.newtonianKernel_three, max_eq_left hlt.le]
    have hpi : (4 : ℝ) * Real.pi ≠ 0 := by positivity
    have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    field_simp [hpi, hxn]
  · set r : ℝ := ‖x‖
    have hr : 0 < r := norm_pos_iff.mpr hx
    have hpi : (4 : ℝ) * Real.pi ≠ 0 := by positivity
    have hinner : ∀ u : sphere (0 : E3) 1,
        ∫ v : sphere (0 : E3) 1,
          TauCeti.newtonianKernel 3 (r • (v : E3) - s • (u : E3)) ∂volume.toSphere =
          s⁻¹ := by
      intro u
      have hharm : HarmonicOnNhd (fun z : E3 ↦ TauCeti.newtonianKernel 3 (z - s • (u : E3)))
          (closedBall (0 : E3) r) := by
        intro z hz
        have hzu : z ≠ s • (u : E3) := by
          intro h
          have hn1 : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hz
          have hn2 : ‖s • (u : E3)‖ = s := by
            rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hs.le]
          linarith [h ▸ hn1]
        exact TauCeti.harmonicAt_newtonianKernel_sub 3 hzu
      have hmvp := hharm.integral_toSphere_eq (μ := (volume : Measure E3)) hr.le
      simp only [zero_add, smul_eq_mul, zero_sub, toSphere_real_univ_fin_three] at hmvp
      have h0 : TauCeti.newtonianKernel 3 (-(s • (u : E3))) = (4 * Real.pi * s)⁻¹ := by
        rw [TauCeti.newtonianKernel_three, norm_neg, norm_smul, norm_eq_of_mem_sphere u,
          mul_one, Real.norm_of_nonneg hs.le]
      rw [hmvp, h0]
      field_simp [hpi, hs.ne']
    have hne_vu : ∀ p : sphere (0 : E3) 1 × sphere (0 : E3) 1,
        ‖r • (p.1 : E3) - s • (p.2 : E3)‖ ≠ 0 := by
      intro p
      have h1 : ‖r • (p.1 : E3)‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere p.1, mul_one, Real.norm_of_nonneg hr.le]
      have h2 : ‖s • (p.2 : E3)‖ = s := by
        rw [norm_smul, norm_eq_of_mem_sphere p.2, mul_one, Real.norm_of_nonneg hs.le]
      have hdiff : s - r ≤ ‖r • (p.1 : E3) - s • (p.2 : E3)‖ := by
        linarith [norm_sub_norm_le (s • (p.2 : E3)) (r • (p.1 : E3)),
          norm_sub_rev (r • (p.1 : E3)) (s • (p.2 : E3))]
      linarith
    have hcont_prod : Continuous fun p : sphere (0 : E3) 1 × sphere (0 : E3) 1 ↦
        TauCeti.newtonianKernel 3 (r • (p.1 : E3) - s • (p.2 : E3)) := by
      have hfun : (fun p : sphere (0 : E3) 1 × sphere (0 : E3) 1 ↦
          TauCeti.newtonianKernel 3 (r • (p.1 : E3) - s • (p.2 : E3))) =
          fun p ↦ (4 * Real.pi * ‖r • (p.1 : E3) - s • (p.2 : E3)‖)⁻¹ := by
        ext p; exact TauCeti.newtonianKernel_three _
      rw [hfun]
      exact Continuous.inv₀ (by fun_prop) fun p ↦ mul_ne_zero hpi (hne_vu p)
    have : CompactSpace (sphere (0 : E3) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    have : IsFiniteMeasure ((volume : Measure E3).toSphere) :=
      ⟨by
        rw [Measure.toSphere_apply_univ]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top
          (measure_ball_lt_top (μ := (volume : Measure E3)))⟩
    have hint_prod : Integrable
        (Function.uncurry fun v u : sphere (0 : E3) 1 ↦
          TauCeti.newtonianKernel 3 (r • (v : E3) - s • (u : E3)))
        ((volume : Measure E3).toSphere.prod (volume : Measure E3).toSphere) :=
      hcont_prod.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hrot : ∀ v : sphere (0 : E3) 1,
        ∫ u : sphere (0 : E3) 1,
          TauCeti.newtonianKernel 3 (r • (v : E3) - s • (u : E3)) ∂volume.toSphere =
          ∫ u : sphere (0 : E3) 1,
            TauCeti.newtonianKernel 3 (x - s • (u : E3)) ∂volume.toSphere := by
      intro v
      refine sphere_newtonianKernel_integral_eq_of_norm_eq ?_ s
      rw [norm_smul, norm_eq_of_mem_sphere v, mul_one, Real.norm_of_nonneg hr.le]
    have hswap := MeasureTheory.integral_integral_swap hint_prod
    simp_rw [hrot, hinner, integral_const, smul_eq_mul, toSphere_real_univ_fin_three] at hswap
    rw [max_eq_right hgt.le]
    exact mul_left_cancel₀ hpi hswap

/-- **Newton's theorem in `ℝ³`** for a nonnegative radial density supported on `(0, 1)`:
for `x ≠ 0`,
`U_ρ(x) = -(4π / ‖x‖) ∫_0^{‖x‖} s² g(s) ds - 4π ∫_{‖x‖}^∞ s g(s) ds`. -/
theorem gravPotential_radial_formula {g : ℝ → ℝ}
    (hg_meas : Measurable g)
    (hg_nn : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g r)
    (hg_int : IntegrableOn (fun s : ℝ ↦ s ^ 2 * radialExtendZero g s) (Set.Ioi 0) volume)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    gravPotential (fun y : EuclideanSpace ℝ (Fin 3) ↦ radialExtendZero g ‖y‖) x =
      -(4 * Real.pi / ‖x‖) * (∫ s in Set.Ioo 0 ‖x‖, s ^ 2 * radialExtendZero g s) -
        4 * Real.pi * (∫ s in Set.Ioi ‖x‖, s * radialExtendZero g s) := by
  set r : ℝ := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hrad_nn : ∀ s : ℝ, 0 ≤ radialExtendZero g s := by
    intro s
    unfold radialExtendZero
    split_ifs with hs
    · exact hg_nn s hs
    · exact le_rfl
  have hrad_meas : Measurable (radialExtendZero g) :=
    hg_meas.ite measurableSet_Ioo measurable_const
  have hint_Ioo : IntegrableOn (fun s : ℝ ↦ s ^ 2 * radialExtendZero g s) (Set.Ioo 0 r) volume :=
    hg_int.mono_set Ioo_subset_Ioi_self
  have hint_Ioi : IntegrableOn (fun s : ℝ ↦ s * radialExtendZero g s) (Set.Ioi r) volume := by
    refine (hg_int.mono_set (Ioi_subset_Ioi hr.le)).const_mul r⁻¹ |>.mono'
      ((measurable_id.mul hrad_meas).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs_pos : 0 < s := hr.trans hs
    rw [Real.norm_of_nonneg (mul_nonneg hs_pos.le (hrad_nn s))]
    calc s * radialExtendZero g s = r⁻¹ * (r * s) * radialExtendZero g s := by
          field_simp [hr.ne']
      _ ≤ r⁻¹ * (s * s) * radialExtendZero g s :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs.le hs_pos.le)
              (inv_nonneg.mpr hr.le))
            (hrad_nn s)
      _ = r⁻¹ * (s ^ 2 * radialExtendZero g s) := by ring
  have hint_rad : IntegrableOn (fun s : ℝ ↦ s ^ 2 * (max r s)⁻¹ * radialExtendZero g s)
      (Set.Ioi 0) volume := by
    have hsplit : (Set.Ioi (0 : ℝ)) = Set.Ioo 0 r ∪ {r} ∪ Set.Ioi r := by
      ext s
      simp only [mem_Ioi, mem_union, mem_Ioo, mem_singleton_iff]
      constructor
      · intro hs0
        rcases lt_trichotomy s r with h1 | rfl | h2
        · exact Or.inl (Or.inl ⟨hs0, h1⟩)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr h2
      · rintro ((⟨hs0, _⟩ | rfl) | h2)
        · exact hs0
        · exact hr
        · exact hr.trans h2
    rw [hsplit]
    refine ((IntegrableOn.union ?_ (integrableOn_singleton (hx := by simp))).union ?_)
    · refine IntegrableOn.congr_fun (hint_Ioo.const_mul r⁻¹) (fun s hs ↦ ?_) measurableSet_Ioo
      rw [max_eq_left hs.2.le]
      ring
    · refine hint_Ioi.congr_fun (fun s hs ↦ ?_) measurableSet_Ioi
      have hs_pos : 0 < s := hr.trans hs
      rw [max_eq_right hs.le]
      field_simp [hs_pos.ne']
  have hG_meas : Measurable (TauCeti.newtonianKernel 3) := by
    have hG : TauCeti.newtonianKernel 3 = fun z : E3 ↦ (4 * Real.pi * ‖z‖)⁻¹ :=
      funext TauCeti.newtonianKernel_three
    rw [hG]
    fun_prop
  have hf_meas : Measurable fun y : E3 ↦
      TauCeti.newtonianKernel 3 (x - y) * radialExtendZero g ‖y‖ :=
    (hG_meas.comp (measurable_const.sub measurable_id)).mul (hrad_meas.comp measurable_norm)
  have hf_nn : ∀ y : E3, 0 ≤ TauCeti.newtonianKernel 3 (x - y) * radialExtendZero g ‖y‖ := by
    intro y
    refine mul_nonneg ?_ (hrad_nn ‖y‖)
    rw [TauCeti.newtonianKernel_three]
    positivity
  have hfin : HasFiniteIntegral (fun y : E3 ↦
      TauCeti.newtonianKernel 3 (x - y) * radialExtendZero g ‖y‖) volume := by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hf_nn)]
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := volume)
      (hf_meas.ennreal_ofReal), finrank_euclideanSpace_fin]
    have hprod_meas : Measurable fun p : sphere (0 : E3) 1 × ℝ ↦
        ENNReal.ofReal (p.2 ^ (3 - 1) *
          (TauCeti.newtonianKernel 3 (x - p.2 • (p.1 : E3)) *
            radialExtendZero g ‖p.2 • (p.1 : E3)‖)) := by
      fun_prop
    have : IsFiniteMeasure ((volume : Measure E3).toSphere) :=
      ⟨by
        rw [Measure.toSphere_apply_univ]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top
          (measure_ball_lt_top (μ := (volume : Measure E3)))⟩
    have : SigmaFinite (volume.restrict (Ioi (0 : ℝ))) := inferInstance
    have hcongr_lhs :
        (∫⁻ u : sphere (0 : E3) 1, (∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (s ^ (3 - 1)) *
            ENNReal.ofReal (TauCeti.newtonianKernel 3 (x - s • (u : E3)) *
              radialExtendZero g ‖s • (u : E3)‖)) ∂volume.toSphere) =
        ∫⁻ p : sphere (0 : E3) 1 × ℝ,
          ENNReal.ofReal (p.2 ^ (3 - 1) *
            (TauCeti.newtonianKernel 3 (x - p.2 • (p.1 : E3)) *
              radialExtendZero g ‖p.2 • (p.1 : E3)‖))
          ∂((volume : Measure E3).toSphere.prod (volume.restrict (Ioi (0 : ℝ)))) := by
      rw [lintegral_prod _ hprod_meas.aemeasurable]
      refine lintegral_congr fun u ↦ ?_
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      dsimp only
      rw [ENNReal.ofReal_mul (pow_nonneg (le_of_lt hs) _)]
    rw [hcongr_lhs, lintegral_prod_symm _ hprod_meas.aemeasurable]
    have hae_ne : ∀ᵐ s : ℝ ∂(volume.restrict (Ioi 0)), s ≠ ‖x‖ := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton ‖x‖)] with s hs _
      exact hs
    have hinner_lint :
        (∫⁻ s in Ioi (0 : ℝ), (∫⁻ u : sphere (0 : E3) 1,
          ENNReal.ofReal (s ^ (3 - 1) *
            (TauCeti.newtonianKernel 3 (x - s • (u : E3)) *
              radialExtendZero g ‖s • (u : E3)‖)) ∂volume.toSphere)) =
        ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (s ^ 2 * (max r s)⁻¹ * radialExtendZero g s) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae_ne, ae_restrict_mem measurableSet_Ioi] with s hs_ne hs_pos
      have hs0 : 0 < s := hs_pos
      have hnorm : ∀ u : sphere (0 : E3) 1, ‖s • (u : E3)‖ = s := fun u ↦ by
        rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hs0.le]
      simp_rw [hnorm]
      have hint_u : Integrable (fun u : sphere (0 : E3) 1 ↦
          s ^ 2 * (TauCeti.newtonianKernel 3 (x - s • (u : E3)) * radialExtendZero g s))
          volume.toSphere := by
        have h1 : Integrable (fun u : sphere (0 : E3) 1 ↦
            TauCeti.newtonianKernel 3 (x - s • (u : E3))) volume.toSphere := by
          have hne_u : ∀ u : sphere (0 : E3) 1, ‖x - s • (u : E3)‖ ≠ 0 := by
            intro u h0
            have heq : x = s • (u : E3) := sub_eq_zero.mp (norm_eq_zero.mp h0)
            have : ‖x‖ = s := by rw [heq, hnorm u]
            exact hs_ne this.symm
          have hcont_u : Continuous fun u : sphere (0 : E3) 1 ↦
              TauCeti.newtonianKernel 3 (x - s • (u : E3)) := by
            have hfun : (fun u : sphere (0 : E3) 1 ↦
                TauCeti.newtonianKernel 3 (x - s • (u : E3))) =
                fun u : sphere (0 : E3) 1 ↦ (4 * Real.pi * ‖x - s • (u : E3)‖)⁻¹ := by
              ext u; exact TauCeti.newtonianKernel_three _
            rw [hfun]
            exact Continuous.inv₀ (by fun_prop) fun u ↦
              mul_ne_zero (by positivity) (hne_u u)
          have : CompactSpace (sphere (0 : E3) 1) :=
            isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
          exact hcont_u.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        simpa [mul_assoc, mul_left_comm] using
          (h1.mul_const (radialExtendZero g s)).const_mul (s ^ 2)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_u (ae_of_all _ fun u ↦ by
        refine mul_nonneg (sq_nonneg s) (mul_nonneg ?_ (hrad_nn s))
        rw [TauCeti.newtonianKernel_three]; positivity)]
      congr 1
      have hpull : (∫ u : sphere (0 : E3) 1,
          s ^ 2 * (TauCeti.newtonianKernel 3 (x - s • (u : E3)) * radialExtendZero g s)
          ∂volume.toSphere) =
          s ^ 2 * radialExtendZero g s *
            ∫ u : sphere (0 : E3) 1, TauCeti.newtonianKernel 3 (x - s • (u : E3))
              ∂volume.toSphere := by
        have hrew : (fun u : sphere (0 : E3) 1 ↦
            s ^ 2 * (TauCeti.newtonianKernel 3 (x - s • (u : E3)) * radialExtendZero g s)) =
            fun u : sphere (0 : E3) 1 ↦ (s ^ 2 * radialExtendZero g s) *
              TauCeti.newtonianKernel 3 (x - s • (u : E3)) := by
          ext u; ring
        rw [hrew, integral_const_mul]
      rw [hpull, sphere_newtonianKernel_integral_eq hx hs0 hs_ne]
      ring
    rw [hinner_lint]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun s ↦
      mul_nonneg (mul_nonneg (sq_nonneg s) (by positivity)) (hrad_nn s))).mp hint_rad.2
  have hint_prod_E3 : Integrable (fun y : E3 ↦
      TauCeti.newtonianKernel 3 (x - y) * radialExtendZero g ‖y‖) volume :=
    ⟨hf_meas.aestronglyMeasurable, hfin⟩
  rw [gravPotential_eq_neg_four_pi_mul_newtonianKernel_conv]
  dsimp only [MeasureTheory.convolution]
  rw [← MeasureTheory.integral_sub_left_eq_self
    (fun t : E3 ↦ ContinuousLinearMap.lsmul ℝ ℝ (TauCeti.newtonianKernel 3 t)
      (radialExtendZero g ‖x - t‖)) volume x]
  simp only [sub_sub_cancel, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint_prod_E3,
    finrank_euclideanSpace_fin]
  have houter_congr :
      (∫ s in Ioi (0 : ℝ), s ^ (3 - 1) •
        ∫ u : sphere (0 : E3) 1,
          TauCeti.newtonianKernel 3 (x - s • (u : E3)) * radialExtendZero g ‖s • (u : E3)‖
          ∂volume.toSphere) =
      ∫ s in Ioi (0 : ℝ), s ^ 2 * (max r s)⁻¹ * radialExtendZero g s := by
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton ‖x‖)] with s hs_ne hs_pos
    have hs0 : 0 < s := hs_pos
    have hnorm : ∀ u : sphere (0 : E3) 1, ‖s • (u : E3)‖ = s := fun u ↦ by
      rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hs0.le]
    simp_rw [hnorm, smul_eq_mul]
    rw [integral_mul_const, sphere_newtonianKernel_integral_eq hx hs0 hs_ne]
    ring
  rw [houter_congr]
  have hsplit_int :
      (∫ s in Ioi (0 : ℝ), s ^ 2 * (max r s)⁻¹ * radialExtendZero g s) =
        (∫ s in Set.Ioo 0 r, s ^ 2 * (max r s)⁻¹ * radialExtendZero g s) +
          (∫ s in Set.Ioi r, s ^ 2 * (max r s)⁻¹ * radialExtendZero g s) := by
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) r) (Set.Ioi r) := by
      rw [Set.disjoint_left]
      intro s hs1 hs2
      linarith [hs1.2, mem_Ioi.mp hs2]
    have hunion_ae : (Set.Ioo (0 : ℝ) r ∪ Set.Ioi r) =ᵐ[volume] Set.Ioi (0 : ℝ) := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton r)] with s hs
      simp only [mem_compl_iff, mem_singleton_iff] at hs
      simp only [mem_union, mem_Ioo, mem_Ioi]
      refine ⟨?_, ?_⟩
      · rintro (⟨h1, _⟩ | h2)
        · exact h1
        · exact hr.trans h2
      · intro h0
        rcases lt_or_gt_of_ne hs with hlt | hgt
        · exact Or.inl ⟨h0, hlt⟩
        · exact Or.inr hgt
    rw [← setIntegral_congr_set hunion_ae,
      setIntegral_union hdisj measurableSet_Ioi
        (hint_rad.mono_set Ioo_subset_Ioi_self)
        (hint_rad.mono_set (Ioi_subset_Ioi hr.le))]
  rw [hsplit_int]
  have hleft :
      (∫ s in Set.Ioo 0 r, s ^ 2 * (max r s)⁻¹ * radialExtendZero g s) =
        r⁻¹ * ∫ s in Set.Ioo 0 r, s ^ 2 * radialExtendZero g s := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [max_eq_left hs.2.le]
    ring
  have hright :
      (∫ s in Set.Ioi r, s ^ 2 * (max r s)⁻¹ * radialExtendZero g s) =
        ∫ s in Set.Ioi r, s * radialExtendZero g s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : 0 < s := hr.trans hs
    rw [max_eq_right hs.le]
    field_simp [hs0.ne']
  rw [hleft, hright]
  ring

/-- Outside `ball 0 1` (`1 ≤ ‖x‖`), a unit-mass radial density supported on `(0, 1)` induces
the point-mass potential `U_ρ(x) = -1 / ‖x‖`. -/
theorem gravPotential_radial_eq_neg_inv_norm_of_one_le {g : ℝ → ℝ}
    (hg_meas : Measurable g)
    (hg_nn : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g r)
    (hg_int : IntegrableOn (fun s : ℝ ↦ s ^ 2 * g s) (Set.Ioo 0 1) volume)
    (hg_mass : 4 * Real.pi * (∫ s in Set.Ioo 0 1, s ^ 2 * g s) = 1)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : 1 ≤ ‖x‖) :
    gravPotential (fun y : EuclideanSpace ℝ (Fin 3) ↦ radialExtendZero g ‖y‖) x = -(1 / ‖x‖) := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hint_ext : IntegrableOn (fun s : ℝ ↦ s ^ 2 * radialExtendZero g s) (Set.Ioi 0) volume := by
    have hcongr : EqOn (fun s : ℝ ↦ s ^ 2 * radialExtendZero g s)
        ((Set.Ioo (0 : ℝ) 1).indicator fun s ↦ s ^ 2 * g s) (Set.Ioi 0) := by
      intro s hs
      have hs0 : 0 < s := hs
      by_cases hs1 : s < 1
      · have hmem : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs0, hs1⟩
        simp [radialExtendZero, hmem, hs0, hs1]
      · have hnmem : s ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ hs1 h.2
        have hnot : ¬(0 < s ∧ s < 1) := hnmem
        simp [radialExtendZero, hnmem, hnot]
    exact ((hg_int.integrable_indicator measurableSet_Ioo).integrableOn).congr_fun
      (fun s hs ↦ (hcongr hs).symm) measurableSet_Ioi
  rw [gravPotential_radial_formula hg_meas hg_nn hint_ext hx0]
  have h1 : (∫ s in Set.Ioo 0 ‖x‖, s ^ 2 * radialExtendZero g s) =
      ∫ s in Set.Ioo 0 1, s ^ 2 * g s := by
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioo 0 ‖x‖ := Ioo_subset_Ioo_right hx
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    congr 1
    ext s
    by_cases hs1 : s < 1
    · by_cases hs0 : 0 < s
      · have h1m : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs0, hs1⟩
        have h2m : s ∈ Set.Ioo (0 : ℝ) ‖x‖ := hsub h1m
        simp [radialExtendZero, h1m, h2m, hs0, hs1]
      · have hn1 : s ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ hs0 h.1
        have hn2 : s ∉ Set.Ioo (0 : ℝ) ‖x‖ := fun h ↦ hs0 h.1
        simp [radialExtendZero, hn1, hn2]
    · have hn1 : s ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ hs1 h.2
      have hnot : ¬(0 < s ∧ s < 1) := hn1
      by_cases h2m : s ∈ Set.Ioo (0 : ℝ) ‖x‖
      · simp [radialExtendZero, hn1, h2m, hnot]
      · simp [radialExtendZero, hn1, h2m]
  have h2 : (∫ s in Set.Ioi ‖x‖, s * radialExtendZero g s) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    have hnot : ¬(0 < s ∧ s < 1) := fun h ↦ by linarith [mem_Ioi.mp hs, h.2]
    simp [radialExtendZero, hnot]
  rw [h1, h2, mul_zero, sub_zero]
  calc -(4 * Real.pi / ‖x‖) * (∫ s in Set.Ioo 0 1, s ^ 2 * g s)
      = -(4 * Real.pi * (∫ s in Set.Ioo 0 1, s ^ 2 * g s)) / ‖x‖ := by ring
    _ = -1 / ‖x‖ := by rw [hg_mass]
    _ = -(1 / ‖x‖) := by ring

theorem gravPotential_radial_sphere_one {g : ℝ → ℝ}
    (hg_meas : Measurable g)
    (hg_nn : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g r)
    (hg_int : IntegrableOn (fun s : ℝ ↦ s ^ 2 * g s) (Set.Ioo 0 1) volume)
    (hg_mass : 4 * Real.pi * (∫ s in Set.Ioo 0 1, s ^ 2 * g s) = 1)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = 1) :
    gravPotential (fun y : EuclideanSpace ℝ (Fin 3) ↦ radialExtendZero g ‖y‖) x = -1 := by
  rw [gravPotential_radial_eq_neg_inv_norm_of_one_le hg_meas hg_nn hg_int hg_mass (by linarith),
    hx, div_one]

theorem gravPotential_radial_gt_neg_one_of_one_lt {g : ℝ → ℝ}
    (hg_meas : Measurable g)
    (hg_nn : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g r)
    (hg_int : IntegrableOn (fun s : ℝ ↦ s ^ 2 * g s) (Set.Ioo 0 1) volume)
    (hg_mass : 4 * Real.pi * (∫ s in Set.Ioo 0 1, s ^ 2 * g s) = 1)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : 1 < ‖x‖) :
    -1 < gravPotential (fun y : EuclideanSpace ℝ (Fin 3) ↦ radialExtendZero g ‖y‖) x := by
  rw [gravPotential_radial_eq_neg_inv_norm_of_one_le hg_meas hg_nn hg_int hg_mass hx.le]
  have h1 : 1 / ‖x‖ < 1 := (div_lt_one (by linarith)).mpr hx
  linarith

/-- Radial monotonicity of `U_ρ` for `0 < ‖x₁‖ ≤ ‖x₂‖`. -/
theorem gravPotential_radial_mono {g : ℝ → ℝ}
    (hg_meas : Measurable g)
    (hg_nn : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g r)
    (hg_int : IntegrableOn (fun s : ℝ ↦ s ^ 2 * radialExtendZero g s) (Set.Ioi 0) volume)
    {x₁ x₂ : EuclideanSpace ℝ (Fin 3)} (hx₁ : 0 < ‖x₁‖) (h12 : ‖x₁‖ ≤ ‖x₂‖) :
    gravPotential (fun y : EuclideanSpace ℝ (Fin 3) ↦ radialExtendZero g ‖y‖) x₁ ≤
      gravPotential (fun y : EuclideanSpace ℝ (Fin 3) ↦ radialExtendZero g ‖y‖) x₂ := by
  set r₁ : ℝ := ‖x₁‖
  set r₂ : ℝ := ‖x₂‖
  have hr₂ : 0 < r₂ := hx₁.trans_le h12
  rw [gravPotential_radial_formula hg_meas hg_nn hg_int (norm_pos_iff.mp hx₁),
    gravPotential_radial_formula hg_meas hg_nn hg_int (norm_pos_iff.mp hr₂)]
  have hrad_nn : ∀ s : ℝ, 0 ≤ radialExtendZero g s := fun s ↦ by
    unfold radialExtendZero
    split_ifs with hs
    · exact hg_nn s hs
    · exact le_rfl
  have hint_s2_r2 : IntegrableOn (fun s : ℝ ↦ s ^ 2 * radialExtendZero g s) (Set.Ioo 0 r₂) volume :=
    hg_int.mono_set Ioo_subset_Ioi_self
  have hint_s_r1 : IntegrableOn (fun s : ℝ ↦ s * radialExtendZero g s) (Set.Ioi r₁) volume := by
    refine (hg_int.mono_set (Ioi_subset_Ioi hx₁.le)).const_mul r₁⁻¹ |>.mono'
      ((measurable_id.mul (hg_meas.ite measurableSet_Ioo measurable_const)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs_pos : 0 < s := hx₁.trans hs
    rw [Real.norm_of_nonneg (mul_nonneg hs_pos.le (hrad_nn s))]
    calc s * radialExtendZero g s = r₁⁻¹ * (r₁ * s) * radialExtendZero g s := by
          field_simp [hx₁.ne']
      _ ≤ r₁⁻¹ * (s * s) * radialExtendZero g s :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs.le hs_pos.le)
              (inv_nonneg.mpr hx₁.le))
            (hrad_nn s)
      _ = r₁⁻¹ * (s ^ 2 * radialExtendZero g s) := by ring
  have hs2_split :
      (∫ s in Set.Ioo 0 r₂, s ^ 2 * radialExtendZero g s) =
        (∫ s in Set.Ioo 0 r₁, s ^ 2 * radialExtendZero g s) +
          ∫ s in Set.Ioo r₁ r₂, s ^ 2 * radialExtendZero g s := by
    have hunion_ae : (Set.Ioo (0 : ℝ) r₁ ∪ Set.Ioo r₁ r₂) =ᵐ[volume] Set.Ioo (0 : ℝ) r₂ := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton r₁)] with s hs
      simp only [mem_compl_iff, mem_singleton_iff] at hs
      simp only [mem_union, mem_Ioo]
      refine ⟨?_, ?_⟩
      · rintro (⟨h0, h1⟩ | ⟨h1, h2⟩)
        · exact ⟨h0, h1.trans_le h12⟩
        · exact ⟨hx₁.trans h1, h2⟩
      · rintro ⟨h0, h2⟩
        rcases lt_or_gt_of_ne hs with hlt | hgt
        · exact Or.inl ⟨h0, hlt⟩
        · exact Or.inr ⟨hgt, h2⟩
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) r₁) (Set.Ioo r₁ r₂) := by
      rw [Set.disjoint_left]; intro s h1 h2; linarith [h1.2, h2.1]
    rw [← setIntegral_congr_set hunion_ae,
      setIntegral_union hdisj measurableSet_Ioo
        (hint_s2_r2.mono_set (Ioo_subset_Ioo_right h12))
        (hint_s2_r2.mono_set (Ioo_subset_Ioo_left hx₁.le))]
  have hs_split :
      (∫ s in Set.Ioi r₁, s * radialExtendZero g s) =
        (∫ s in Set.Ioo r₁ r₂, s * radialExtendZero g s) +
          ∫ s in Set.Ioi r₂, s * radialExtendZero g s := by
    have hunion_ae : (Set.Ioo r₁ r₂ ∪ Set.Ioi r₂) =ᵐ[volume] Set.Ioi r₁ := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton r₂)] with s hs
      simp only [mem_compl_iff, mem_singleton_iff] at hs
      simp only [mem_union, mem_Ioo, mem_Ioi]
      refine ⟨?_, ?_⟩
      · rintro (⟨h1, _⟩ | h2)
        · exact h1
        · exact h12.trans_lt h2
      · intro h1
        rcases lt_or_gt_of_ne hs with hlt | hgt
        · exact Or.inl ⟨h1, hlt⟩
        · exact Or.inr hgt
    have hdisj : Disjoint (Set.Ioo r₁ r₂) (Set.Ioi r₂) := by
      rw [Set.disjoint_left]; intro s h1 h2; linarith [h1.2, mem_Ioi.mp h2]
    rw [← setIntegral_congr_set hunion_ae,
      setIntegral_union hdisj measurableSet_Ioi
        (hint_s_r1.mono_set Ioo_subset_Ioi_self)
        (hint_s_r1.mono_set (Ioi_subset_Ioi h12))]
  change -(4 * Real.pi / r₁) * (∫ s in Set.Ioo 0 r₁, s ^ 2 * radialExtendZero g s) -
      4 * Real.pi * (∫ s in Set.Ioi r₁, s * radialExtendZero g s) ≤
    -(4 * Real.pi / r₂) * (∫ s in Set.Ioo 0 r₂, s ^ 2 * radialExtendZero g s) -
      4 * Real.pi * (∫ s in Set.Ioi r₂, s * radialExtendZero g s)
  rw [hs2_split, hs_split]
  have hpi : 0 < 4 * Real.pi := by positivity
  have hterm1 : 0 ≤ (4 * Real.pi / r₁ - 4 * Real.pi / r₂) *
      (∫ s in Set.Ioo 0 r₁, s ^ 2 * radialExtendZero g s) := by
    refine mul_nonneg ?_ (setIntegral_nonneg measurableSet_Ioo fun s _ ↦
      mul_nonneg (sq_nonneg s) (hrad_nn s))
    have : 4 * Real.pi / r₂ ≤ 4 * Real.pi / r₁ :=
      div_le_div_of_nonneg_left hpi.le hx₁ h12
    linarith
  have hterm2 : 0 ≤ 4 * Real.pi *
      ((∫ s in Set.Ioo r₁ r₂, s * radialExtendZero g s) -
        r₂⁻¹ * ∫ s in Set.Ioo r₁ r₂, s ^ 2 * radialExtendZero g s) := by
    refine mul_nonneg hpi.le ?_
    rw [← integral_const_mul, ← integral_sub
      (hint_s_r1.mono_set Ioo_subset_Ioi_self)
      ((hint_s2_r2.mono_set (Ioo_subset_Ioo_left hx₁.le)).const_mul r₂⁻¹)]
    refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
    have hs_pos : 0 < s := hx₁.trans hs.1
    have hle1 : s / r₂ ≤ 1 := (div_le_one hr₂).mpr hs.2.le
    have hsub : 0 ≤ s * (1 - s / r₂) * radialExtendZero g s :=
      mul_nonneg (mul_nonneg hs_pos.le (by linarith)) (hrad_nn s)
    calc 0 ≤ s * (1 - s / r₂) * radialExtendZero g s := hsub
      _ = s * radialExtendZero g s - r₂⁻¹ * (s ^ 2 * radialExtendZero g s) := by ring
  have hterm2' : 0 ≤ 4 * Real.pi * (∫ s in Set.Ioo r₁ r₂, s * radialExtendZero g s) -
      (4 * Real.pi / r₂) * ∫ s in Set.Ioo r₁ r₂, s ^ 2 * radialExtendZero g s := by
    have heq : 4 * Real.pi * ((∫ s in Set.Ioo r₁ r₂, s * radialExtendZero g s) -
        r₂⁻¹ * ∫ s in Set.Ioo r₁ r₂, s ^ 2 * radialExtendZero g s) =
        4 * Real.pi * (∫ s in Set.Ioo r₁ r₂, s * radialExtendZero g s) -
          (4 * Real.pi / r₂) * ∫ s in Set.Ioo r₁ r₂, s ^ 2 * radialExtendZero g s := by ring
    linarith
  linarith

end NewtonTheorem

/-! ### 3. Distributional and Classical Poisson Equation `Δ U_ρ = 4π ρ` -/

section PoissonEquation

/-- **Distributional Poisson equation** `Δ U_ρ = 4π ρ`: for any `ρ ∈ L^p(B)` (`1 ≤ p`) and
any `C²` compactly supported test function `φ`, `∫ Δ φ · U_ρ = 4π ∫_B φ · ρ`. -/
theorem integral_laplacian_mul_gravPotential_extendZeroLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)))
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ x : EuclideanSpace ℝ (Fin 3), Δ φ x * gravPotential (extendZeroLp ρ) x =
      4 * Real.pi * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
        φ x * (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
  have hρ_int : Integrable (extendZeroLp ρ) volume := integrable_extendZeroLp ρ
  have hΔ_cont : Continuous (Δ φ) := hφ.continuous_laplacian
  have hΔ_supp : HasCompactSupport (Δ φ) := hφc.laplacian
  obtain ⟨R₀, hR₀⟩ := hΔ_supp.isCompact.isBounded.subset_closedBall 0
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hΔ_sub : Function.support (Δ φ) ⊆ closedBall (0 : E3) R :=
    (subset_tsupport (Δ φ)).trans (hR₀.trans (closedBall_subset_closedBall (le_max_left _ _)))
  obtain ⟨M₀, hM₀⟩ := hΔ_supp.isCompact.exists_bound_of_continuousOn hΔ_cont.continuousOn
  set M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hM : ∀ x ∈ tsupport (Δ φ), ‖Δ φ x‖ ≤ M := fun x hx ↦ (hM₀ x hx).trans (le_max_left M₀ 0)
  have hG_ball_int : IntegrableOn (TauCeti.newtonianKernel 3) (ball (0 : E3) (2 * R)) volume := by
    have hG : TauCeti.newtonianKernel 3 = fun z : E3 ↦ (4 * Real.pi * ‖z‖)⁻¹ :=
      funext TauCeti.newtonianKernel_three
    rw [hG]
    have h1 : IntegrableOn (fun z : E3 ↦ ‖z‖ ^ (-(1 : ℝ))) (ball (0 : E3) (2 * R)) volume := by
      refine (integrableOn_ball_radial_iff (φ := fun s : ℝ ↦ s ^ (-(1 : ℝ))) (R := 2 * R)).mpr ?_
      have hpow : (fun s : ℝ ↦ s ^ 2 * s ^ (-(1 : ℝ))) = fun s : ℝ ↦ s ^ (1 : ℝ) := by
        ext s
        rw [Real.rpow_neg_one, Real.rpow_one]
        by_cases hs : s = 0
        · subst hs; simp
        · field_simp [hs]
      rw [hpow]
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    refine IntegrableOn.congr_fun (h1.const_mul (4 * Real.pi)⁻¹) (fun z _ ↦ ?_) measurableSet_ball
    rw [Real.rpow_neg_one]
    ring
  set C_G : ℝ := ∫ z in ball (0 : E3) (2 * R), TauCeti.newtonianKernel 3 z
  have hG_meas : Measurable (TauCeti.newtonianKernel 3) := by
    have hG : TauCeti.newtonianKernel 3 = fun z : E3 ↦ (4 * Real.pi * ‖z‖)⁻¹ :=
      funext TauCeti.newtonianKernel_three
    rw [hG]; fun_prop
  have hρ_snd : AEStronglyMeasurable (fun p : E3 × E3 ↦ extendZeroLp ρ p.2) (volume.prod volume) :=
    hρ_int.aestronglyMeasurable.comp_quasiMeasurePreserving
      MeasureTheory.Measure.quasiMeasurePreserving_snd
  have hprod_meas : AEStronglyMeasurable (fun p : E3 × E3 ↦
      Δ φ p.1 * (TauCeti.newtonianKernel 3 (p.1 - p.2) * extendZeroLp ρ p.2))
      (volume.prod volume) :=
    ((hΔ_cont.comp continuous_fst).aestronglyMeasurable.mul
      (((hG_meas.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable).mul hρ_snd))
  have hinner_aem : AEStronglyMeasurable
      (fun y : E3 ↦ ∫ x : E3, ‖Δ φ x * (TauCeti.newtonianKernel 3 (x - y) * extendZeroLp ρ y)‖)
      volume := by
    have hrew : (fun y : E3 ↦
        ∫ x : E3, ‖Δ φ x * (TauCeti.newtonianKernel 3 (x - y) * extendZeroLp ρ y)‖) =
        fun y : E3 ↦ |extendZeroLp ρ y| *
          ∫ x : E3, ‖Δ φ x * TauCeti.newtonianKernel 3 (x - y)‖ := by
      ext y
      have hfn : (fun x : E3 ↦
          ‖Δ φ x * (TauCeti.newtonianKernel 3 (x - y) * extendZeroLp ρ y)‖) =
          fun x : E3 ↦ |extendZeroLp ρ y| * ‖Δ φ x * TauCeti.newtonianKernel 3 (x - y)‖ := by
        ext x
        simp only [norm_mul, Real.norm_eq_abs]
        ring
      rw [hfn, integral_const_mul]
    rw [hrew]
    have hker_sm : StronglyMeasurable fun p : E3 × E3 ↦
        ‖Δ φ p.1 * TauCeti.newtonianKernel 3 (p.1 - p.2)‖ :=
      (((hΔ_cont.comp continuous_fst).measurable.mul
        (hG_meas.comp (measurable_fst.sub measurable_snd))).norm).stronglyMeasurable
    exact hρ_int.norm.aestronglyMeasurable.mul hker_sm.integral_prod_left'.aestronglyMeasurable
  have hprod_int : Integrable (fun p : E3 × E3 ↦
      Δ φ p.1 * (TauCeti.newtonianKernel 3 (p.1 - p.2) * extendZeroLp ρ p.2))
      (volume.prod volume) := by
    rw [integrable_prod_iff' hprod_meas]
    refine ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
    · by_cases hy : y ∈ ball (0 : E3) 1
      · have hsub : closedBall (0 : E3) R ⊆ (fun x : E3 ↦ x - y) ⁻¹' ball (0 : E3) (2 * R) := by
          intro x hx
          simp only [mem_preimage, mem_ball_zero_iff]
          have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
          have h1 : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
          have h1R : (1 : ℝ) ≤ R := le_max_right _ _
          have htri : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
          linarith
        have hG_x : IntegrableOn (fun x : E3 ↦ TauCeti.newtonianKernel 3 (x - y))
            (closedBall (0 : E3) R) volume := by
          have hmp : MeasurePreserving (fun x : E3 ↦ x - y) volume volume :=
            measurePreserving_sub_right volume y
          exact ((hmp.integrableOn_comp_preimage
            (Homeomorph.subRight y).measurableEmbedding).mpr hG_ball_int).mono_set hsub
        refine (IntegrableOn.integrable_indicator
          (hG_x.norm.const_mul (M * |extendZeroLp ρ y|)) measurableSet_closedBall).mono'
          ?_ (ae_of_all _ fun x ↦ ?_)
        · exact (hΔ_cont.aestronglyMeasurable.mul
            ((hG_meas.comp (measurable_id.sub measurable_const)).aestronglyMeasurable.mul
              (aestronglyMeasurable_const :
                AEStronglyMeasurable (fun _ : E3 ↦ extendZeroLp ρ y) volume)))
        · by_cases hx : x ∈ closedBall (0 : E3) R
          · rw [Set.indicator_of_mem hx, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            by_cases hΔ0 : Δ φ x = 0
            · rw [hΔ0, abs_zero, zero_mul]; positivity
            · have hMx : |Δ φ x| ≤ M := hM x (subset_tsupport (Δ φ) hΔ0)
              calc |Δ φ x| * (|TauCeti.newtonianKernel 3 (x - y)| * |extendZeroLp ρ y|)
                  ≤ M * (|TauCeti.newtonianKernel 3 (x - y)| * |extendZeroLp ρ y|) :=
                    mul_le_mul_of_nonneg_right hMx (by positivity)
                _ = M * |extendZeroLp ρ y| * ‖TauCeti.newtonianKernel 3 (x - y)‖ := by
                    rw [Real.norm_eq_abs]; ring
          · have hΔ0 : Δ φ x = 0 := by by_contra h0; exact hx (hΔ_sub h0)
            simp [hΔ0, Set.indicator_of_notMem hx]
      · have hρ0 : extendZeroLp ρ y = 0 := extendZeroLp_of_notMem_ball ρ hy
        simp [hρ0]
    · refine (hρ_int.norm.const_mul (M * C_G)).mono' hinner_aem (ae_of_all _ fun y ↦ ?_)
      by_cases hy : y ∈ ball (0 : E3) 1
      · have hsub : closedBall (0 : E3) R ⊆ (fun x : E3 ↦ x - y) ⁻¹' ball (0 : E3) (2 * R) := by
          intro x hx
          simp only [mem_preimage, mem_ball_zero_iff]
          have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
          have h1 : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
          have h1R : (1 : ℝ) ≤ R := le_max_right _ _
          have htri : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
          linarith
        have hG_pre : IntegrableOn (fun x : E3 ↦ TauCeti.newtonianKernel 3 (x - y))
            ((fun z : E3 ↦ z - y) ⁻¹' ball (0 : E3) (2 * R)) volume :=
          ((measurePreserving_sub_right volume y).integrableOn_comp_preimage
            (Homeomorph.subRight y).measurableEmbedding).mpr hG_ball_int
        have hG_x : IntegrableOn (fun x : E3 ↦ TauCeti.newtonianKernel 3 (x - y))
            (closedBall (0 : E3) R) volume := hG_pre.mono_set hsub
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        calc ∫ x : E3, ‖Δ φ x * (TauCeti.newtonianKernel 3 (x - y) * extendZeroLp ρ y)‖
            ≤ ∫ x : E3, (closedBall (0 : E3) R).indicator
                (fun z ↦ M * |extendZeroLp ρ y| * TauCeti.newtonianKernel 3 (z - y)) x := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
                (IntegrableOn.integrable_indicator
                  (hG_x.const_mul (M * |extendZeroLp ρ y|)) measurableSet_closedBall)
                (ae_of_all _ fun x ↦ ?_)
              dsimp only
              by_cases hx : x ∈ closedBall (0 : E3) R
              · have hG_nn : 0 ≤ TauCeti.newtonianKernel 3 (x - y) := by
                  rw [TauCeti.newtonianKernel_three]; positivity
                rw [Set.indicator_of_mem hx, norm_mul, norm_mul, Real.norm_eq_abs,
                  Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hG_nn]
                by_cases hΔ0 : Δ φ x = 0
                · rw [hΔ0, abs_zero, zero_mul]; positivity
                · have hMx : |Δ φ x| ≤ M := hM x (subset_tsupport (Δ φ) hΔ0)
                  calc |Δ φ x| * (TauCeti.newtonianKernel 3 (x - y) * |extendZeroLp ρ y|)
                      ≤ M * (TauCeti.newtonianKernel 3 (x - y) * |extendZeroLp ρ y|) :=
                        mul_le_mul_of_nonneg_right hMx (by positivity)
                    _ = M * |extendZeroLp ρ y| * TauCeti.newtonianKernel 3 (x - y) := by ring
              · have hΔ0 : Δ φ x = 0 := by by_contra h0; exact hx (hΔ_sub h0)
                simp [hΔ0, Set.indicator_of_notMem hx]
          _ = M * |extendZeroLp ρ y| *
                ∫ x in closedBall (0 : E3) R, TauCeti.newtonianKernel 3 (x - y) := by
              rw [integral_indicator measurableSet_closedBall, integral_const_mul]
          _ ≤ M * |extendZeroLp ρ y| *
                ∫ x in (fun z : E3 ↦ z - y) ⁻¹' ball (0 : E3) (2 * R),
                  TauCeti.newtonianKernel 3 (x - y) := by
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hM_nonneg (abs_nonneg _))
              refine setIntegral_mono_set hG_pre
                (ae_of_all _ fun z ↦ ?_)
                (ae_of_all _ hsub)
              dsimp only
              rw [TauCeti.newtonianKernel_three]; positivity
          _ = M * C_G * ‖extendZeroLp ρ y‖ := by
              have hmp : MeasurePreserving (fun z : E3 ↦ z - y) volume volume :=
                measurePreserving_sub_right volume y
              rw [hmp.setIntegral_preimage_emb (Homeomorph.subRight y).measurableEmbedding
                (TauCeti.newtonianKernel 3) (ball (0 : E3) (2 * R)), Real.norm_eq_abs]
              dsimp [C_G]
              ring
      · have hρ0 : extendZeroLp ρ y = 0 := extendZeroLp_of_notMem_ball ρ hy
        simp [hρ0]
  have hrewrite :
      (∫ x : E3, Δ φ x * gravPotential (extendZeroLp ρ) x) =
        -(4 * Real.pi) * ∫ x : E3, ∫ y : E3,
          Δ φ x * (TauCeti.newtonianKernel 3 (x - y) * extendZeroLp ρ y) := by
    rw [← integral_const_mul]
    congr 1
    ext x
    rw [gravPotential_eq_neg_four_pi_mul_newtonianKernel_conv]
    dsimp only [MeasureTheory.convolution]
    rw [← MeasureTheory.integral_sub_left_eq_self
      (fun t : E3 ↦ ContinuousLinearMap.lsmul ℝ ℝ
        (TauCeti.newtonianKernel 3 t) (extendZeroLp ρ (x - t))) volume x]
    simp only [sub_sub_cancel, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_comm (Δ φ x), mul_assoc, ← integral_const_mul (Δ φ x)]
  rw [hrewrite, MeasureTheory.integral_integral_swap hprod_int]
  have hinner_y : ∀ y : E3,
      (∫ x : E3, Δ φ x * (TauCeti.newtonianKernel 3 (x - y) * extendZeroLp ρ y)) =
        -(φ y * extendZeroLp ρ y) := by
    intro y
    have hfac : (fun x : E3 ↦ Δ φ x * (TauCeti.newtonianKernel 3 (x - y) * extendZeroLp ρ y)) =
        fun x : E3 ↦ (Δ φ x * TauCeti.newtonianKernel 3 (x - y)) * extendZeroLp ρ y := by
      ext x; ring
    rw [hfac, integral_mul_const,
      TauCeti.integral_laplacian_mul_newtonianKernel_sub (by norm_num : (3 : ℕ) ≠ 2)
        (by norm_num : (3 : ℕ) ≠ 0) hφ hφc y]
    ring
  simp_rw [hinner_y, integral_neg, neg_mul_neg]
  congr 1
  rw [← integral_indicator measurableSet_ball]
  congr 1
  ext y
  by_cases hy : y ∈ ball (0 : E3) 1
  · simp [extendZeroLp, extendZeroBall_of_mem_ball hy, hy]
  · simp [extendZeroLp, extendZeroBall_of_notMem_ball hy, hy]

/-- **Classical Poisson equation** `Δ U_ρ = 4π ρ` on `ℝ³` for a `C²` compactly supported
density `ρ`. -/
theorem laplacian_gravPotential_of_contDiff {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hρ : ContDiff ℝ 2 ρ) (hρc : HasCompactSupport ρ) :
    ContDiff ℝ 2 (gravPotential ρ) ∧ Δ (gravPotential ρ) = (4 * Real.pi) • ρ := by
  have hfun : gravPotential ρ = (-(4 * Real.pi)) • (TauCeti.newtonianKernel 3 ⋆ ρ) := by
    ext x; exact gravPotential_eq_neg_four_pi_mul_newtonianKernel_conv ρ x
  rw [hfun]
  refine ⟨(TauCeti.contDiff_newtonianKernel_convolution hρ hρc).const_smul (-(4 * Real.pi)), ?_⟩
  ext x
  have hcd := (TauCeti.contDiff_newtonianKernel_convolution hρ hρc).contDiffAt (x := x)
  rw [laplacian_smul (-(4 * Real.pi)) hcd,
    TauCeti.laplacian_newtonianKernel_convolution (by norm_num : (3 : ℕ) ≠ 2)
      (by norm_num : (3 : ℕ) ≠ 0) hρ hρc]
  simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

end PoissonEquation

end Papers.arxiv_2412_01544
