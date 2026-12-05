module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Luis Acosta Babb, "Exploring Convexity
   in Normed Spaces", arXiv:2405.13463, https://arxiv.org/abs/2405.13463. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero

import PaperLib.Analysis.Sobolev.Duality.Riesz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Duality, Bidual Embedding, and Riesz Representation

This module formalizes the dual-space preliminaries, Theorem 10 (Riesz Representation Theorem),
and Example 11 (weak solution of `-u'' + u = f` on `(0, 1)`) from Section 2 of Ryan L. Acosta Babb,
*Exploring Convexity in Normed Spaces* (`arXiv:2405.13463v1`).

## Main declarations

* `Papers.«arxiv-2405.13463».linearMap_continuous_iff_bounded_on_closedBall`,
  `Papers.«arxiv-2405.13463».strongDual_norm_eq_sSup_sphere`,
  `Papers.«arxiv-2405.13463».inclusionInDoubleDual_isometry`: continuity vs. boundedness on the
  closed unit ball, sphere norm formula, and isometric canonical bidual embedding.
* `Papers.«arxiv-2405.13463».riesz_representation`: Theorem 10 (Riesz Representation Theorem in a
  Hilbert space over `𝕜 = ℝ` or `ℂ`).
* `Papers.«arxiv-2405.13463».UnitIntervalOpens`,
  `Papers.«arxiv-2405.13463».coe_unitIntervalOpens`,
  `Papers.«arxiv-2405.13463».H01UnitInterval`,
  `Papers.«arxiv-2405.13463».h01_inner_eq`,
  `Papers.«arxiv-2405.13463».ode_classical_implies_weak`,
  `Papers.«arxiv-2405.13463».contDiffZeroToH01`,
  `Papers.«arxiv-2405.13463».value_contDiffZeroToH01_ae`,
  `Papers.«arxiv-2405.13463».gradient_contDiffZeroToH01_ae`,
  `Papers.«arxiv-2405.13463».ode_weak_rhs_cauchy_schwarz_bound`,
  `Papers.«arxiv-2405.13463».existsUnique_ode_weakSolution`: Example 11, weak formulation and
  existence/uniqueness of weak solutions to `-u'' + u = f`, `u(0) = u(1) = 0`, in `H_0^1(0, 1)`.

## Source correspondence

* Dual and double-dual preliminaries (`exploring_convexity.tex`, L254–270, L522–530):
  `linearMap_continuous_iff_bounded_on_closedBall`, `strongDual_norm_eq_sSup_sphere`,
  `inclusionInDoubleDual_isometry`.
* Theorem 10 (`exploring_convexity.tex`, L282–287): `riesz_representation`.
* Example 11 (`exploring_convexity.tex`, L292–329): `UnitIntervalOpens`, `coe_unitIntervalOpens`,
  `H01UnitInterval`, `h01_inner_eq`, `ode_classical_implies_weak`, `contDiffZeroToH01`,
  `value_contDiffZeroToH01_ae`, `gradient_contDiffZeroToH01_ae`,
  `ode_weak_rhs_cauchy_schwarz_bound`, `existsUnique_ode_weakSolution`.
-/

public section

namespace Papers.arxiv_2405_13463

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

section DualAndBidualBasics

/-- A linear functional `f : X →ₗ[𝕜] 𝕜` on a normed space over `𝕜` (`ℝ` or `ℂ`) is continuous
if and only if it is bounded on the closed unit ball `Metric.closedBall (0 : X) 1`. -/
theorem linearMap_continuous_iff_bounded_on_closedBall {𝕜 X : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (f : X →ₗ[𝕜] 𝕜) :
    Continuous f ↔ Bornology.IsBounded (f '' Metric.closedBall (0 : X) 1) := by
  constructor
  · intro hf
    let g : StrongDual 𝕜 X := ⟨f, hf⟩
    refine (Metric.isBounded_iff.2 ⟨2 * ‖g‖, ?_⟩)
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    rw [dist_eq_norm, ← map_sub]
    calc
      ‖f (x - y)‖ = ‖g (x - y)‖ := rfl
      _ ≤ ‖g‖ * ‖x - y‖ := g.le_opNorm _
      _ ≤ ‖g‖ * (‖x‖ + ‖y‖) := by gcongr; exact norm_sub_le x y
      _ ≤ ‖g‖ * (1 + 1) := by gcongr
      _ = 2 * ‖g‖ := by ring
  · intro hb
    obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (0 : 𝕜) |>.1 hb
    have hC0 : 0 ≤ C := by
      have h0 : f 0 ∈ Metric.closedBall (0 : 𝕜) C := hC ⟨0, by simp, rfl⟩
      simpa [Metric.mem_closedBall] using h0
    refine AddMonoidHomClass.continuous_of_bound f C fun x ↦ ?_
    rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hxpos
    · have hfx : f x = 0 := by
        by_contra hne
        have hpos : 0 < ‖f x‖ := norm_pos_iff.2 hne
        obtain ⟨n, hn⟩ := exists_nat_gt (C / ‖f x‖)
        have hlt : C < (n : ℝ) * ‖f x‖ := (div_lt_iff₀ hpos).1 hn
        have hmem : (n : 𝕜) • x ∈ Metric.closedBall (0 : X) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, ← hx0, mul_zero]
          exact zero_le_one
        have hle := hC ⟨(n : 𝕜) • x, hmem, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right, map_smul, smul_eq_mul, norm_mul,
          RCLike.norm_natCast] at hle
        exact not_lt_of_ge hle hlt
      rw [hfx, norm_zero, ← hx0, mul_zero]
    · set c : 𝕜 := ((‖x‖⁻¹ : ℝ) : 𝕜)
      have hc : c • x ∈ Metric.closedBall (0 : X) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, RCLike.norm_ofReal,
          abs_of_nonneg (inv_nonneg.2 hxpos.le), inv_mul_cancel₀ hxpos.ne']
      have hle := hC ⟨c • x, hc, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, map_smul, smul_eq_mul, norm_mul,
        RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hxpos.le), inv_mul_le_iff₀ hxpos] at hle
      rwa [mul_comm ‖x‖] at hle

/-- The operator norm of a bounded linear functional `f : StrongDual 𝕜 X` (`𝕜 = ℝ` or `ℂ`) equals
the supremum of `‖f x‖` over the unit sphere `Metric.sphere (0 : X) 1`. -/
theorem strongDual_norm_eq_sSup_sphere {𝕜 X : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (f : StrongDual 𝕜 X) :
    ‖f‖ = sSup ((fun x : X ↦ ‖f x‖) '' Metric.sphere (0 : X) 1) := by
  let S : Set ℝ := (fun x : X ↦ ‖f x‖) '' Metric.sphere (0 : X) 1
  have hbdd : BddAbove S := by
    refine ⟨‖f‖, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right] at hx
    simpa [hx] using f.le_opNorm x
  have hnonneg : 0 ≤ sSup S := Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg _)
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound f hnonneg fun x ↦ ?_
    rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hxpos
    · have hle : ‖f x‖ ≤ 0 := by simpa [← hx0] using f.le_opNorm x
      have h0 : ‖f x‖ = 0 := le_antisymm hle (norm_nonneg _)
      rw [h0, ← hx0, mul_zero]
    · set u : X := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
      have hu : u ∈ Metric.sphere (0 : X) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, RCLike.norm_ofReal,
          abs_of_nonneg (inv_nonneg.2 hxpos.le), inv_mul_cancel₀ hxpos.ne']
      have hle : ‖f u‖ ≤ sSup S := le_csSup hbdd ⟨u, hu, rfl⟩
      rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hxpos.le),
        inv_mul_le_iff₀ hxpos, mul_comm ‖x‖] at hle
      exact hle
  · by_cases hne : S.Nonempty
    · refine csSup_le hne ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [Metric.mem_sphere, dist_zero_right] at hx
      simpa [hx] using f.le_opNorm x
    · change sSup S ≤ ‖f‖
      rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
      exact norm_nonneg f

/-- The canonical evaluation map `NormedSpace.inclusionInDoubleDual 𝕜 X` into `X**` is a linear
isometry (hence injective when `X` is a normed space). -/
theorem inclusionInDoubleDual_isometry {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    Isometry (NormedSpace.inclusionInDoubleDual 𝕜 X) ∧
      Function.Injective (NormedSpace.inclusionInDoubleDual 𝕜 X) := by
  have hiso : Isometry (NormedSpace.inclusionInDoubleDual 𝕜 X) :=
    (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := X)).isometry
  exact ⟨hiso, hiso.injective⟩

end DualAndBidualBasics

section RieszRepresentation

/-- **Theorem 10 (Riesz Representation Theorem).** Let `H` be a Hilbert space over `𝕜 = ℝ` or `ℂ`
and `T : StrongDual 𝕜 H` a bounded linear functional. Then there is a unique vector `u : H` such
that `T v = ⟪u, v⟫_𝕜` for all `v : H`, and moreover `‖T‖ = ‖u‖`. -/
theorem riesz_representation {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (T : StrongDual 𝕜 H) :
    ∃! u : H, (∀ v : H, T v = ⟪u, v⟫_𝕜) ∧ ‖T‖ = ‖u‖ := by
  let u : H := (InnerProductSpace.toDual 𝕜 H).symm T
  refine ⟨u, ⟨fun v ↦ (InnerProductSpace.toDual_symm_apply (x := v) (y := T)).symm, ?_⟩, ?_⟩
  · simp [u]
  · rintro w ⟨hw, _⟩
    apply (InnerProductSpace.toDual 𝕜 H).injective
    ext v
    rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply]
    dsimp [u]
    rw [InnerProductSpace.toDual_symm_apply]
    exact (hw v).symm

end RieszRepresentation

section DirichletODEExample

/-- Open unit interval `(0, 1)` as an `Opens ℝ`. -/
@[expose] def UnitIntervalOpens : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩

/-- Coercion of `UnitIntervalOpens` to `Set ℝ` is `Set.Ioo 0 1`. -/
theorem coe_unitIntervalOpens : (UnitIntervalOpens : Set ℝ) = Set.Ioo (0 : ℝ) 1 := rfl

private lemma integral_unitIntervalOpens_eq_Ioo (g : ℝ → ℝ) :
    (∫ x in (UnitIntervalOpens : Set ℝ), g x) = ∫ x in Set.Ioo (0 : ℝ) 1, g x := by
  rw [coe_unitIntervalOpens]

/-- The Sobolev space `H₀¹(0, 1) = W^{1,2}_0((0, 1), volume)` for the boundary-value ODE
`-u'' + u = f`, `u(0) = u(1) = 0`. -/
abbrev H01UnitInterval : Type := TauCeti.W1p0 (volume : Measure ℝ) UnitIntervalOpens 2

section H01Inner

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- The inner product on `H01UnitInterval` agrees with `∫₀¹ (u' v' + u v)`. -/
theorem h01_inner_eq (u v : H01UnitInterval) :
    ⟪u, v⟫_ℝ =
      (∫ x in Set.Ioo (0 : ℝ) 1,
          TauCeti.W1p.value (u : TauCeti.W1p volume UnitIntervalOpens 2) x *
            TauCeti.W1p.value (v : TauCeti.W1p volume UnitIntervalOpens 2) x) +
        ∫ x in Set.Ioo (0 : ℝ) 1,
          TauCeti.W1p.gradient (u : TauCeti.W1p volume UnitIntervalOpens 2) x *
            TauCeti.W1p.gradient (v : TauCeti.W1p volume UnitIntervalOpens 2) x := by
  have h := TauCeti.W1p0.inner_eq_setIntegral u v
  rw [integral_unitIntervalOpens_eq_Ioo, integral_unitIntervalOpens_eq_Ioo] at h
  rw [h]
  congr 2
  ext x
  simp [RCLike.inner_apply, mul_comm]

end H01Inner

/-- Classical-to-weak integration by parts for Example 11: if `u ∈ C²[0, 1]` solves
`-u'' + u = f` on `[0, 1]` and `φ ∈ C¹[0, 1]` vanishes at `0` and `1`, then
`∫₀¹ (u' φ' + u φ) = ∫₀¹ f φ`. -/
theorem ode_classical_implies_weak {u φ f : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.Icc 0 1)) (hφ : ContDiffOn ℝ 1 φ (Set.Icc 0 1))
    (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 0)
    (hode : ∀ x ∈ Set.Ioo (0 : ℝ) 1, -deriv (deriv u) x + u x = f x) :
    ∫ x in (0 : ℝ)..1, (deriv u x * deriv φ x + u x * φ x) =
      ∫ x in (0 : ℝ)..1, f x * φ x := by
  let u' : ℝ → ℝ := fun x ↦ derivWithin u (Set.Icc 0 1) x
  let u'' : ℝ → ℝ := fun x ↦ derivWithin u' (Set.Icc 0 1) x
  let φ' : ℝ → ℝ := fun x ↦ derivWithin φ (Set.Icc 0 1) x
  have huniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hu1 : ContDiffOn ℝ 1 (fderivWithin ℝ u (Set.Icc 0 1)) (Set.Icc 0 1) :=
    hu.fderivWithin huniq (by norm_num)
  have hu'Cont : ContinuousOn u' (Set.Icc 0 1) := by
    have hcont := hu1.continuousOn
    have hderiv : u' = fun x ↦ (fderivWithin ℝ u (Set.Icc 0 1) x) 1 := by
      ext x
      simp [u', derivWithin]
    rw [hderiv]
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous).comp_continuousOn hcont
  have hu''Cont : ContinuousOn u'' (Set.Icc 0 1) := by
    have hcont1 : ContDiffOn ℝ 1 u' (Set.Icc 0 1) := by
      have hderiv : u' = fun x ↦ (fderivWithin ℝ u (Set.Icc 0 1) x) 1 := by
        ext x
        simp [u', derivWithin]
      rw [hderiv]
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn hu1
    have hfd := hcont1.continuousOn_fderivWithin huniq le_rfl
    have hderiv2 : u'' = fun x ↦ (fderivWithin ℝ u' (Set.Icc 0 1) x) 1 := by
      ext x
      simp [u'', derivWithin]
    rw [hderiv2]
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous).comp_continuousOn hfd
  have hφ1f : ContinuousOn (fderivWithin ℝ φ (Set.Icc 0 1)) (Set.Icc 0 1) :=
    hφ.continuousOn_fderivWithin huniq le_rfl
  have hφ'Cont : ContinuousOn φ' (Set.Icc 0 1) := by
    have hderiv : φ' = fun x ↦ (fderivWithin ℝ φ (Set.Icc 0 1) x) 1 := by
      ext x
      simp [φ', derivWithin]
    rw [hderiv]
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous).comp_continuousOn hφ1f
  have hu'Deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt u' (u'' x) x := by
    intro x hx
    have hdiff : DifferentiableOn ℝ u' (Set.Icc 0 1) := by
      have hcont1 : ContDiffOn ℝ 1 u' (Set.Icc 0 1) := by
        have hderiv : u' = fun x ↦ (fderivWithin ℝ u (Set.Icc 0 1) x) 1 := by
          ext y
          simp [u', derivWithin]
        rw [hderiv]
        exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn hu1
      exact hcont1.differentiableOn one_ne_zero
    exact ((hdiff x (Set.Ioo_subset_Icc_self hx)).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)
  have hφDeriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (φ' x) x := fun x hx ↦
    ((hφ.differentiableOn one_ne_zero x (Set.Ioo_subset_Icc_self hx)).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)
  have hu'Int : IntervalIntegrable u'' volume 0 1 :=
    hu''Cont.intervalIntegrable_of_Icc zero_le_one
  have hφ'Int : IntervalIntegrable φ' volume 0 1 :=
    hφ'Cont.intervalIntegrable_of_Icc zero_le_one
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := 0) (b := 1)
    (by simpa [Set.uIcc_of_le zero_le_one] using hu'Cont)
    (by simpa [Set.uIcc_of_le zero_le_one] using hφ.continuousOn)
    (by simpa using hu'Deriv)
    (by simpa using hφDeriv)
    hu'Int hφ'Int
  rw [hφ1, hφ0, mul_zero, mul_zero, sub_zero, zero_sub] at hibp
  have hEqOn : Set.EqOn (fun x ↦ deriv u x * deriv φ x + u x * φ x)
      (fun x ↦ u' x * φ' x + u x * φ x) (Set.Ioo 0 1) := by
    intro x hx
    dsimp only
    have h1 : u' x = deriv u x := by
      dsimp [u']
      exact derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
    have h2 : φ' x = deriv φ x := by
      dsimp [φ']
      exact derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
    rw [h1, h2]
  have hEqOnRhs : Set.EqOn (fun x ↦ -u'' x * φ x + u x * φ x)
      (fun x ↦ f x * φ x) (Set.Ioo 0 1) := by
    intro x hx
    dsimp only
    have hu'eq : Set.EqOn u' (deriv u) (Set.Ioo 0 1) := fun y hy ↦
      derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
    have hu''eq : u'' x = deriv (deriv u) x := by
      have h1 : u'' x = deriv u' x := by
        dsimp [u'']
        exact derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
      rw [h1, Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2)
        hu'eq)]
    rw [hu''eq]
    linear_combination (φ x) * hode x hx
  have hInt1 : IntervalIntegrable (fun x ↦ u' x * φ' x) volume 0 1 :=
    (hu'Cont.mul hφ'Cont).intervalIntegrable_of_Icc zero_le_one
  have hInt2 : IntervalIntegrable (fun x ↦ u x * φ x) volume 0 1 :=
    (hu.continuousOn.mul hφ.continuousOn).intervalIntegrable_of_Icc zero_le_one
  have hInt3 : IntervalIntegrable (fun x ↦ u'' x * φ x) volume 0 1 :=
    (hu''Cont.mul hφ.continuousOn).intervalIntegrable_of_Icc zero_le_one
  calc
    ∫ x in (0 : ℝ)..1, (deriv u x * deriv φ x + u x * φ x)
        = ∫ x in (0 : ℝ)..1, (u' x * φ' x + u x * φ x) := by
          rw [intervalIntegral.integral_of_le zero_le_one,
            intervalIntegral.integral_of_le zero_le_one,
            integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
          exact setIntegral_congr_fun measurableSet_Ioo hEqOn
    _ = (∫ x in (0 : ℝ)..1, u' x * φ' x) + ∫ x in (0 : ℝ)..1, u x * φ x :=
          intervalIntegral.integral_add hInt1 hInt2
    _ = -(∫ x in (0 : ℝ)..1, u'' x * φ x) + ∫ x in (0 : ℝ)..1, u x * φ x := by rw [hibp]
    _ = ∫ x in (0 : ℝ)..1, (-u'' x * φ x + u x * φ x) := by
          rw [← intervalIntegral.integral_neg]
          have hneg : ∫ x in (0 : ℝ)..1, (-u'' x * φ x + u x * φ x) =
              (∫ x in (0 : ℝ)..1, -(u'' x * φ x)) + ∫ x in (0 : ℝ)..1, u x * φ x := by
            convert intervalIntegral.integral_add hInt3.neg hInt2 using 2
            ext x
            simp [neg_mul]
          exact hneg.symm
    _ = ∫ x in (0 : ℝ)..1, f x * φ x := by
          rw [intervalIntegral.integral_of_le zero_le_one,
            intervalIntegral.integral_of_le zero_le_one,
            integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
          exact setIntegral_congr_fun measurableSet_Ioo hEqOnRhs

/-- Auxiliary existence of an `H₀¹(0, 1)` representative for `φ ∈ C¹[0, 1]` vanishing at the
endpoints `0` and `1`. -/
lemma exists_h01_of_contDiffOn {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Set.Icc 0 1)) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 0) :
    ∃ v : H01UnitInterval,
      (TauCeti.W1p.value (v : TauCeti.W1p volume UnitIntervalOpens 2) =ᵐ[volume.restrict
        (Set.Ioo 0 1)] φ) ∧
      (TauCeti.W1p.gradient (v : TauCeti.W1p volume UnitIntervalOpens 2) =ᵐ[volume.restrict
        (Set.Ioo 0 1)] deriv φ) := by
  have huniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hφ_open : ContDiffOn ℝ 1 φ (UnitIntervalOpens : Set ℝ) := by
    rw [coe_unitIntervalOpens]
    exact hφ.mono Set.Ioo_subset_Icc_self
  have hval_lp : MemLp φ 2 (volume.restrict (UnitIntervalOpens : Set ℝ)) := by
    rw [coe_unitIntervalOpens]
    exact hφ.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Set.Ioo_subset_Icc_self 2
  let φ' : ℝ → ℝ := fun x ↦ derivWithin φ (Set.Icc 0 1) x
  have hφ'Cont : ContinuousOn φ' (Set.Icc 0 1) := by
    have hfd := hφ.continuousOn_fderivWithin huniq le_rfl
    have hderiv : φ' = fun x ↦ (fderivWithin ℝ φ (Set.Icc 0 1) x) 1 := by
      ext x
      simp [φ', derivWithin]
    rw [hderiv]
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous).comp_continuousOn hfd
  have hφ'_lp : MemLp φ' 2 (volume.restrict (UnitIntervalOpens : Set ℝ)) := by
    rw [coe_unitIntervalOpens]
    exact hφ'Cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Set.Ioo_subset_Icc_self 2
  have hae_grad : φ' =ᵐ[volume.restrict (UnitIntervalOpens : Set ℝ)] _root_.gradient φ := by
    rw [coe_unitIntervalOpens]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hdw : φ' x = deriv φ x := derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
    simp [hdw, gradient_eq_deriv]
  have hgrad_lp : MemLp (_root_.gradient φ) 2 (volume.restrict (UnitIntervalOpens : Set ℝ)) :=
    hφ'_lp.ae_eq hae_grad
  obtain ⟨u, hu_val, hu_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn hφ_open hval_lp hgrad_lp
  have hbdd : Bornology.IsBounded (UnitIntervalOpens : Set ℝ) := by
    rw [coe_unitIntervalOpens]
    exact Metric.isBounded_Ioo (0 : ℝ) 1
  have hcont_cl : ContinuousOn φ (closure (UnitIntervalOpens : Set ℝ)) := by
    rw [coe_unitIntervalOpens, closure_Ioo zero_ne_one]
    exact hφ.continuousOn
  have hu_mem : u ∈ TauCeti.w1p0Submodule volume UnitIntervalOpens 2 := by
    refine TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (mu := volume)
      (Omega := UnitIntervalOpens) (p := 2) (by norm_num) hbdd hcont_cl (fun x hx ↦ ?_) hu_val
    rw [coe_unitIntervalOpens, frontier_Ioo zero_lt_one] at hx
    rcases hx with rfl | rfl <;> assumption
  refine ⟨⟨u, hu_mem⟩, ?_, ?_⟩
  · rw [← coe_unitIntervalOpens]
    exact hu_val
  · rw [← coe_unitIntervalOpens]
    refine hu_grad.trans ?_
    rw [coe_unitIntervalOpens]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x _
    simp [gradient_eq_deriv]

/-- Canonical embedding of `φ ∈ C¹[0, 1]` vanishing at `0` and `1` (in particular `φ ∈ C₀²[0, 1]`)
into `H01UnitInterval`. -/
noncomputable def contDiffZeroToH01 {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Set.Icc 0 1)) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 0) :
    H01UnitInterval :=
  (exists_h01_of_contDiffOn hφ hφ0 hφ1).choose

/-- The value component of `contDiffZeroToH01` agrees a.e. on `(0, 1)` with `φ`. -/
theorem value_contDiffZeroToH01_ae {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Set.Icc 0 1)) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 0) :
    TauCeti.W1p.value (contDiffZeroToH01 hφ hφ0 hφ1 : TauCeti.W1p volume UnitIntervalOpens 2)
      =ᵐ[volume.restrict (Set.Ioo 0 1)] φ :=
  (exists_h01_of_contDiffOn hφ hφ0 hφ1).choose_spec.1

/-- The weak gradient of `contDiffZeroToH01` agrees a.e. on `(0, 1)` with `deriv φ`. -/
theorem gradient_contDiffZeroToH01_ae {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Set.Icc 0 1)) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 0) :
    TauCeti.W1p.gradient (contDiffZeroToH01 hφ hφ0 hφ1 : TauCeti.W1p volume UnitIntervalOpens 2)
      =ᵐ[volume.restrict (Set.Ioo 0 1)] deriv φ :=
  (exists_h01_of_contDiffOn hφ hφ0 hφ1).choose_spec.2

section ODEWeakExistence

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- Cauchy–Schwarz bound for the right-hand side functional `v ↦ ∫₀¹ f v` of `-u'' + u = f` on
`H₀¹(0, 1)`. -/
theorem ode_weak_rhs_cauchy_schwarz_bound
    (f : Lp ℝ 2 (volume.restrict (UnitIntervalOpens : Set ℝ))) (v : H01UnitInterval) :
    |∫ x in Set.Ioo (0 : ℝ) 1,
        f x * TauCeti.W1p.value (v : TauCeti.W1p volume UnitIntervalOpens 2) x| ≤
      ‖f‖ * ‖v‖ := by
  let valV : Lp ℝ 2 (volume.restrict (UnitIntervalOpens : Set ℝ)) := TauCeti.W1p0.valueL v
  have hdual :
      MeasureTheory.Lp.toDual ℝ (volume.restrict (UnitIntervalOpens : Set ℝ)) 2 2 f valV =
        ∫ x in Set.Ioo (0 : ℝ) 1,
          f x * TauCeti.W1p.value (v : TauCeti.W1p volume UnitIntervalOpens 2) x := by
    rw [MeasureTheory.Lp.toDual_apply]
    dsimp [valV]
    rw [TauCeti.W1p0.valueL_apply, integral_unitIntervalOpens_eq_Ioo]
  have hle1 : |MeasureTheory.Lp.toDual ℝ (volume.restrict (UnitIntervalOpens : Set ℝ))
      2 2 f valV| ≤ ‖f‖ * ‖valV‖ := by
    let Λ := MeasureTheory.Lp.toDual ℝ (volume.restrict (UnitIntervalOpens : Set ℝ)) 2 2 f
    have hnorm : ‖Λ‖ = ‖f‖ :=
      (MeasureTheory.Lp.toDual ℝ (volume.restrict (UnitIntervalOpens : Set ℝ)) 2 2).norm_map f
    calc
      |Λ valV| = ‖Λ valV‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖Λ‖ * ‖valV‖ := Λ.le_opNorm valV
      _ = ‖f‖ * ‖valV‖ := by rw [hnorm]
  have hle2 : ‖valV‖ ≤ ‖v‖ := by
    have h := TauCeti.W1p.norm_value_le (v : TauCeti.W1p volume UnitIntervalOpens 2)
    dsimp [valV]
    rw [TauCeti.W1p0.valueL_apply]
    exact h
  calc
    |∫ x in Set.Ioo (0 : ℝ) 1,
        f x * TauCeti.W1p.value (v : TauCeti.W1p volume UnitIntervalOpens 2) x|
        = |MeasureTheory.Lp.toDual ℝ (volume.restrict (UnitIntervalOpens : Set ℝ)) 2 2 f valV| :=
          hdual.symm ▸ rfl
    _ ≤ ‖f‖ * ‖valV‖ := hle1
    _ ≤ ‖f‖ * ‖v‖ := mul_le_mul_of_nonneg_left hle2 (norm_nonneg f)

/-- **Example 11 (Weak solution of `-u'' + u = f` on `[0, 1]`).** For any `f ∈ L²(0, 1)` (in
particular for `f ∈ C²[0, 1]`), there exists a unique weak solution `u ∈ H01UnitInterval`
satisfying `⟪u, v⟫ = ∫₀¹ f v` for all `v ∈ H01UnitInterval` — equivalently,
`∫₀¹ (u' v' + u v) = ∫₀¹ f v` for all `v ∈ H₀¹(0, 1)`, and hence for every `φ ∈ C²[0, 1]` with
`φ(0) = φ(1) = 0`. -/
theorem existsUnique_ode_weakSolution
    (f : Lp ℝ 2 (volume.restrict (UnitIntervalOpens : Set ℝ))) :
    ∃! u : H01UnitInterval,
      (∀ v : H01UnitInterval,
        (∫ x in Set.Ioo (0 : ℝ) 1,
            TauCeti.W1p.value (u : TauCeti.W1p volume UnitIntervalOpens 2) x *
              TauCeti.W1p.value (v : TauCeti.W1p volume UnitIntervalOpens 2) x) +
          (∫ x in Set.Ioo (0 : ℝ) 1,
            TauCeti.W1p.gradient (u : TauCeti.W1p volume UnitIntervalOpens 2) x *
              TauCeti.W1p.gradient (v : TauCeti.W1p volume UnitIntervalOpens 2) x) =
          ∫ x in Set.Ioo (0 : ℝ) 1,
            f x * TauCeti.W1p.value (v : TauCeti.W1p volume UnitIntervalOpens 2) x) ∧
      (∀ (φ : ℝ → ℝ), ContDiffOn ℝ 2 φ (Set.Icc 0 1) → φ 0 = 0 → φ 1 = 0 →
        ∫ x in (0 : ℝ)..1,
            (TauCeti.W1p.gradient (u : TauCeti.W1p volume UnitIntervalOpens 2) x * deriv φ x +
              TauCeti.W1p.value (u : TauCeti.W1p volume UnitIntervalOpens 2) x * φ x) =
          ∫ x in (0 : ℝ)..1, f x * φ x) := by
  let T : StrongDual ℝ H01UnitInterval :=
    (MeasureTheory.Lp.toDual ℝ (volume.restrict (UnitIntervalOpens : Set ℝ)) 2 2 f).comp
      TauCeti.W1p0.valueL
  have hT_apply (v : H01UnitInterval) :
      T v = ∫ x in Set.Ioo (0 : ℝ) 1,
        f x * TauCeti.W1p.value (v : TauCeti.W1p volume UnitIntervalOpens 2) x := by
    change MeasureTheory.Lp.toDual ℝ (volume.restrict (UnitIntervalOpens : Set ℝ)) 2 2 f
      (TauCeti.W1p0.valueL v) = _
    rw [MeasureTheory.Lp.toDual_apply, TauCeti.W1p0.valueL_apply, integral_unitIntervalOpens_eq_Ioo]
  let u : H01UnitInterval :=
    (TauCeti.W1p0.helmholtzRieszₗᵢ (mu := volume) (Omega := UnitIntervalOpens)).symm T
  have hu_inner (v : H01UnitInterval) : ⟪u, v⟫_ℝ = T v := by
    have hsymm := TauCeti.W1p0.helmholtzRieszₗᵢ_symm_apply
      (mu := volume) (Omega := UnitIntervalOpens) T v
    rw [← TauCeti.W1p0.helmholtzRieszₗᵢ_apply (mu := volume) (Omega := UnitIntervalOpens)] at hsymm
    change TauCeti.W1p0.helmholtzRieszₗᵢ (mu := volume) (Omega := UnitIntervalOpens) u v = T v
      at hsymm
    rw [TauCeti.W1p0.helmholtzRieszₗᵢ_def, InnerProductSpace.toDual_apply_apply] at hsymm
    exact hsymm
  refine ⟨u, ⟨fun v ↦ ?_, fun φ hφ hφ0 hφ1 ↦ ?_⟩, ?_⟩
  · rw [← h01_inner_eq u v, ← hT_apply v]
    exact hu_inner v
  · let v : H01UnitInterval := contDiffZeroToH01 (hφ.of_le (by norm_num)) hφ0 hφ1
    have hweak_v :
        (∫ x in Set.Ioo (0 : ℝ) 1,
            TauCeti.W1p.value (u : TauCeti.W1p volume UnitIntervalOpens 2) x *
              TauCeti.W1p.value (v : TauCeti.W1p volume UnitIntervalOpens 2) x) +
          (∫ x in Set.Ioo (0 : ℝ) 1,
            TauCeti.W1p.gradient (u : TauCeti.W1p volume UnitIntervalOpens 2) x *
              TauCeti.W1p.gradient (v : TauCeti.W1p volume UnitIntervalOpens 2) x) =
          ∫ x in Set.Ioo (0 : ℝ) 1,
            f x * TauCeti.W1p.value (v : TauCeti.W1p volume UnitIntervalOpens 2) x := by
      rw [← h01_inner_eq u v, ← hT_apply v]
      exact hu_inner v
    have hval :
        TauCeti.W1p.value (v : TauCeti.W1p volume UnitIntervalOpens 2)
          =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] φ :=
      value_contDiffZeroToH01_ae (hφ.of_le (by norm_num)) hφ0 hφ1
    have hgrad :
        TauCeti.W1p.gradient (v : TauCeti.W1p volume UnitIntervalOpens 2)
          =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] deriv φ :=
      gradient_contDiffZeroToH01_ae (hφ.of_le (by norm_num)) hφ0 hφ1
    have hint1 : Integrable (fun x ↦
        TauCeti.W1p.value (u : TauCeti.W1p volume UnitIntervalOpens 2) x * φ x)
        (volume.restrict (Set.Ioo 0 1)) := by
      have hmem := (TauCeti.W1p.value (v : TauCeti.W1p volume UnitIntervalOpens 2) |>
        Lp.memLp).ae_eq hval
      exact (Lp.memLp _).integrable_mul hmem
    have hint2 : Integrable (fun x ↦
        TauCeti.W1p.gradient (u : TauCeti.W1p volume UnitIntervalOpens 2) x * deriv φ x)
        (volume.restrict (Set.Ioo 0 1)) := by
      have hmem := (TauCeti.W1p.gradient (v : TauCeti.W1p volume UnitIntervalOpens 2) |>
        Lp.memLp).ae_eq hgrad
      exact (Lp.memLp _).integrable_mul hmem
    have hlhs1 :
        ∫ x in Set.Ioo (0 : ℝ) 1,
            TauCeti.W1p.value (u : TauCeti.W1p volume UnitIntervalOpens 2) x *
              TauCeti.W1p.value (v : TauCeti.W1p volume UnitIntervalOpens 2) x =
          ∫ x in Set.Ioo (0 : ℝ) 1,
            TauCeti.W1p.value (u : TauCeti.W1p volume UnitIntervalOpens 2) x * φ x :=
      integral_congr_ae (hval.mono fun x hx ↦ by dsimp only; rw [hx])
    have hlhs2 :
        ∫ x in Set.Ioo (0 : ℝ) 1,
            TauCeti.W1p.gradient (u : TauCeti.W1p volume UnitIntervalOpens 2) x *
              TauCeti.W1p.gradient (v : TauCeti.W1p volume UnitIntervalOpens 2) x =
          ∫ x in Set.Ioo (0 : ℝ) 1,
            TauCeti.W1p.gradient (u : TauCeti.W1p volume UnitIntervalOpens 2) x * deriv φ x :=
      integral_congr_ae (hgrad.mono fun x hx ↦ by dsimp only; rw [hx])
    have hrhs :
        ∫ x in Set.Ioo (0 : ℝ) 1,
            f x * TauCeti.W1p.value (v : TauCeti.W1p volume UnitIntervalOpens 2) x =
          ∫ x in Set.Ioo (0 : ℝ) 1, f x * φ x :=
      integral_congr_ae (hval.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hlhs1, hlhs2, hrhs, ← integral_add hint1 hint2] at hweak_v
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    have hswap :
        ∫ x in Set.Ioo (0 : ℝ) 1,
            (TauCeti.W1p.gradient (u : TauCeti.W1p volume UnitIntervalOpens 2) x * deriv φ x +
              TauCeti.W1p.value (u : TauCeti.W1p volume UnitIntervalOpens 2) x * φ x) =
          ∫ x in Set.Ioo (0 : ℝ) 1,
            (TauCeti.W1p.value (u : TauCeti.W1p volume UnitIntervalOpens 2) x * φ x +
              TauCeti.W1p.gradient (u : TauCeti.W1p volume UnitIntervalOpens 2) x * deriv φ x) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
      exact add_comm _ _
    exact hswap.trans hweak_v
  · rintro w ⟨hw, _⟩
    apply (TauCeti.W1p0.helmholtzRieszₗᵢ (mu := volume) (Omega := UnitIntervalOpens)).injective
    ext v
    rw [TauCeti.W1p0.helmholtzRieszₗᵢ_apply (mu := volume) (Omega := UnitIntervalOpens),
      TauCeti.W1p0.helmholtzRieszₗᵢ_def, InnerProductSpace.toDual_apply_apply, hu_inner v,
      hT_apply v, integral_unitIntervalOpens_eq_Ioo, integral_unitIntervalOpens_eq_Ioo]
    have hgrad :
        ∫ x in Set.Ioo (0 : ℝ) 1,
            ⟪TauCeti.W1p.gradient (w : TauCeti.W1p volume UnitIntervalOpens 2) x,
              TauCeti.W1p.gradient (v : TauCeti.W1p volume UnitIntervalOpens 2) x⟫_ℝ =
          ∫ x in Set.Ioo (0 : ℝ) 1,
            TauCeti.W1p.gradient (w : TauCeti.W1p volume UnitIntervalOpens 2) x *
              TauCeti.W1p.gradient (v : TauCeti.W1p volume UnitIntervalOpens 2) x := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
      simp [RCLike.inner_apply, mul_comm]
    rw [hgrad]
    exact hw v

end ODEWeakExistence

end DirichletODEExample

end Papers.arxiv_2405_13463
