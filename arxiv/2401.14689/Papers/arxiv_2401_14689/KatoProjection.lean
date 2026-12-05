module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Berti, Alberto Maspero, Paolo
   Ventura, "First isola of modulational instability of Stokes waves in deep water",
   arXiv:2401.14689, https://arxiv.org/abs/2401.14689. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Binomial
public import PaperLib.Analysis.Spectral.RieszProjection.Basic
public import PaperLib.Analysis.Spectral.RieszProjection.Decomposition
public import Papers.arxiv_2401_14689.Defs
public import Papers.arxiv_2401_14689.StokesOperators
public import Papers.arxiv_2401_14689.UnperturbedResolvent
public import Papers.arxiv_2401_14689.UnperturbedSpectrum
public import TauCeti.Analysis.Contour.Cycle.Circle
public import TauCeti.MeasureTheory.Integral.Circle.ContinuousMap

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.Analytic.Binomial

/-!
# Perturbed Resolvent, Kato Spectral Projector `P(μ, ε)`, and Transformation `U(μ, ε)`

Perturbed Neumann resolvent of `L_{μ,ε}`, Dunford–Riesz spectral projector `P(μ, ε)`
(`\label{Pproj}`), Kato similarity transformation `U(μ, ε)` (`\label{OperatorU}`), and
two-dimensional perturbed spectral subspace `V_{μ,ε}` (`\label{lem:Kato1}`) for
Berti–Maspero–Ventura (`arXiv:2401.14689`, `PD7.tex`), proved
under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_14689

open Complex Filter Metric Set TauCeti TauCeti.Contour
open scoped Topology ComplexConjugate Real

/-! ### 1. Perturbed resolvent, spectral gap cycle, and analyticity of `P` -/

/-- Unbounded operator `X →ₗ.[ℂ] X` with domain `Y` induced by `T : Y →L[ℂ] X`. -/
def LUnboundedOf (T : YSpace →L[ℂ] XSpace) : XSpace →ₗ.[ℂ] XSpace where
  domain := LinearMap.range inclYX.toLinearMap
  toFun := T.toLinearMap.comp
    (LinearEquiv.ofInjective inclYX.toLinearMap inclYX_injective).symm.toLinearMap

@[simp] theorem mem_domain_LUnboundedOf (T : YSpace →L[ℂ] XSpace) (x : XSpace) :
    x ∈ (LUnboundedOf T).domain ↔ ∃ u : YSpace, inclYX u = x := Iff.rfl

@[simp] theorem LUnboundedOf_apply (T : YSpace →L[ℂ] XSpace) (u : YSpace) :
    LUnboundedOf T ⟨inclYX u, (mem_domain_LUnboundedOf T _).2 ⟨u, rfl⟩⟩ = T u := by
  simp only [LUnboundedOf, LinearPMap.mk_apply, LinearMap.coe_comp,
    ContinuousLinearMap.coe_coe, LinearEquiv.coe_coe, Function.comp_apply]
  congr 1
  exact (LinearEquiv.ofInjective inclYX.toLinearMap inclYX_injective).symm_apply_apply u

theorem LUnbounded_eq_LUnboundedOf (S : StokesWaveFamily) (μ ε : ℝ) :
    LUnbounded S μ ε = LUnboundedOf (LOp S μ ε) := by
  refine LinearPMap.eq_of_le_of_domain_eq ⟨?_, fun x y hxy ↦ ?_⟩ (by ext x; simp)
  · intro x hx; obtain ⟨u, hu⟩ := (mem_domain_LUnbounded S μ ε x).1 hx
    exact (mem_domain_LUnboundedOf _ x).2 ⟨u, hu⟩
  · obtain ⟨u, hu⟩ := (mem_domain_LUnbounded S μ ε x.1).1 x.2
    have hx : x = ⟨inclYX u, (mem_domain_LUnbounded S μ ε _).2 ⟨u, rfl⟩⟩ := Subtype.ext hu.symm
    have hy : y = ⟨inclYX u, (mem_domain_LUnboundedOf (LOp S μ ε) _).2 ⟨u, rfl⟩⟩ :=
      Subtype.ext (hxy.symm.trans hu.symm)
    rw [hx, hy, LUnbounded_apply, LUnboundedOf_apply]

/-- Perturbed resolvent `(λ I - T)⁻¹ : X →L[ℂ] Y` via Neumann series around `L0 μ₀`. -/
def perturbedResXY_op (T : YSpace →L[ℂ] XSpace) (μ₀ : ℝ) (lam : ℂ) : XSpace →L[ℂ] YSpace :=
  (R0_XY μ₀ lam).comp (Ring.inverse (1 - (T - L0 μ₀).comp (R0_XY μ₀ lam)))
theorem perturbedResXY_op_def (T : YSpace →L[ℂ] XSpace) (μ₀ : ℝ) (lam : ℂ) :
    perturbedResXY_op T μ₀ lam =
      (R0_XY μ₀ lam).comp (Ring.inverse (1 - (T - L0 μ₀).comp (R0_XY μ₀ lam))) := by rfl
/-- Perturbed resolvent for an analytic complexified family `LC : ℂ → ℂ → (Y →L[ℂ] X)`. -/
def perturbedResXY (LC : ℂ → ℂ → (YSpace →L[ℂ] XSpace)) (μ₀ : ℝ) (μ ε lam : ℂ) :
    XSpace →L[ℂ] YSpace :=
  perturbedResXY_op (LC μ ε) μ₀ lam
theorem perturbedResXY_def (LC : ℂ → ℂ → (YSpace →L[ℂ] XSpace)) (μ₀ : ℝ) (μ ε lam : ℂ) :
    perturbedResXY LC μ₀ μ ε lam = perturbedResXY_op (LC μ ε) μ₀ lam := by rfl
theorem perturbedResXY_op_self (μ₀ : ℝ) (lam : ℂ) :
    perturbedResXY_op (L0 μ₀) μ₀ lam = R0_XY μ₀ lam := by ext x; simp [perturbedResXY_op_def]

theorem isResolventAt_LUnboundedOf (T : YSpace →L[ℂ] XSpace) {μ₀ : ℝ} {lam : ℂ}
    (hlam : ∀ j : ℤ, ∀ σ : Sign, lam ≠ I * (omegaVal j σ μ₀ : ℂ))
    (hu : IsUnit (1 - (T - L0 μ₀).comp (R0_XY μ₀ lam))) :
    (LUnboundedOf T).IsResolventAt lam (inclYX.comp (perturbedResXY_op T μ₀ lam)) := by
  let R₀ := R0_XY μ₀ lam
  let A := (T - L0 μ₀).comp R₀
  let U := Ring.inverse (1 - A)
  have hUr : (1 - A) * U = 1 := Ring.mul_inverse_cancel _ hu
  have hUl : U * (1 - A) = 1 := Ring.inverse_mul_cancel _ hu
  refine ⟨fun y ↦ (mem_domain_LUnboundedOf T _).2 ⟨perturbedResXY_op T μ₀ lam y, rfl⟩,
    fun y ↦ ?_, fun x ↦ ?_⟩
  · have hcomp : (inclYX.comp (perturbedResXY_op T μ₀ lam)) y = inclYX (R₀ (U y)) := rfl
    rw [show (⟨(inclYX.comp (perturbedResXY_op T μ₀ lam)) y, _⟩ : (LUnboundedOf T).domain) =
        ⟨inclYX (R₀ (U y)), (mem_domain_LUnboundedOf T _).2 ⟨R₀ (U y), rfl⟩⟩ from
      Subtype.ext hcomp, LUnboundedOf_apply]
    have h1 : (1 - A) (U y) = y := congrArg (fun M : XSpace →L[ℂ] XSpace ↦ M y) hUr
    calc lam • inclYX (R₀ (U y)) - T (R₀ (U y))
        = (lam • inclYX (R₀ (U y)) - L0 μ₀ (R₀ (U y))) - (T - L0 μ₀) (R₀ (U y)) := by
          simp only [sub_apply]; abel
      _ = U y - A (U y) := by rw [L0_R0_XY_eq hlam (U y)]; rfl
      _ = y := by simpa using h1
  · obtain ⟨u, huu⟩ := (mem_domain_LUnboundedOf T _).1 x.2
    obtain rfl : x = ⟨inclYX u, (mem_domain_LUnboundedOf T _).2 ⟨u, rfl⟩⟩ :=
      Subtype.ext huu.symm
    rw [LUnboundedOf_apply]
    have hA : (1 - A) (lam • inclYX u - L0 μ₀ u) = lam • inclYX u - T u := by
      have hr : A (lam • inclYX u - L0 μ₀ u) = (T - L0 μ₀) u := by
        change (T - L0 μ₀) (R₀ (lam • inclYX u - L0 μ₀ u)) = (T - L0 μ₀) u
        rw [R0_XY_L0_eq hlam u]
      simp only [sub_apply, one_apply_eq_self, hr]; abel
    have hU : U (lam • inclYX u - T u) = lam • inclYX u - L0 μ₀ u := by
      rw [← hA]; exact congrArg (fun M : XSpace →L[ℂ] XSpace ↦ M _) hUl
    change inclYX (R₀ (U (lam • inclYX u - T u))) = inclYX u
    rw [hU, R0_XY_L0_eq hlam u]

theorem resolvent_LUnboundedOf_eq (T : YSpace →L[ℂ] XSpace) {μ₀ : ℝ} {lam : ℂ}
    (hlam : ∀ j : ℤ, ∀ σ : Sign, lam ≠ I * (omegaVal j σ μ₀ : ℂ))
    (hu : IsUnit (1 - (T - L0 μ₀).comp (R0_XY μ₀ lam))) :
    (LUnboundedOf T).resolvent lam = inclYX.comp (perturbedResXY_op T μ₀ lam) :=
  LinearPMap.resolvent_eq_of_isResolventAt (isResolventAt_LUnboundedOf T hlam hu)

/-- Predicate asserting `r₀ > 0` separates `i ω_*^{(p)}` from the rest of `σ(L_{μ̄_p, 0})`
by at least `2 r₀`. -/
def IsSpectralGapRadius (p : ℕ) (r₀ : ℝ) : Prop :=
  0 < r₀ ∧ ∀ (j : ℤ) (σ : Sign), (j, σ) ≠ (kIdx p, .neg) →
    (j, σ) ≠ (kPrimeIdx p, .pos) → 2 * r₀ ≤ |omegaVal j σ (muBar p) - omegaStar p|

theorem isSpectralGapRadius_def (p : ℕ) (r₀ : ℝ) :
    IsSpectralGapRadius p r₀ ↔
      0 < r₀ ∧ ∀ (j : ℤ) (σ : Sign), (j, σ) ≠ (kIdx p, .neg) →
        (j, σ) ≠ (kPrimeIdx p, .pos) → 2 * r₀ ≤ |omegaVal j σ (muBar p) - omegaStar p| :=
  Iff.rfl

/-- Canonical spectral gap radius separating `i ω_*^{(p)}` from `σ''`. -/
def gapRadius {p : ℕ} (hp : 2 ≤ p) : ℝ := (spectral_gap hp).choose

theorem isSpectralGapRadius_gapRadius {p : ℕ} (hp : 2 ≤ p) :
    IsSpectralGapRadius p (gapRadius hp) :=
  (spectral_gap hp).choose_spec

theorem exists_isSpectralGapRadius {p : ℕ} (hp : 2 ≤ p) :
    ∃ r₀ : ℝ, IsSpectralGapRadius p r₀ :=
  ⟨gapRadius hp, isSpectralGapRadius_gapRadius hp⟩

theorem mem_resolventSet_L0_of_gap {p : ℕ} (hp : 2 ≤ p) {r₀ : ℝ} (hr₀ : IsSpectralGapRadius p r₀)
    {z : ℂ} (hz : z ∈ closedBall (I * (omegaStar p : ℂ)) r₀) (hzne : z ≠ I * (omegaStar p : ℂ))
    (j : ℤ) (σ : Sign) : z ≠ I * (omegaVal j σ (muBar p) : ℂ) := by
  intro heq
  have hdist : |omegaVal j σ (muBar p) - omegaStar p| ≤ r₀ := by
    have h := Metric.mem_closedBall.1 hz
    rwa [heq, dist_eq_norm, ← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs] at h
  have h1 : (j, σ) = (kIdx p, .neg) ∨ (j, σ) = (kPrimeIdx p, .pos) := by
    by_contra hnot; push Not at hnot
    linarith [hr₀.2 j σ hnot.1 hnot.2, hr₀.1]
  rcases h1 with h1 | h1
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1
    exact hzne (by rw [heq, omegaVal_kIdx_neg hp])
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1
    exact hzne (by rw [heq, omegaVal_kPrimeIdx_pos hp])

theorem isSpectralGap_sphere {p : ℕ} (hp : 2 ≤ p) {r₀ : ℝ} (hr₀ : IsSpectralGapRadius p r₀)
    {z : ℂ} (hz : z ∈ sphere (I * (omegaStar p : ℂ)) r₀) (j : ℤ) (σ : Sign) :
    z ≠ I * (omegaVal j σ (muBar p) : ℂ) := by
  have hzcb : z ∈ closedBall (I * (omegaStar p : ℂ)) r₀ := sphere_subset_closedBall hz
  have hne : z ≠ I * (omegaStar p : ℂ) := fun h ↦ by
    have hs := Metric.mem_sphere.1 hz; rw [h, dist_self] at hs; linarith [hr₀.1]
  exact mem_resolventSet_L0_of_gap hp hr₀ hzcb hne j σ

theorem isSpectralCycle_circleCycle_of_sphere {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {A : E →ₗ.[ℂ] E} {c : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsph : sphere c r₀ ⊆ A.resolventSet) :
    A.IsSpectralCycle (A.spectrum ∩ ball c r₀) (circleCycle c r₀) where
  isIn_resolventSet := by rwa [Cycle.isIn_iff, Cycle.trace_circleCycle, abs_of_pos hr₀]
  subset_spectrum := inter_subset_left
  isCompact := by
    have heq : A.spectrum ∩ ball c r₀ = A.spectrum ∩ closedBall c r₀ := by
      ext z; refine ⟨fun ⟨hz, hzb⟩ ↦ ⟨hz, ball_subset_closedBall hzb⟩, fun ⟨hz, hzcb⟩ ↦ ⟨hz, ?_⟩⟩
      rcases lt_or_eq_of_le (Metric.mem_closedBall.1 hzcb) with hlt | heq
      · exact hlt
      · exact absurd (hsph heq) ((A.mem_spectrum_iff z).1 hz)
    rw [heq]; exact (isCompact_closedBall c r₀).inter_left A.isClosed_spectrum
  isClosed_sdiff := by
    have heq : A.spectrum \ (A.spectrum ∩ ball c r₀) = A.spectrum ∩ (ball c r₀)ᶜ := by
      ext z; simp only [Set.mem_sdiff, mem_inter_iff, mem_compl_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hb ↦ h2 ⟨h1, hb⟩⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun hb ↦ h2 hb.2⟩⟩
    rw [heq]; exact A.isClosed_spectrum.inter Metric.isOpen_ball.isClosed_compl
  windingNumber_eq_one _ hs := Cycle.windingNumber_circleCycle_eq_one_of_dist_lt hs.2
  windingNumber_eq_zero s hs := by
    have hnb : s ∉ ball c r₀ := fun hb ↦ hs.2 ⟨hs.1, hb⟩
    have hns : s ∉ sphere c r₀ := fun hsp ↦ (A.mem_spectrum_iff s).1 hs.1 (hsph hsp)
    rw [Metric.mem_ball, not_lt] at hnb
    exact Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hr₀.le
      (lt_of_le_of_ne hnb (Ne.symm hns))

theorem isSpectralCycle_LUnbounded_zero {p : ℕ} (hp : 2 ≤ p) {r₀ : ℝ}
    (hr₀ : IsSpectralGapRadius p r₀) (S : StokesWaveFamily) :
    (LUnbounded S (muBar p) 0).IsSpectralCycle {I * (omegaStar p : ℂ)}
      (circleCycle (I * (omegaStar p : ℂ)) r₀) := by
  refine LinearPMap.isSpectralCycle_circleCycle (r := 2 * r₀) ?_ hr₀.1 (by linarith [hr₀.1])
  ext z; constructor
  · rintro ⟨hzb, hzs⟩
    rw [spectrum_LUnbounded_zero] at hzs
    obtain ⟨⟨j, σ⟩, rfl⟩ := hzs
    have hlt : |omegaVal j σ (muBar p) - omegaStar p| < 2 * r₀ := by
      have h := Metric.mem_ball.1 hzb
      rwa [dist_eq_norm, ← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs] at h
    have hcases : (j, σ) = (kIdx p, .neg) ∨ (j, σ) = (kPrimeIdx p, .pos) := by
      by_contra hnot; push Not at hnot
      linarith [hr₀.2 j σ hnot.1 hnot.2]
    rcases hcases with h1 | h1 <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1
    · simp [omegaVal_kIdx_neg hp]
    · simp [omegaVal_kPrimeIdx_pos hp]
  · intro hz; rw [mem_singleton_iff.1 hz]
    refine ⟨Metric.mem_ball_self (by linarith [hr₀.1]), ?_⟩
    rw [spectrum_LUnbounded_zero]
    exact ⟨(kIdx p, .neg), by simp [omegaVal_kIdx_neg hp]⟩

/-- Perturbed Riesz projector `X →L[ℂ] Y` along `C(c, r₀)` for `T : Y →L[ℂ] X`. -/
def katoP_XY_op (T : YSpace →L[ℂ] XSpace) (μ₀ : ℝ) (c : ℂ) (r₀ : ℝ) :
    XSpace →L[ℂ] YSpace :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∮ z in C(c, r₀), perturbedResXY_op T μ₀ z

theorem katoP_XY_op_def (T : YSpace →L[ℂ] XSpace) (μ₀ : ℝ) (c : ℂ) (r₀ : ℝ) :
    katoP_XY_op T μ₀ c r₀ =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∮ z in C(c, r₀), perturbedResXY_op T μ₀ z := by rfl

/-- Perturbed Riesz projector viewed as a bounded operator on `X`. -/
def katoP_X_op (T : YSpace →L[ℂ] XSpace) (μ₀ : ℝ) (c : ℂ) (r₀ : ℝ) :
    XSpace →L[ℂ] XSpace :=
  inclYX.comp (katoP_XY_op T μ₀ c r₀)

theorem katoP_X_op_def (T : YSpace →L[ℂ] XSpace) (μ₀ : ℝ) (c : ℂ) (r₀ : ℝ) :
    katoP_X_op T μ₀ c r₀ = inclYX.comp (katoP_XY_op T μ₀ c r₀) := by rfl

/-- Perturbed Riesz projector viewed as a bounded operator on `Y`. -/
def katoP_Y_op (T : YSpace →L[ℂ] XSpace) (μ₀ : ℝ) (c : ℂ) (r₀ : ℝ) :
    YSpace →L[ℂ] YSpace :=
  (katoP_XY_op T μ₀ c r₀).comp inclYX

theorem katoP_Y_op_def (T : YSpace →L[ℂ] XSpace) (μ₀ : ℝ) (c : ℂ) (r₀ : ℝ) :
    katoP_Y_op T μ₀ c r₀ = (katoP_XY_op T μ₀ c r₀).comp inclYX := by rfl

theorem inclYX_comp_katoP_Y_op (T : YSpace →L[ℂ] XSpace) (μ₀ : ℝ) (c : ℂ) (r₀ : ℝ) :
    inclYX.comp (katoP_Y_op T μ₀ c r₀) = (katoP_X_op T μ₀ c r₀).comp inclYX := by
  rw [katoP_Y_op_def, katoP_X_op_def, ContinuousLinearMap.comp_assoc]

theorem inclYX_katoP_Y_op (T : YSpace →L[ℂ] XSpace) (μ₀ : ℝ) (c : ℂ) (r₀ : ℝ) (u : YSpace) :
    inclYX (katoP_Y_op T μ₀ c r₀ u) = katoP_X_op T μ₀ c r₀ (inclYX u) := by
  rw [katoP_Y_op_def, katoP_X_op_def]; rfl

theorem continuousOn_R0_XY_sphere {μ₀ : ℝ} {c : ℂ} {r₀ : ℝ}
    (hsph : ∀ z ∈ sphere c |r₀|, ∀ j : ℤ, ∀ σ : Sign, z ≠ I * (omegaVal j σ μ₀ : ℂ)) :
    ContinuousOn (R0_XY μ₀) (sphere c |r₀|) :=
  fun z hz ↦ (analyticAt_R0_XY (hsph z hz)).continuousAt.continuousWithinAt

theorem katoP_XY_op_eq_circleIntegralCLM {μ₀ : ℝ} {c : ℂ} {r₀ : ℝ}
    (hsph : ∀ z ∈ sphere c |r₀|, ∀ j : ℤ, ∀ σ : Sign, z ≠ I * (omegaVal j σ μ₀ : ℂ)) :
    ∃ δ > (0 : ℝ),
      (∀ T : YSpace →L[ℂ] XSpace, ‖T - L0 μ₀‖ < δ →
        ∀ z ∈ sphere c |r₀|, ‖(T - L0 μ₀).comp (R0_XY μ₀ z)‖ < 1) ∧
      ∃ (liftB : (YSpace →L[ℂ] XSpace) →L[ℂ] C(sphere c |r₀|, XSpace →L[ℂ] XSpace))
        (leftCompR0 : C(sphere c |r₀|, XSpace →L[ℂ] XSpace) →L[ℂ]
          C(sphere c |r₀|, XSpace →L[ℂ] YSpace)),
        (∀ (B : YSpace →L[ℂ] XSpace) (z : sphere c |r₀|), liftB B z = B.comp (R0_XY μ₀ z.1)) ∧
        (∀ (F : C(sphere c |r₀|, XSpace →L[ℂ] XSpace)) (z : sphere c |r₀|),
          leftCompR0 F z = (R0_XY μ₀ z.1).comp (F z)) ∧
        ∀ T : YSpace →L[ℂ] XSpace, ‖T - L0 μ₀‖ < δ →
          katoP_XY_op T μ₀ c r₀ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
            TauCeti.circleIntegralCLM c r₀ (leftCompR0 (Ring.inverse (1 - liftB (T - L0 μ₀)))) := by
  let R0C : C(sphere c |r₀|, XSpace →L[ℂ] YSpace) :=
    ⟨fun z ↦ R0_XY μ₀ z.1,
      continuousOn_iff_continuous_domRestrict.1 (continuousOn_R0_XY_sphere hsph)⟩
  let liftB : (YSpace →L[ℂ] XSpace) →L[ℂ] C(sphere c |r₀|, XSpace →L[ℂ] XSpace) :=
    LinearMap.mkContinuous
      { toFun := fun B ↦
          { toFun := fun z ↦ B.comp (R0C z)
            continuous_toFun :=
              ((ContinuousLinearMap.compL ℂ XSpace YSpace XSpace B).continuous).comp
                R0C.continuous }
        map_add' := fun _ _ ↦ by ext z : 1; rfl
        map_smul' := fun _ _ ↦ by ext z : 1; rfl }
      ‖R0C‖ fun B ↦ (ContinuousMap.norm_le _ (by positivity)).2 fun z ↦
        (ContinuousLinearMap.opNorm_comp_le B (R0C z)).trans
          ((mul_le_mul_of_nonneg_left (R0C.norm_coe_le_norm z) (norm_nonneg B)).trans_eq
            (mul_comm _ _))
  let leftCompR0 :
      C(sphere c |r₀|, XSpace →L[ℂ] XSpace) →L[ℂ] C(sphere c |r₀|, XSpace →L[ℂ] YSpace) :=
    LinearMap.mkContinuous
      { toFun := fun F ↦
          { toFun := fun z ↦ (R0C z).comp (F z)
            continuous_toFun :=
              ((ContinuousLinearMap.isBoundedBilinearMap
                (ContinuousLinearMap.compL ℂ XSpace XSpace YSpace)).continuous).comp
                (R0C.continuous.prodMk F.continuous) }
        map_add' := fun _ _ ↦ by ext z x : 2; exact map_add (R0C z) _ _
        map_smul' := fun _ _ ↦ by ext z x : 2; exact map_smul (R0C z) _ _ }
      ‖R0C‖ fun F ↦ (ContinuousMap.norm_le _ (by positivity)).2 fun z ↦
        (ContinuousLinearMap.opNorm_comp_le (R0C z) (F z)).trans
          (mul_le_mul (R0C.norm_coe_le_norm z) (F.norm_coe_le_norm z) (norm_nonneg _)
            (norm_nonneg _))
  let δ : ℝ := (‖R0C‖ + 1)⁻¹
  have hδ : 0 < δ := inv_pos.2 (by positivity)
  have hF_lt {T : YSpace →L[ℂ] XSpace} (hT : ‖T - L0 μ₀‖ < δ) : ‖liftB (T - L0 μ₀)‖ < 1 := by
    refine (liftB.le_opNorm _).trans_lt ?_
    have h1 : ‖liftB‖ * ‖T - L0 μ₀‖ ≤ ‖R0C‖ * ‖T - L0 μ₀‖ :=
      mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _)
        (norm_nonneg _)
    have h2 : ‖R0C‖ * ‖T - L0 μ₀‖ < 1 := by
      calc ‖R0C‖ * ‖T - L0 μ₀‖ ≤ (‖R0C‖ + 1) * ‖T - L0 μ₀‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (‖R0C‖ + 1) * δ := mul_lt_mul_of_pos_left hT (by positivity)
        _ = 1 := mul_inv_cancel₀ (by positivity)
    exact h1.trans_lt h2
  refine ⟨δ, hδ, fun T hT z hz ↦ ((liftB (T - L0 μ₀)).norm_coe_le_norm ⟨z, hz⟩).trans_lt
    (hF_lt hT), liftB, leftCompR0, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun T hT ↦ ?_⟩
  have hunit : IsUnit (1 - liftB (T - L0 μ₀)) := isUnit_one_sub_of_norm_lt_one (hF_lt hT)
  let F := liftB (T - L0 μ₀)
  have heval (z : sphere c |r₀|) : (Ring.inverse (1 - F)) z = Ring.inverse (1 - F z) := by
    have hz1 : (1 - F z) * (Ring.inverse (1 - F)) z = 1 :=
      congrArg (fun M : C(sphere c |r₀|, XSpace →L[ℂ] XSpace) ↦ M z)
        (Ring.mul_inverse_cancel _ hunit)
    have hz2 : (Ring.inverse (1 - F)) z * (1 - F z) = 1 :=
      congrArg (fun M : C(sphere c |r₀|, XSpace →L[ℂ] XSpace) ↦ M z)
        (Ring.inverse_mul_cancel _ hunit)
    have huz : IsUnit (1 - F z) := ⟨⟨1 - F z, (Ring.inverse (1 - F)) z, hz1, hz2⟩, rfl⟩
    exact (Units.inv_unique (u₁ := huz.unit)
      (u₂ := ⟨1 - F z, (Ring.inverse (1 - F)) z, hz1, hz2⟩) rfl).symm.trans
      (Ring.inverse_unit huz.unit).symm
  rw [katoP_XY_op_def]; congr 1; symm
  refine TauCeti.circleIntegralCLM_eq_circleIntegral c r₀ _ (perturbedResXY_op T μ₀) fun z ↦ ?_
  change (R0C z).comp ((Ring.inverse (1 - F)) z) = _
  rw [heval z]; rfl

/-- Analyticity of the Kato projector `T ↦ P_{XY}(T)` on `Y →L[ℂ] X` around `L_{μ₀, 0}`. -/
theorem analyticAt_katoP_XY_op {μ₀ : ℝ} {c : ℂ} {r₀ : ℝ}
    (hsph : ∀ z ∈ sphere c |r₀|, ∀ j : ℤ, ∀ σ : Sign, z ≠ I * (omegaVal j σ μ₀ : ℂ)) :
    AnalyticAt ℂ (fun T : YSpace →L[ℂ] XSpace ↦ katoP_XY_op T μ₀ c r₀) (L0 μ₀) := by
  obtain ⟨δ, hδ, -, liftB, leftCompR0, -, -, heq⟩ := katoP_XY_op_eq_circleIntegralCLM hsph
  have hinner : AnalyticAt ℂ (fun T : YSpace →L[ℂ] XSpace ↦ liftB (T - L0 μ₀)) (L0 μ₀) :=
    (liftB.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  have hinv : AnalyticAt ℂ
      (fun T : YSpace →L[ℂ] XSpace ↦ Ring.inverse (1 - liftB (T - L0 μ₀))) (L0 μ₀) :=
    (analyticAt_inverse_one_sub ℂ C(sphere c |r₀|, XSpace →L[ℂ] XSpace)).comp_of_eq
      hinner (by simp)
  have hrhs : AnalyticAt ℂ
      (fun T : YSpace →L[ℂ] XSpace ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        TauCeti.circleIntegralCLM c r₀ (leftCompR0 (Ring.inverse (1 - liftB (T - L0 μ₀)))))
      (L0 μ₀) :=
    (analyticAt_const (v := (2 * (Real.pi : ℂ) * Complex.I)⁻¹)).smul
      (((TauCeti.circleIntegralCLM c r₀).analyticAt _).fun_comp
        ((leftCompR0.analyticAt _).fun_comp hinv))
  refine hrhs.congr ?_
  filter_upwards [Metric.ball_mem_nhds (L0 μ₀) hδ] with T hT
  exact (heq T (by simpa [Metric.mem_ball, dist_eq_norm] using hT)).symm

theorem analyticAt_katoP_X_op {μ₀ : ℝ} {c : ℂ} {r₀ : ℝ}
    (hsph : ∀ z ∈ sphere c |r₀|, ∀ j : ℤ, ∀ σ : Sign, z ≠ I * (omegaVal j σ μ₀ : ℂ)) :
    AnalyticAt ℂ (fun T : YSpace →L[ℂ] XSpace ↦ katoP_X_op T μ₀ c r₀) (L0 μ₀) :=
  ((ContinuousLinearMap.compL ℂ XSpace YSpace XSpace inclYX).analyticAt _).comp
    (analyticAt_katoP_XY_op hsph)

theorem analyticAt_katoP_Y_op {μ₀ : ℝ} {c : ℂ} {r₀ : ℝ}
    (hsph : ∀ z ∈ sphere c |r₀|, ∀ j : ℤ, ∀ σ : Sign, z ≠ I * (omegaVal j σ μ₀ : ℂ)) :
    AnalyticAt ℂ (fun T : YSpace →L[ℂ] XSpace ↦ katoP_Y_op T μ₀ c r₀) (L0 μ₀) :=
  (((ContinuousLinearMap.compL ℂ YSpace XSpace YSpace).flip inclYX).analyticAt _).comp
    (analyticAt_katoP_XY_op hsph)

private theorem analyticAt_ringInverse_of_isUnit {R : Type*} [NormedRing R] [CompleteSpace R]
    [NormedAlgebra ℂ R] {u : R} (hu : IsUnit u) :
    AnalyticAt ℂ (Ring.inverse : R → R) u := by
  let u₀ : Rˣ := hu.unit
  let v : R := ((u₀⁻¹ : Rˣ) : R)
  have huv : u * v = 1 := Units.mul_inv u₀
  have hvu : v * u = 1 := Units.inv_mul u₀
  have hinner : AnalyticAt ℂ (fun y : R ↦ v * (u - y)) u :=
    analyticAt_const.mul (analyticAt_const.sub analyticAt_id)
  have hinv : AnalyticAt ℂ (fun y : R ↦ Ring.inverse (1 - v * (u - y)) * v) u :=
    ((analyticAt_inverse_one_sub ℂ R).comp_of_eq hinner (by simp)).mul analyticAt_const
  refine hinv.congr ?_
  filter_upwards [hinner.continuousAt.norm.eventually_lt
    (continuousAt_const (y := (1 : ℝ))) (by simp)] with y hy
  have hw : IsUnit (1 - v * (u - y)) := isUnit_one_sub_of_norm_lt_one hy
  let a := Ring.inverse (1 - v * (u - y))
  have ha1 : (1 - v * (u - y)) * a = 1 := Ring.mul_inverse_cancel _ hw
  have ha2 : a * (1 - v * (u - y)) = 1 := Ring.inverse_mul_cancel _ hw
  have hy_eq : u * (1 - v * (u - y)) = y := by
    rw [mul_sub, mul_one, ← mul_assoc, huv, one_mul, sub_sub_cancel]
  have hy1 : y * (a * v) = 1 := by
    rw [← hy_eq, mul_assoc u, ← mul_assoc (1 - v * (u - y)), ha1, one_mul, huv]
  have hy2 : (a * v) * y = 1 := by
    rw [← hy_eq, mul_assoc a, ← mul_assoc v, hvu, one_mul, ha2]
  have huy : IsUnit y := ⟨⟨y, a * v, hy1, hy2⟩, rfl⟩
  exact (Units.inv_unique (u₁ := huy.unit) (u₂ := ⟨y, a * v, hy1, hy2⟩) rfl).symm.trans
    (Ring.inverse_unit huy.unit).symm

theorem continuousOn_perturbedResXY_op (T : YSpace →L[ℂ] XSpace) {μ₀ : ℝ} {c : ℂ} {r₀ : ℝ}
    (hsph : ∀ z ∈ sphere c |r₀|, ∀ j : ℤ, ∀ σ : Sign, z ≠ I * (omegaVal j σ μ₀ : ℂ))
    (hunit : ∀ z ∈ sphere c |r₀|, ‖(T - L0 μ₀).comp (R0_XY μ₀ z)‖ < 1) :
    ContinuousOn (perturbedResXY_op T μ₀) (sphere c |r₀|) := by
  have hcontR0 := continuousOn_R0_XY_sphere hsph
  have hcontSub : ContinuousOn (fun z ↦ (T - L0 μ₀).comp (R0_XY μ₀ z)) (sphere c |r₀|) :=
    ((ContinuousLinearMap.compL ℂ XSpace YSpace XSpace (T - L0 μ₀)).continuous).comp_continuousOn
      hcontR0
  refine fun z hz ↦ ((ContinuousLinearMap.compL ℂ XSpace XSpace YSpace).continuous.continuousAt
    |>.comp_continuousWithinAt (hcontR0 z hz)).clm_apply ?_
  have ha : ContinuousAt (fun M : XSpace →L[ℂ] XSpace ↦ Ring.inverse (1 - M))
      ((T - L0 μ₀).comp (R0_XY μ₀ z)) :=
    ((analyticAt_ringInverse_of_isUnit (isUnit_one_sub_of_norm_lt_one (hunit z hz))).comp_of_eq
      (analyticAt_const.sub analyticAt_id) rfl).continuousAt
  exact ContinuousAt.comp_continuousWithinAt
    (g := fun M : XSpace →L[ℂ] XSpace ↦ Ring.inverse (1 - M))
    (f := fun z ↦ (T - L0 μ₀).comp (R0_XY μ₀ z)) ha (hcontSub z hz)

theorem katoP_X_op_eq_rieszProjection {T : YSpace →L[ℂ] XSpace} {μ₀ : ℝ} {c : ℂ} {r₀ : ℝ}
    (hsph : ∀ z ∈ sphere c |r₀|, ∀ j : ℤ, ∀ σ : Sign, z ≠ I * (omegaVal j σ μ₀ : ℂ))
    (hunit : ∀ z ∈ sphere c |r₀|, ‖(T - L0 μ₀).comp (R0_XY μ₀ z)‖ < 1) :
    katoP_X_op T μ₀ c r₀ = (LUnboundedOf T).rieszProjection (circleCycle c r₀) := by
  have hcontRes := continuousOn_perturbedResXY_op T hsph hunit
  rw [LinearPMap.rieszProjection_def, LinearPMap.rieszIntegral_def,
    katoP_X_op_def, katoP_XY_op_def, ← ContinuousLinearMap.compL_apply, map_smul,
    ← Cycle.integral_circleCycle (perturbedResXY_op T μ₀),
    ← Cycle.integral_comp_comm
      (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support
        (by simpa [Cycle.trace_circleCycle] using hcontRes) hγ)
      (ContinuousLinearMap.compL ℂ XSpace YSpace XSpace inclYX)]
  congr 1
  refine Cycle.integral_congr fun z hz ↦ ?_
  rw [Cycle.trace_circleCycle] at hz
  rw [ContinuousLinearMap.compL_apply, one_smul,
    resolvent_LUnboundedOf_eq T (hsph z hz) (isUnit_one_sub_of_norm_lt_one (hunit z hz))]

theorem sphere_subset_resolventSet_of_op {T : YSpace →L[ℂ] XSpace} {μ₀ : ℝ} {c : ℂ} {r₀ : ℝ}
    (hsph : ∀ z ∈ sphere c |r₀|, ∀ j : ℤ, ∀ σ : Sign, z ≠ I * (omegaVal j σ μ₀ : ℂ))
    (hunit : ∀ z ∈ sphere c |r₀|, ‖(T - L0 μ₀).comp (R0_XY μ₀ z)‖ < 1) :
    sphere c |r₀| ⊆ (LUnboundedOf T).resolventSet := fun z hz ↦
  (isResolventAt_LUnboundedOf T (hsph z hz)
    (isUnit_one_sub_of_norm_lt_one (hunit z hz))).mem_resolventSet

theorem katoP_X_op_mul_self {T : YSpace →L[ℂ] XSpace} {μ₀ : ℝ} {c : ℂ} {r₀ : ℝ}
    (hr₀ : 0 < r₀)
    (hsph : ∀ z ∈ sphere c |r₀|, ∀ j : ℤ, ∀ σ : Sign, z ≠ I * (omegaVal j σ μ₀ : ℂ))
    (hunit : ∀ z ∈ sphere c |r₀|, ‖(T - L0 μ₀).comp (R0_XY μ₀ z)‖ < 1) :
    katoP_X_op T μ₀ c r₀ * katoP_X_op T μ₀ c r₀ = katoP_X_op T μ₀ c r₀ := by
  have hsc := isSpectralCycle_circleCycle_of_sphere (A := LUnboundedOf T) hr₀
    (by simpa [abs_of_pos hr₀] using sphere_subset_resolventSet_of_op hsph hunit)
  rw [katoP_X_op_eq_rieszProjection hsph hunit, LinearPMap.rieszProjection_mul_self hsc]

theorem katoP_Y_op_mul_self {T : YSpace →L[ℂ] XSpace} {μ₀ : ℝ} {c : ℂ} {r₀ : ℝ}
    (hr₀ : 0 < r₀)
    (hsph : ∀ z ∈ sphere c |r₀|, ∀ j : ℤ, ∀ σ : Sign, z ≠ I * (omegaVal j σ μ₀ : ℂ))
    (hunit : ∀ z ∈ sphere c |r₀|, ‖(T - L0 μ₀).comp (R0_XY μ₀ z)‖ < 1) :
    katoP_Y_op T μ₀ c r₀ * katoP_Y_op T μ₀ c r₀ = katoP_Y_op T μ₀ c r₀ := by
  ext1 u; refine inclYX_injective ?_
  have hidem := congrArg (fun M : XSpace →L[ℂ] XSpace ↦ M (inclYX u))
    (katoP_X_op_mul_self hr₀ hsph hunit)
  simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, inclYX_katoP_Y_op] using hidem

theorem katoP_X_op_apply_comm {T : YSpace →L[ℂ] XSpace} {μ₀ : ℝ} {c : ℂ} {r₀ : ℝ}
    (hsph : ∀ z ∈ sphere c |r₀|, ∀ j : ℤ, ∀ σ : Sign, z ≠ I * (omegaVal j σ μ₀ : ℂ))
    (hunit : ∀ z ∈ sphere c |r₀|, ‖(T - L0 μ₀).comp (R0_XY μ₀ z)‖ < 1)
    (x : (LUnboundedOf T).domain) :
    katoP_X_op T μ₀ c r₀ (LUnboundedOf T x) =
      LUnboundedOf T ⟨katoP_X_op T μ₀ c r₀ (x : XSpace), by
        rw [katoP_X_op_eq_rieszProjection hsph hunit]
        exact LinearPMap.rieszProjection_mem_domain
          (by simpa [Cycle.isIn_iff, Cycle.trace_circleCycle] using
            sphere_subset_resolventSet_of_op hsph hunit) (x : XSpace)⟩ := by
  have hC : (circleCycle c r₀).IsIn (LUnboundedOf T).resolventSet := by
    simpa [Cycle.isIn_iff, Cycle.trace_circleCycle] using
      sphere_subset_resolventSet_of_op hsph hunit
  have hcomm := LinearPMap.rieszProjection_apply_comm hC x
  simp only [katoP_X_op_eq_rieszProjection hsph hunit]; exact hcomm

theorem isCompl_range_ker_katoP_Y_op {T : YSpace →L[ℂ] XSpace} {μ₀ : ℝ} {c : ℂ} {r₀ : ℝ}
    (hr₀ : 0 < r₀)
    (hsph : ∀ z ∈ sphere c |r₀|, ∀ j : ℤ, ∀ σ : Sign, z ≠ I * (omegaVal j σ μ₀ : ℂ))
    (hunit : ∀ z ∈ sphere c |r₀|, ‖(T - L0 μ₀).comp (R0_XY μ₀ z)‖ < 1) :
    IsCompl (LinearMap.range (katoP_Y_op T μ₀ c r₀).toLinearMap)
      (LinearMap.ker (katoP_Y_op T μ₀ c r₀).toLinearMap) := by
  have hidem (u : YSpace) : katoP_Y_op T μ₀ c r₀ (katoP_Y_op T μ₀ c r₀ u) =
      katoP_Y_op T μ₀ c r₀ u :=
    congrArg (fun M : YSpace →L[ℂ] YSpace ↦ M u) (katoP_Y_op_mul_self hr₀ hsph hunit)
  refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff.2 <| eq_top_iff.2 fun u _ ↦ ?_⟩
  · rintro u ⟨v, hv⟩ hu; subst hv
    change katoP_Y_op T μ₀ c r₀ (katoP_Y_op T μ₀ c r₀ v) = 0 at hu; rwa [hidem] at hu
  · rw [show u = katoP_Y_op T μ₀ c r₀ u + (u - katoP_Y_op T μ₀ c r₀ u) by abel]
    refine Submodule.add_mem_sup ⟨u, rfl⟩ ?_
    change katoP_Y_op T μ₀ c r₀ (u - katoP_Y_op T μ₀ c r₀ u) = 0
    rw [map_sub, hidem, sub_self]

/-- Kato projector `X →L[ℂ] Y` for a complexified operator family `LC`. -/
def katoP_XY (LC : ℂ → ℂ → (YSpace →L[ℂ] XSpace)) (p : ℕ) (r₀ : ℝ) (μ ε : ℂ) :
    XSpace →L[ℂ] YSpace :=
  katoP_XY_op (LC μ ε) (muBar p) (I * (omegaStar p : ℂ)) r₀
theorem katoP_XY_def (LC : ℂ → ℂ → (YSpace →L[ℂ] XSpace)) (p : ℕ) (r₀ : ℝ) (μ ε : ℂ) :
    katoP_XY LC p r₀ μ ε = katoP_XY_op (LC μ ε) (muBar p) (I * (omegaStar p : ℂ)) r₀ := by rfl
/-- Kato projector `X →L[ℂ] X` for a complexified operator family `LC`. -/
def katoP_X (LC : ℂ → ℂ → (YSpace →L[ℂ] XSpace)) (p : ℕ) (r₀ : ℝ) (μ ε : ℂ) : XSpace →L[ℂ] XSpace :=
  katoP_X_op (LC μ ε) (muBar p) (I * (omegaStar p : ℂ)) r₀
theorem katoP_X_def (LC : ℂ → ℂ → (YSpace →L[ℂ] XSpace)) (p : ℕ) (r₀ : ℝ) (μ ε : ℂ) :
    katoP_X LC p r₀ μ ε = katoP_X_op (LC μ ε) (muBar p) (I * (omegaStar p : ℂ)) r₀ := by rfl
/-- Kato projector `Y →L[ℂ] Y` for a complexified operator family `LC`. -/
def katoP_Y (LC : ℂ → ℂ → (YSpace →L[ℂ] XSpace)) (p : ℕ) (r₀ : ℝ) (μ ε : ℂ) : YSpace →L[ℂ] YSpace :=
  katoP_Y_op (LC μ ε) (muBar p) (I * (omegaStar p : ℂ)) r₀
theorem katoP_Y_def (LC : ℂ → ℂ → (YSpace →L[ℂ] XSpace)) (p : ℕ) (r₀ : ℝ) (μ ε : ℂ) :
    katoP_Y LC p r₀ μ ε = katoP_Y_op (LC μ ε) (muBar p) (I * (omegaStar p : ℂ)) r₀ := by rfl
/-- Real-parameter Kato projector `X →L[ℂ] Y` for `LOp S μ ε`. -/
def katoPXY (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) : XSpace →L[ℂ] YSpace :=
  katoP_XY_op (LOp S μ ε) (muBar p) (I * (omegaStar p : ℂ)) r₀
theorem katoPXY_def (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) :
    katoPXY S p r₀ μ ε = katoP_XY_op (LOp S μ ε) (muBar p) (I * (omegaStar p : ℂ)) r₀ := by rfl
/-- Real-parameter Kato projector `X →L[ℂ] X` for `LOp S μ ε`. -/
def katoPX (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) : XSpace →L[ℂ] XSpace :=
  katoP_X_op (LOp S μ ε) (muBar p) (I * (omegaStar p : ℂ)) r₀
theorem katoPX_def (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) :
    katoPX S p r₀ μ ε = katoP_X_op (LOp S μ ε) (muBar p) (I * (omegaStar p : ℂ)) r₀ := by rfl
/-- Real-parameter Kato projector `Y →L[ℂ] Y` for `LOp S μ ε`. -/
def katoP (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) : YSpace →L[ℂ] YSpace :=
  katoP_Y_op (LOp S μ ε) (muBar p) (I * (omegaStar p : ℂ)) r₀
theorem katoP_def (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) :
    katoP S p r₀ μ ε = katoP_Y_op (LOp S μ ε) (muBar p) (I * (omegaStar p : ℂ)) r₀ := by rfl
theorem inclYX_comp_katoPXY (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) :
    inclYX.comp (katoPXY S p r₀ μ ε) = katoPX S p r₀ μ ε := by rfl
theorem katoPXY_comp_inclYX (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) :
    (katoPXY S p r₀ μ ε).comp inclYX = katoP S p r₀ μ ε := by rfl
theorem inclYX_katoP (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) (u : YSpace) :
    inclYX (katoP S p r₀ μ ε u) = katoPX S p r₀ μ ε (inclYX u) := inclYX_katoP_Y_op _ _ _ _ u

theorem analyticAt_katoP_XY {LC : ℂ → ℂ → (YSpace →L[ℂ] XSpace)} {p : ℕ} (hp : 2 ≤ p) {r₀ : ℝ}
    (hr₀ : IsSpectralGapRadius p r₀)
    (hLC : AnalyticAt ℂ (fun z : ℂ × ℂ ↦ LC z.1 z.2) ((muBar p : ℂ), 0))
    (hLC0 : LC (muBar p : ℂ) 0 = L0 (muBar p)) :
    AnalyticAt ℂ (fun z : ℂ × ℂ ↦ katoP_XY LC p r₀ z.1 z.2) ((muBar p : ℂ), 0) :=
  (analyticAt_katoP_XY_op fun z hz ↦
    isSpectralGap_sphere hp hr₀ (by simpa [abs_of_pos hr₀.1] using hz)).comp_of_eq hLC hLC0

theorem analyticAt_katoP_X {LC : ℂ → ℂ → (YSpace →L[ℂ] XSpace)} {p : ℕ} (hp : 2 ≤ p) {r₀ : ℝ}
    (hr₀ : IsSpectralGapRadius p r₀)
    (hLC : AnalyticAt ℂ (fun z : ℂ × ℂ ↦ LC z.1 z.2) ((muBar p : ℂ), 0))
    (hLC0 : LC (muBar p : ℂ) 0 = L0 (muBar p)) :
    AnalyticAt ℂ (fun z : ℂ × ℂ ↦ katoP_X LC p r₀ z.1 z.2) ((muBar p : ℂ), 0) :=
  ((ContinuousLinearMap.compL ℂ XSpace YSpace XSpace inclYX).analyticAt _).comp
    (analyticAt_katoP_XY hp hr₀ hLC hLC0)

theorem analyticAt_katoP_Y {LC : ℂ → ℂ → (YSpace →L[ℂ] XSpace)} {p : ℕ} (hp : 2 ≤ p) {r₀ : ℝ}
    (hr₀ : IsSpectralGapRadius p r₀)
    (hLC : AnalyticAt ℂ (fun z : ℂ × ℂ ↦ LC z.1 z.2) ((muBar p : ℂ), 0))
    (hLC0 : LC (muBar p : ℂ) 0 = L0 (muBar p)) :
    AnalyticAt ℂ (fun z : ℂ × ℂ ↦ katoP_Y LC p r₀ z.1 z.2) ((muBar p : ℂ), 0) :=
  (((ContinuousLinearMap.compL ℂ YSpace XSpace YSpace).flip inclYX).analyticAt _).comp
    (analyticAt_katoP_XY hp hr₀ hLC hLC0)

/-! ### 2. Kato transformation `U` and binomial square root -/

/-- Binomial series `(1 - T)^{-1/2}` in a complete complex normed algebra. -/
def invSqrtOneSub {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (T : R) : R :=
  ∑' n : ℕ, ((Ring.multichoose (1 / 2 : ℝ) n : ℝ) : ℂ) • T ^ n
theorem invSqrtOneSub_def {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (T : R) :
    invSqrtOneSub T = ∑' n : ℕ, ((Ring.multichoose (1 / 2 : ℝ) n : ℝ) : ℂ) • T ^ n := by rfl

private theorem norm_pow_le_const {R : Type*} [NormedRing R] (T : R) (n : ℕ) :
    ‖T ^ n‖ ≤ max 1 ‖(1 : R)‖ * ‖T‖ ^ n := by
  by_cases hn : n = 0
  · subst hn; rw [pow_zero, pow_zero, mul_one]; exact le_max_right _ _
  · exact (norm_pow_le' T (Nat.pos_of_ne_zero hn)).trans
      (le_mul_of_one_le_left (pow_nonneg (norm_nonneg _) _) (le_max_left _ _))

theorem summable_norm_invSqrtOneSub {R : Type*} [NormedRing R]
    [NormedAlgebra ℂ R] {T : R} (hT : ‖T‖ < 1) :
    Summable fun n : ℕ ↦ ‖((Ring.multichoose (1 / 2 : ℝ) n : ℝ) : ℂ) • T ^ n‖ := by
  have hs : Summable fun n : ℕ ↦
      max 1 ‖(1 : R)‖ * |Ring.multichoose (1 / 2 : ℝ) n * ‖T‖ ^ n| :=
    (((TauCeti.summable_multichoose_mul_geometric_iff_norm_lt_one (𝕂 := ℝ) (r := 1 / 2)
      (q := ‖T‖) (by norm_num)).2 (by simpa using hT)).abs).mul_left _
  refine hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg _) _), norm_smul, Complex.norm_real,
    Real.norm_eq_abs]
  calc |Ring.multichoose (1 / 2 : ℝ) n| * ‖T ^ n‖
      ≤ |Ring.multichoose (1 / 2 : ℝ) n| * (max 1 ‖(1 : R)‖ * ‖T‖ ^ n) :=
        mul_le_mul_of_nonneg_left (norm_pow_le_const T n) (abs_nonneg _)
    _ = max 1 ‖(1 : R)‖ * (|Ring.multichoose (1 / 2 : ℝ) n| * ‖T‖ ^ n) := by ring

theorem analyticAt_invSqrtOneSub {R : Type*} [NormedRing R] [CompleteSpace R]
    [NormedAlgebra ℂ R] :
    AnalyticAt ℂ (invSqrtOneSub : R → R) 0 := by
  let c : ℕ → ℂ := fun n ↦ ((Ring.multichoose (1 / 2 : ℝ) n : ℝ) : ℂ)
  let pS : FormalMultilinearSeries ℂ R R := FormalMultilinearSeries.ofScalars R c
  let pC : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hpC : HasFPowerSeriesOnBall (fun z : ℂ ↦ 1 / (1 - z) ^ (1 / 2 : ℂ)) pC 0 1 := by
    convert Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (1 / 2 : ℂ) using 2
    ext n
    have hmap := Ring.map_choose (algebraMap ℝ ℂ) ((1 / 2 : ℝ) + (n : ℝ) - 1) n
    simp only [Ring.multichoose_eq, c, ← Complex.coe_algebraMap]
    rw [hmap]; push_cast; rfl
  let M : ℝ := max 1 ‖(1 : R)‖
  have hnorm_le (n : ℕ) : ‖pS n‖ ≤ M * ‖pC n‖ := by
    rcases eq_or_ne n 0 with rfl | hn
    · have h0 : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℂ 0 R‖ ≤ ‖(1 : R)‖ :=
        (ContinuousMultilinearMap.mkPiAlgebraFin ℂ 0 R).opNorm_le_bound (norm_nonneg (1 : R))
          fun _ ↦ by simp
      have h0C : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℂ 0 ℂ‖ = 1 := by simp
      simp only [pS, pC, FormalMultilinearSeries.ofScalars_norm_eq_mul, h0C, mul_one]
      exact (mul_le_mul_of_nonneg_left (h0.trans (le_max_right _ _)) (norm_nonneg _)).trans_eq
        (mul_comm _ _)
    · have h1 : ‖pS n‖ ≤ ‖c n‖ := by
        simpa [pS] using FormalMultilinearSeries.ofScalars_norm_le R c n (Nat.pos_of_ne_zero hn)
      have h2 : ‖pC n‖ = ‖c n‖ := by simp [pC]
      rw [h2]; exact h1.trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
  have hrad : (1 : ENNReal) ≤ pS.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hsumC := FormalMultilinearSeries.summable_norm_mul_pow pC (lt_of_lt_of_le hr hpC.r_le)
    refine FormalMultilinearSeries.le_radius_of_summable_norm _ <|
      (hsumC.mul_left M).of_nonneg_of_le
        (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg _)) fun n ↦ ?_
    calc ‖pS n‖ * (r : ℝ) ^ n ≤ (M * ‖pC n‖) * (r : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right (hnorm_le n) (pow_nonneg r.coe_nonneg _)
      _ = M * (‖pC n‖ * (r : ℝ) ^ n) := by ring
  have heq : pS.sum = invSqrtOneSub := by
    ext T
    simp only [FormalMultilinearSeries.sum, pS, FormalMultilinearSeries.ofScalars,
      smul_apply, ContinuousMultilinearMap.mkPiAlgebraFin_apply,
      List.ofFn_const, List.prod_replicate, invSqrtOneSub_def, c]
  rw [← heq]
  exact (pS.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hrad)).analyticAt

theorem invSqrtOneSub_sq_mul_one_sub {R : Type*} [NormedRing R] [CompleteSpace R]
    [NormedAlgebra ℂ R] {T : R} (hT : ‖T‖ < 1) :
    invSqrtOneSub T * invSqrtOneSub T * (1 - T) = 1 := by
  let c : ℕ → ℝ := fun n ↦ Ring.multichoose (1 / 2 : ℝ) n
  have hnegpow (k : ℕ) (x : ℝ) : (k : ℤ).negOnePow • x = (-1 : ℝ) ^ k * x := by
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_negOnePow, zpow_natCast, smul_eq_mul]
  have hmc (k : ℕ) : c k = (-1 : ℝ) ^ k * Ring.choose (-(1 / 2 : ℝ)) k := by
    have h := Ring.choose_neg' (1 / 2 : ℝ) k
    rw [hnegpow] at h
    calc c k = (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * c k) := by
          rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
      _ = (-1 : ℝ) ^ k * Ring.choose (-(1 / 2 : ℝ)) k := by rw [← h]
  have hconv (n : ℕ) : ∑ k ∈ Finset.range (n + 1), c k * c (n - k) = 1 := by
    rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l ↦ c k * c l)]
    have hterm : ∑ p ∈ Finset.antidiagonal n, c p.1 * c p.2 =
        (-1 : ℝ) ^ n * ∑ p ∈ Finset.antidiagonal n,
          Ring.choose (-(1 / 2 : ℝ)) p.1 * Ring.choose (-(1 / 2 : ℝ)) p.2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      rw [hmc p.1, hmc p.2, ← hp, pow_add]; ring
    rw [hterm, ← Ring.add_choose_eq n (Commute.all (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)))]
    have hneg1 : -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 := by norm_num
    rw [hneg1, Ring.choose_neg', Ring.multichoose_one, hnegpow, mul_one, ← mul_pow, neg_one_mul,
      neg_neg, one_pow]
  have hs := summable_norm_invSqrtOneSub hT
  have hprod : invSqrtOneSub T * invSqrtOneSub T = ∑' n : ℕ, T ^ n := by
    rw [invSqrtOneSub_def, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hs hs]
    refine tsum_congr fun n ↦ ?_
    have hterm : ∑ k ∈ Finset.range (n + 1),
        ((c k : ℝ) : ℂ) • T ^ k * (((c (n - k) : ℝ) : ℂ) • T ^ (n - k)) =
        (∑ k ∈ Finset.range (n + 1), ((c k * c (n - k) : ℝ) : ℂ)) • T ^ n := by
      rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k + (n - k) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
      rw [smul_mul_smul_comm, ← pow_add, hkn, Complex.ofReal_mul]
    rw [hterm, ← Complex.ofReal_sum, hconv n, Complex.ofReal_one, one_smul]
  have hgeom : Summable fun n : ℕ ↦ T ^ n := summable_geometric_of_norm_lt_one hT
  have hshift : (∑' n : ℕ, T ^ (n + 1)) = (∑' n : ℕ, T ^ n) * T := by
    have hmap := ((ContinuousLinearMap.mul ℂ R).flip T).map_tsum hgeom
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] at hmap
    rw [hmap]; exact tsum_congr fun n ↦ by simp [pow_succ]
  calc invSqrtOneSub T * invSqrtOneSub T * (1 - T)
      = (∑' n : ℕ, T ^ n) * (1 - T) := by rw [hprod]
    _ = (∑' n : ℕ, T ^ n) - (∑' n : ℕ, T ^ n) * T := by rw [mul_sub, mul_one]
    _ = (1 + ∑' n : ℕ, T ^ (n + 1)) - (∑' n : ℕ, T ^ n) * T := by
        rw [hgeom.tsum_eq_zero_add, pow_zero]
    _ = 1 := by rw [hshift]; abel

theorem invSqrtOneSub_comm {R : Type*} [NormedRing R] [CompleteSpace R]
    [NormedAlgebra ℂ R] {A T : R} (hT : ‖T‖ < 1) (hAT : A * T = T * A) :
    A * invSqrtOneSub T = invSqrtOneSub T * A := by
  have hs : Summable fun n : ℕ ↦ ((Ring.multichoose (1 / 2 : ℝ) n : ℝ) : ℂ) • T ^ n :=
    (summable_norm_invSqrtOneSub hT).of_norm
  have hpow (n : ℕ) : A * T ^ n = T ^ n * A := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ← mul_assoc, hAT, mul_assoc, ih, ← mul_assoc, ← pow_succ']
  have hl := (ContinuousLinearMap.mul ℂ R A).map_tsum hs
  have hr := ((ContinuousLinearMap.mul ℂ R).flip A).map_tsum hs
  simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply] at hl hr
  rw [invSqrtOneSub_def, hl, hr]
  exact tsum_congr fun n ↦ by simp [hpow n]

theorem map_invSqrtOneSub {R : Type*} [NormedRing R] [CompleteSpace R]
    [NormedAlgebra ℂ R] (φ : R →L[ℝ] R) {T T' : R} (hT : ‖T‖ < 1)
    (hpow : ∀ n : ℕ, φ (T ^ n) = T' ^ n) :
    φ (invSqrtOneSub T) = invSqrtOneSub T' := by
  have hs : Summable fun n : ℕ ↦ ((Ring.multichoose (1 / 2 : ℝ) n : ℝ) : ℂ) • T ^ n :=
    (summable_norm_invSqrtOneSub hT).of_norm
  rw [invSqrtOneSub_def, invSqrtOneSub_def, φ.map_tsum hs]
  refine tsum_congr fun n ↦ ?_
  rw [Complex.coe_smul, φ.map_smul, hpow n, ← Complex.coe_smul]

/-- Kato square-root factor `(1 - (P - P₀)^2)^{-1/2}` for two operators `P, P₀`. -/
def katoS_op {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (P P₀ : R) : R :=
  invSqrtOneSub ((P - P₀) ^ 2)
theorem katoS_op_def {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (P P₀ : R) :
    katoS_op P P₀ = invSqrtOneSub ((P - P₀) ^ 2) := by rfl

/-- Kato transformation `U = (1 - (P - P₀)^2)^{-1/2} (P P₀ + (1 - P)(1 - P₀))`. -/
def katoU_op {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (P P₀ : R) : R :=
  katoS_op P P₀ * (P * P₀ + (1 - P) * (1 - P₀))
theorem katoU_op_def {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (P P₀ : R) :
    katoU_op P P₀ = katoS_op P P₀ * (P * P₀ + (1 - P) * (1 - P₀)) := by rfl

/-- Inverse Kato transformation `U⁻¹ = (P₀ P + (1 - P₀)(1 - P)) (1 - (P - P₀)^2)^{-1/2}`. -/
def katoUInv_op {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (P P₀ : R) : R :=
  (P₀ * P + (1 - P₀) * (1 - P)) * katoS_op P P₀
theorem katoUInv_op_def {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (P P₀ : R) :
    katoUInv_op P P₀ = (P₀ * P + (1 - P₀) * (1 - P)) * katoS_op P P₀ := by rfl

theorem idemp_comm_sub_sq {R : Type*} [Ring R] {P P₀ : R}
    (hP : P * P = P) (hP₀ : P₀ * P₀ = P₀) :
    P * (P - P₀) ^ 2 = (P - P₀) ^ 2 * P ∧ P₀ * (P - P₀) ^ 2 = (P - P₀) ^ 2 * P₀ := by
  have h1 : P * (P * P) = P := by rw [← mul_assoc, hP, hP]
  have h2 : P * (P * P₀) = P * P₀ := by rw [← mul_assoc, hP]
  have h3 : P * (P₀ * P₀) = P * P₀ := by rw [hP₀]
  have h4 : P₀ * (P * P) = P₀ * P := by rw [hP]
  have h5 : P₀ * (P₀ * P) = P₀ * P := by rw [← mul_assoc, hP₀]
  have h6 : P₀ * (P₀ * P₀) = P₀ := by rw [← mul_assoc, hP₀, hP₀]
  rw [sq]; refine ⟨?_, ?_⟩
  · calc P * ((P - P₀) * (P - P₀)) = P - P * (P₀ * P) := by
          noncomm_ring; simp only [h1, h2, h3]; abel
      _ = ((P - P₀) * (P - P₀)) * P := by noncomm_ring; simp only [h1, h4, h5]; abel
  · calc P₀ * ((P - P₀) * (P - P₀)) = P₀ - P₀ * (P * P₀) := by
          noncomm_ring; simp only [h4, h5, h6]; abel
      _ = ((P - P₀) * (P - P₀)) * P₀ := by noncomm_ring; simp only [h2, h3, h6]; abel

theorem idemp_pair_prod {R : Type*} [Ring R] {P P₀ : R}
    (hP : P * P = P) (hP₀ : P₀ * P₀ = P₀) :
    (P * P₀ + (1 - P) * (1 - P₀)) * (P₀ * P + (1 - P₀) * (1 - P)) = 1 - (P - P₀) ^ 2 ∧
      (P₀ * P + (1 - P₀) * (1 - P)) * (P * P₀ + (1 - P) * (1 - P₀)) = 1 - (P - P₀) ^ 2 := by
  have h2 : P * (P * P₀) = P * P₀ := by rw [← mul_assoc, hP]
  have h5 : P₀ * (P₀ * P) = P₀ * P := by rw [← mul_assoc, hP₀]
  rw [sq]; refine ⟨?_, ?_⟩
  · calc (P * P₀ + (1 - P) * (1 - P₀)) * (P₀ * P + (1 - P₀) * (1 - P))
        = 1 - P - P₀ + P * P₀ + P₀ * P := by noncomm_ring; simp only [h5, hP, hP₀]; abel
      _ = 1 - (P - P₀) * (P - P₀) := by noncomm_ring; simp only [hP, hP₀]; abel
  · calc (P₀ * P + (1 - P₀) * (1 - P)) * (P * P₀ + (1 - P) * (1 - P₀))
        = 1 - P - P₀ + P * P₀ + P₀ * P := by noncomm_ring; simp only [h2, hP, hP₀]; abel
      _ = 1 - (P - P₀) * (P - P₀) := by noncomm_ring; simp only [hP, hP₀]; abel

theorem katoU_op_mul_katoUInv_op {R : Type*} [NormedRing R] [CompleteSpace R]
    [NormedAlgebra ℂ R] {P P₀ : R} (hP : P * P = P) (hP₀ : P₀ * P₀ = P₀)
    (hnorm : ‖(P - P₀) ^ 2‖ < 1) :
    katoU_op P P₀ * katoUInv_op P P₀ = 1 ∧ katoUInv_op P P₀ * katoU_op P P₀ = 1 := by
  obtain ⟨hAB, hBA⟩ := idemp_pair_prod hP hP₀
  obtain ⟨hcP, hcP₀⟩ := idemp_comm_sub_sq hP hP₀
  have hcomm : (1 - (P - P₀) ^ 2) * katoS_op P P₀ = katoS_op P P₀ * (1 - (P - P₀) ^ 2) :=
    invSqrtOneSub_comm hnorm (by noncomm_ring)
  have hsq : katoS_op P P₀ * katoS_op P P₀ * (1 - (P - P₀) ^ 2) = 1 :=
    invSqrtOneSub_sq_mul_one_sub hnorm
  set S := katoS_op P P₀; set A := P * P₀ + (1 - P) * (1 - P₀); set B := P₀ * P + (1 - P₀) * (1 - P)
  refine ⟨?_, ?_⟩
  · calc (S * A) * (B * S) = S * ((A * B) * S) := by simp only [mul_assoc]
      _ = S * ((1 - (P - P₀) ^ 2) * S) := by rw [hAB]
      _ = S * S * (1 - (P - P₀) ^ 2) := by rw [hcomm, ← mul_assoc]
      _ = 1 := hsq
  · have hBsq : B * (P - P₀) ^ 2 = (P - P₀) ^ 2 * B := by
      have h1 : (P₀ * P) * (P - P₀) ^ 2 = (P - P₀) ^ 2 * (P₀ * P) := by
        rw [mul_assoc, hcP, ← mul_assoc, hcP₀, mul_assoc]
      have hB : B = 1 - P - P₀ + P₀ * P + P₀ * P := by dsimp [B]; noncomm_ring
      rw [hB, add_mul, add_mul, sub_mul, sub_mul, mul_add, mul_add, mul_sub, mul_sub,
        one_mul, mul_one, hcP, hcP₀, h1]
    have hc : B * S = S * B := invSqrtOneSub_comm hnorm hBsq
    have hcomm2 : B * (S * S) = (S * S) * B := by rw [← mul_assoc, hc, mul_assoc, hc, ← mul_assoc]
    calc (B * S) * (S * A) = (B * (S * S)) * A := by simp only [mul_assoc]
      _ = (S * S) * (B * A) := by rw [hcomm2, mul_assoc]
      _ = S * S * (1 - (P - P₀) ^ 2) := by rw [hBA]
      _ = 1 := hsq

theorem katoU_op_mul_right_eq_left_mul {R : Type*} [NormedRing R] [CompleteSpace R]
    [NormedAlgebra ℂ R] {P P₀ : R} (hP : P * P = P) (hP₀ : P₀ * P₀ = P₀)
    (hnorm : ‖(P - P₀) ^ 2‖ < 1) :
    katoU_op P P₀ * P₀ = P * katoU_op P P₀ ∧
      katoU_op P P₀ * P₀ = katoS_op P P₀ * P * P₀ := by
  have h1 : katoU_op P P₀ * P₀ = katoS_op P P₀ * P * P₀ := by
    rw [katoU_op_def, mul_assoc, mul_assoc]; congr 1
    rw [add_mul, mul_assoc, hP₀, mul_sub, mul_one, sub_mul, mul_assoc (1 - P), hP₀, sub_self,
      add_zero]
  have hcomm : P * katoS_op P P₀ = katoS_op P P₀ * P :=
    invSqrtOneSub_comm hnorm (idemp_comm_sub_sq hP hP₀).1
  have h2 : P * katoU_op P P₀ = katoS_op P P₀ * P * P₀ := by
    rw [katoU_op_def, ← mul_assoc, hcomm, mul_assoc, mul_assoc]; congr 1
    rw [mul_add, ← mul_assoc, hP, ← mul_assoc P, mul_sub P 1 P, mul_one, hP, sub_self, zero_mul,
      add_zero]
  exact ⟨h1.trans h2.symm, h1⟩

/-- Kato transformation `U_X : X →L[ℂ] X` for a complexified operator family `LC`. -/
def katoU_X (LC : ℂ → ℂ → (YSpace →L[ℂ] XSpace)) (p : ℕ) (r₀ : ℝ) (μ ε : ℂ) : XSpace →L[ℂ] XSpace :=
  katoU_op (katoP_X LC p r₀ μ ε) (katoP_X LC p r₀ (muBar p) 0)
theorem katoU_X_def (LC : ℂ → ℂ → (YSpace →L[ℂ] XSpace)) (p : ℕ) (r₀ : ℝ) (μ ε : ℂ) :
    katoU_X LC p r₀ μ ε = katoU_op (katoP_X LC p r₀ μ ε) (katoP_X LC p r₀ (muBar p) 0) := by rfl

/-- Kato transformation `U_Y : Y →L[ℂ] Y` for a complexified operator family `LC`. -/
def katoU_Y (LC : ℂ → ℂ → (YSpace →L[ℂ] XSpace)) (p : ℕ) (r₀ : ℝ) (μ ε : ℂ) : YSpace →L[ℂ] YSpace :=
  katoU_op (katoP_Y LC p r₀ μ ε) (katoP_Y LC p r₀ (muBar p) 0)
theorem katoU_Y_def (LC : ℂ → ℂ → (YSpace →L[ℂ] XSpace)) (p : ℕ) (r₀ : ℝ) (μ ε : ℂ) :
    katoU_Y LC p r₀ μ ε = katoU_op (katoP_Y LC p r₀ μ ε) (katoP_Y LC p r₀ (muBar p) 0) := by rfl

/-- Real-parameter Kato transformation `U_X : X →L[ℂ] X` for `LOp S μ ε`. -/
def katoUX (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) : XSpace →L[ℂ] XSpace :=
  katoU_op (katoPX S p r₀ μ ε) (katoPX S p r₀ (muBar p) 0)
theorem katoUX_def (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) :
    katoUX S p r₀ μ ε = katoU_op (katoPX S p r₀ μ ε) (katoPX S p r₀ (muBar p) 0) := by rfl

/-- Real-parameter inverse Kato transformation `U_X⁻¹ : X →L[ℂ] X` for `LOp S μ ε`. -/
def katoUXInv (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) : XSpace →L[ℂ] XSpace :=
  katoUInv_op (katoPX S p r₀ μ ε) (katoPX S p r₀ (muBar p) 0)
theorem katoUXInv_def (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) :
    katoUXInv S p r₀ μ ε = katoUInv_op (katoPX S p r₀ μ ε) (katoPX S p r₀ (muBar p) 0) := by rfl

/-- Real-parameter Kato transformation `U_Y : Y →L[ℂ] Y` for `LOp S μ ε`. -/
def katoU (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) : YSpace →L[ℂ] YSpace :=
  katoU_op (katoP S p r₀ μ ε) (katoP S p r₀ (muBar p) 0)
theorem katoU_def (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) :
    katoU S p r₀ μ ε = katoU_op (katoP S p r₀ μ ε) (katoP S p r₀ (muBar p) 0) := by rfl

/-- Real-parameter inverse Kato transformation `U_Y⁻¹ : Y →L[ℂ] Y` for `LOp S μ ε`. -/
def katoUInv (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) : YSpace →L[ℂ] YSpace :=
  katoUInv_op (katoP S p r₀ μ ε) (katoP S p r₀ (muBar p) 0)
theorem katoUInv_def (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) :
    katoUInv S p r₀ μ ε = katoUInv_op (katoP S p r₀ μ ε) (katoP S p r₀ (muBar p) 0) := by rfl

theorem inclYX_katoU (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ)
    (hnormY : ‖(katoP S p r₀ μ ε - katoP S p r₀ (muBar p) 0) ^ 2‖ < 1)
    (hnormX : ‖(katoPX S p r₀ μ ε - katoPX S p r₀ (muBar p) 0) ^ 2‖ < 1) (u : YSpace) :
    inclYX (katoU S p r₀ μ ε u) = katoUX S p r₀ μ ε (inclYX u) := by
  let DY := (katoP S p r₀ μ ε - katoP S p r₀ (muBar p) 0) ^ 2
  let DX := (katoPX S p r₀ μ ε - katoPX S p r₀ (muBar p) 0) ^ 2
  have hstep (w : YSpace) : inclYX (DY w) = DX (inclYX w) := by
    simp only [DY, DX, sq, mul_apply_eq_comp, sub_apply, katoP_def, katoPX_def,
      inclYX_katoP_Y_op, map_sub]
  have hpow (n : ℕ) (v : YSpace) : inclYX ((DY ^ n) v) = (DX ^ n) (inclYX v) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hstep, ih]
  have hs (v : YSpace) : inclYX (katoS_op (katoP S p r₀ μ ε) (katoP S p r₀ (muBar p) 0) v) =
      katoS_op (katoPX S p r₀ μ ε) (katoPX S p r₀ (muBar p) 0) (inclYX v) := by
    have hsY := ((summable_norm_invSqrtOneSub hnormY).of_norm).hasSum.mapL
      (ContinuousLinearMap.apply ℂ YSpace v)
    have hsX := ((summable_norm_invSqrtOneSub hnormX).of_norm).hasSum.mapL
      (ContinuousLinearMap.apply ℂ XSpace (inclYX v))
    change inclYX (ContinuousLinearMap.apply ℂ YSpace v
      (∑' n : ℕ, ((Ring.multichoose (1 / 2 : ℝ) n : ℝ) : ℂ) • DY ^ n)) =
      ContinuousLinearMap.apply ℂ XSpace (inclYX v)
        (∑' n : ℕ, ((Ring.multichoose (1 / 2 : ℝ) n : ℝ) : ℂ) • DX ^ n)
    rw [← hsY.tsum_eq, ← hsX.tsum_eq, inclYX.map_tsum hsY.summable]
    exact tsum_congr fun n ↦ by
      simp only [ContinuousLinearMap.apply_apply, map_smul]; congr 1; exact hpow n v
  rw [katoU_def, katoUX_def, katoU_op_def, katoU_op_def]
  simp only [mul_apply_eq_comp, hs]; congr 1
  simp only [add_apply, sub_apply, one_apply_eq_self, mul_apply_eq_comp,
    katoP_def, katoPX_def, inclYX_katoP_Y_op, map_add, map_sub]

theorem analyticAt_katoU_X {LC : ℂ → ℂ → (YSpace →L[ℂ] XSpace)} {p : ℕ} (hp : 2 ≤ p) {r₀ : ℝ}
    (hr₀ : IsSpectralGapRadius p r₀)
    (hLC : AnalyticAt ℂ (fun z : ℂ × ℂ ↦ LC z.1 z.2) ((muBar p : ℂ), 0))
    (hLC0 : LC (muBar p : ℂ) 0 = L0 (muBar p)) :
    AnalyticAt ℂ (fun z : ℂ × ℂ ↦ katoU_X LC p r₀ z.1 z.2) ((muBar p : ℂ), 0) := by
  have hP := analyticAt_katoP_X hp hr₀ hLC hLC0
  exact (analyticAt_invSqrtOneSub.comp_of_eq ((hP.sub analyticAt_const).pow 2) (by simp)).mul
    ((hP.mul analyticAt_const).add ((analyticAt_const.sub hP).mul analyticAt_const))

theorem analyticAt_katoU_Y {LC : ℂ → ℂ → (YSpace →L[ℂ] XSpace)} {p : ℕ} (hp : 2 ≤ p) {r₀ : ℝ}
    (hr₀ : IsSpectralGapRadius p r₀)
    (hLC : AnalyticAt ℂ (fun z : ℂ × ℂ ↦ LC z.1 z.2) ((muBar p : ℂ), 0))
    (hLC0 : LC (muBar p : ℂ) 0 = L0 (muBar p)) :
    AnalyticAt ℂ (fun z : ℂ × ℂ ↦ katoU_Y LC p r₀ z.1 z.2) ((muBar p : ℂ), 0) := by
  have hP := analyticAt_katoP_Y hp hr₀ hLC hLC0
  exact (analyticAt_invSqrtOneSub.comp_of_eq ((hP.sub analyticAt_const).pow 2) (by simp)).mul
    ((hP.mul analyticAt_const).add ((analyticAt_const.sub hP).mul analyticAt_const))

theorem katoU_op_image_range {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (P P₀ : E →L[ℂ] E) (hP : P * P = P) (hP₀ : P₀ * P₀ = P₀)
    (hnorm : ‖(P - P₀) ^ 2‖ < 1) :
    ⇑(katoU_op P P₀) '' (LinearMap.range P₀.toLinearMap : Set E) =
      (LinearMap.range P.toLinearMap : Set E) := by
  obtain ⟨hUP, -⟩ := katoU_op_mul_right_eq_left_mul hP hP₀ hnorm
  obtain ⟨hUU, -⟩ := katoU_op_mul_katoUInv_op hP hP₀ hnorm
  ext y; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨katoU_op P P₀ v, (congrArg (fun M : E →L[ℂ] E ↦ M v) hUP).symm⟩
  · rintro ⟨w, rfl⟩
    refine ⟨P₀ (katoUInv_op P P₀ (P w)), ⟨katoUInv_op P P₀ (P w), rfl⟩, ?_⟩
    have h1 := congrArg (fun M : E →L[ℂ] E ↦ M (katoUInv_op P P₀ (P w))) hUP
    have h2 := congrArg (fun M : E →L[ℂ] E ↦ M (P w)) hUU
    have h3 := congrArg (fun M : E →L[ℂ] E ↦ M w) hP
    exact h1.trans ((congrArg (⇑P) h2).trans h3)

/-! ### 3. Unperturbed spectral subspace `V_{μ̄_p, 0}` and `finrank = 2` -/

private theorem kIdx_ne_kPrimeIdx {p : ℕ} (hp : 2 ≤ p) : kIdx p ≠ kPrimeIdx p := by
  rw [kPrimeIdx_def]; omega
private theorem omegaStar_pos {p : ℕ} (hp : 2 ≤ p) : 0 < omegaStar p := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  rw [omegaStar_def]; nlinarith
private theorem add_muBar_ne_zero {p : ℕ} (hp : 2 ≤ p) {j : ℤ} {σ : Sign}
    (hw : omegaVal j σ (muBar p) = omegaStar p) : (j : ℝ) + muBar p ≠ 0 := fun h0 ↦ by
  have hω0 : omegaVal j σ (muBar p) = 0 := by simp [omegaVal_def, OmegaVal_def, h0]
  linarith [omegaStar_pos hp]

private theorem fEig_ne_zero {j : ℤ} {σ : Sign} {μ : ℝ} (hj : (j : ℝ) + μ ≠ 0) :
    fEig j σ μ ≠ 0 := fun h0 ↦ by
  have hOm : 0 < OmegaVal j μ := by rw [OmegaVal_def]; exact Real.sqrt_pos.2 (abs_pos.2 hj)
  have hc := congrArg (fun u : YSpace ↦ u.coeff j 1) h0
  simp only [coeff_fEig, ↓reduceIte, fEigVec_apply_one, CircleSobolev.coeff_zero, Pi.zero_apply,
    PiLp.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero, one_div, inv_eq_zero] at hc
  rcases hc with hsq | hcs
  · exact (Real.sqrt_pos.2 (by positivity)).ne' hsq
  · cases σ <;> simp [I_ne_zero] at hcs

theorem R0_XY_fEig {μ : ℝ} {z : ℂ}
    (hlam : ∀ j' : ℤ, ∀ σ' : Sign, z ≠ I * (omegaVal j' σ' μ : ℂ)) (j : ℤ) (σ : Sign) :
    R0_XY μ z (inclYX (fEig j σ μ)) = (z - I * (omegaVal j σ μ : ℂ))⁻¹ • fEig j σ μ := by
  have h1 := R0_XY_L0_eq hlam (fEig j σ μ)
  rw [L0_fEig, ← sub_smul, map_smul] at h1
  rw [← one_smul ℂ (R0_XY μ z _), ← inv_mul_cancel₀ (sub_ne_zero.2 (hlam j σ)), mul_smul, h1]

theorem katoP_zero_fEig (S : StokesWaveFamily) {p : ℕ} (hp : 2 ≤ p) {r₀ : ℝ}
    (hr₀ : IsSpectralGapRadius p r₀) {j : ℤ} {σ : Sign}
    (hw : omegaVal j σ (muBar p) = omegaStar p) :
    katoP S p r₀ (muBar p) 0 (fEig j σ (muBar p)) = fEig j σ (muBar p) := by
  let c : ℂ := I * (omegaStar p : ℂ)
  have hsph : ∀ z ∈ sphere c |r₀|, ∀ j' : ℤ, ∀ σ' : Sign,
      z ≠ I * (omegaVal j' σ' (muBar p) : ℂ) := fun z hz ↦
    isSpectralGap_sphere hp hr₀ (by simpa [c, abs_of_pos hr₀.1] using hz)
  have hcont : ContinuousOn (R0_XY (muBar p)) (Cycle.trace (circleCycle c r₀)) := by
    rw [Cycle.trace_circleCycle]; exact continuousOn_R0_XY_sphere hsph
  have hcomm := Cycle.integral_comp_comm
    (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont hγ)
    (ContinuousLinearMap.apply ℂ YSpace (inclYX (fEig j σ (muBar p))))
  rw [katoP_def, katoP_Y_op_def, ContinuousLinearMap.comp_apply, katoP_XY_op_def, LOp_zero]
  simp only [perturbedResXY_op_self (muBar p), ← Cycle.integral_circleCycle]
  change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • (ContinuousLinearMap.apply ℂ YSpace
    (inclYX (fEig j σ (muBar p)))) (Cycle.integral (R0_XY (muBar p)) (circleCycle c r₀)) = _
  rw [← hcomm]; simp only [ContinuousLinearMap.apply_apply]
  have hcongr : Cycle.integral (fun z ↦ R0_XY (muBar p) z (inclYX (fEig j σ (muBar p))))
      (circleCycle c r₀) =
      Cycle.integral (fun z : ℂ ↦ (z - c)⁻¹ • fEig j σ (muBar p)) (circleCycle c r₀) :=
    Cycle.integral_congr fun z hz ↦ by
      rw [Cycle.trace_circleCycle] at hz; rw [R0_XY_fEig (hsph z hz) j σ, hw]
  rw [hcongr, Cycle.integral_smul_const, smul_smul]
  have hnotmem : c ∉ Cycle.trace (circleCycle c r₀) := by
    rw [Cycle.trace_circleCycle, Metric.mem_sphere, dist_self, abs_of_pos hr₀.1]; exact hr₀.1.ne
  have hwn := Cycle.windingNumber_eq_integral_of_not_mem_trace (circleCycle c r₀) hnotmem
  rw [Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by simpa using hr₀.1)] at hwn
  rw [← hwn, one_smul]

private theorem integral_pole_cancel_eq_zero {c : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {g : ℂ → E2} (hdiff : DifferentiableOn ℂ g (Metric.ball c (3 / 2 * r₀))) :
    Cycle.integral g (circleCycle c r₀) = 0 :=
  Cycle.homologyCauchyTheorem Metric.isOpen_ball (Cycle.isIn_iff.2 fun z hz ↦ by
      rw [Cycle.trace_circleCycle, abs_of_pos hr₀] at hz
      rw [Metric.mem_ball, Metric.mem_sphere.1 hz]; linarith) hdiff
    (Cycle.isNullHomologous_iff.2 fun w hw ↦
      Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hr₀.le <| by
        linarith [not_lt.1 (mt Metric.mem_ball.2 hw)])

theorem range_katoP_zero_eq_span (S : StokesWaveFamily) {p : ℕ} (hp : 2 ≤ p) {r₀ : ℝ}
    (hr₀ : IsSpectralGapRadius p r₀) :
    LinearMap.range (katoP S p r₀ (muBar p) 0).toLinearMap =
      Submodule.span ℂ ({fEig (kPrimeIdx p) .pos (muBar p),
        fEig (kIdx p) .neg (muBar p)} : Set YSpace) := by
  let c : ℂ := I * (omegaStar p : ℂ)
  let μ₀ := muBar p
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    rw [Set.pair_comm, ← unperturbed_eigenspace_eq_span hp]
    refine CircleSobolev.ext <| funext fun n ↦ ?_
    rw [← sub_eq_zero]
    let φ : YSpace →L[ℂ] E2 := (CircleSobolev.coeffCLM n).comp (L0 μ₀ - c • inclYX)
    suffices hφ : φ (katoP S p r₀ μ₀ 0 v) = 0 by simpa [φ] using hφ
    have hsph : ∀ z ∈ sphere c |r₀|, ∀ j' : ℤ, ∀ σ' : Sign,
        z ≠ I * (omegaVal j' σ' μ₀ : ℂ) := fun z hz ↦
      isSpectralGap_sphere hp hr₀ (by simpa [c, μ₀, abs_of_pos hr₀.1] using hz)
    have hcont : ContinuousOn (R0_XY μ₀) (Cycle.trace (circleCycle c r₀)) := by
      rw [Cycle.trace_circleCycle]; exact continuousOn_R0_XY_sphere hsph
    have hcomm := Cycle.integral_comp_comm
      (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont hγ)
      (φ.comp (ContinuousLinearMap.apply ℂ YSpace (inclYX v)))
    have hP : φ (katoP S p r₀ μ₀ 0 v) = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        Cycle.integral (fun z : ℂ ↦ φ (R0_XY μ₀ z (inclYX v))) (circleCycle c r₀) := by
      rw [katoP_def, katoP_Y_op_def, ContinuousLinearMap.comp_apply, katoP_XY_op_def, LOp_zero]
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, smul_apply,
        ← Cycle.integral_circleCycle, show muBar p = μ₀ from rfl, perturbedResXY_op_self μ₀,
        map_smul]
      change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • (φ.comp (ContinuousLinearMap.apply ℂ YSpace
        (inclYX v))) (Cycle.integral (R0_XY μ₀) (circleCycle c r₀)) = _
      rw [← hcomm]; rfl
    rw [hP]
    suffices hzero :
        Cycle.integral (fun z : ℂ ↦ φ (R0_XY μ₀ z (inclYX v))) (circleCycle c r₀) = 0 by
      rw [hzero, smul_zero]
    let U : Set ℂ := Metric.ball c (3 / 2 * r₀)
    have hd_not_mem (σ : Sign) (hne : (n, σ) ≠ (kIdx p, .neg) ∧ (n, σ) ≠ (kPrimeIdx p, .pos)) :
        DifferentiableOn ℂ (fun z : ℂ ↦ (z - I * (omegaVal n σ μ₀ : ℂ))⁻¹) U :=
      (differentiableOn_id.sub (differentiableOn_const _)).inv fun z hz h0 ↦ by
        have h1 : dist c z < 3 / 2 * r₀ := by rw [dist_comm]; exact Metric.mem_ball.1 hz
        have h2 : dist c (I * (omegaVal n σ μ₀ : ℂ)) = |omegaVal n σ μ₀ - omegaStar p| := by
          rw [dist_comm, dist_eq_norm, ← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_I,
            one_mul, Complex.norm_real, Real.norm_eq_abs]
        rw [sub_eq_zero.1 h0, h2] at h1; linarith [hr₀.2 n σ hne.1 hne.2, hr₀.1]
    have hphi_val {z : ℂ} (hz : z ∈ sphere c |r₀|) :
        φ (R0_XY μ₀ z (inclYX v)) = (z - c) • (R0_XY μ₀ z (inclYX v)).coeff n - v.coeff n := by
      have hres := L0_R0_XY_eq (hsph z hz) (inclYX v)
      have hsub : (L0 μ₀ - c • inclYX) (R0_XY μ₀ z (inclYX v)) =
          (z - c) • inclYX (R0_XY μ₀ z (inclYX v)) - inclYX v := by
        simp only [sub_apply, smul_apply, sub_smul]; rw [sub_eq_iff_eq_add.1 hres]; abel
      dsimp only [φ, ContinuousLinearMap.coe_comp, Function.comp_apply]
      rw [hsub, map_sub, map_smul, CircleSobolev.coeffCLM_apply, CircleSobolev.coeffCLM_apply,
        coeff_inclYX, coeff_inclYX]
    let a₀ : ℂ := I * ((n : ℂ) + (μ₀ : ℂ))
    let Ωc : ℂ := (OmegaVal n μ₀ : ℂ)
    have hΩsq : ((|(n : ℝ) + μ₀| : ℝ) : ℂ) = Ωc ^ 2 := by
      dsimp only [Ωc]; rw [OmegaVal_def]; exact_mod_cast (Real.sq_sqrt (abs_nonneg _)).symm
    have hdet (z : ℂ) : (z - I * ((n : ℂ) + (μ₀ : ℂ))) ^ 2 + ((|(n : ℝ) + μ₀| : ℝ) : ℂ) =
        (z - I * (omegaVal n .pos μ₀ : ℂ)) * (z - I * (omegaVal n .neg μ₀ : ℂ)) := by
      simp only [omegaVal_def, Sign.toReal_pos, Sign.toReal_neg, hΩsq]; dsimp only [Ωc]
      push_cast; ring_nf; simp [I_sq]
    let toE2 := ((WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)).symm.toContinuousLinearEquiv).differentiable
    by_cases hk : n = kIdx p
    · subst hk
      have hc_eq : I * (omegaVal (kIdx p) .neg μ₀ : ℂ) = c := by simp [c, μ₀, omegaVal_kIdx_neg hp]
      have hpos_ne : (kIdx p, Sign.pos) ≠ (kIdx p, .neg) ∧
          (kIdx p, Sign.pos) ≠ (kPrimeIdx p, .pos) :=
        ⟨by simp, fun h ↦ kIdx_ne_kPrimeIdx hp (Prod.mk.inj h).1⟩
      let g : ℂ → E2 := fun z ↦ WithLp.toLp 2
        ![(-I * Ωc * v.coeff (kIdx p) 0 + Ωc ^ 2 * v.coeff (kIdx p) 1) *
            (z - I * (omegaVal (kIdx p) .pos μ₀ : ℂ))⁻¹,
          (-v.coeff (kIdx p) 0 - I * Ωc * v.coeff (kIdx p) 1) *
            (z - I * (omegaVal (kIdx p) .pos μ₀ : ℂ))⁻¹]
      have hcongr : EqOn (fun z ↦ φ (R0_XY μ₀ z (inclYX v))) g
          (Cycle.trace (circleCycle c r₀)) := fun z hz ↦ by
        rw [Cycle.trace_circleCycle] at hz
        have hzc : z - c ≠ 0 := fun h0 ↦ hr₀.1.ne <| by
          simpa [sub_eq_zero.1 h0, abs_of_pos hr₀.1] using hz
        have hzp := sub_ne_zero.2 (hsph z hz (kIdx p) .pos)
        dsimp only; rw [hphi_val hz]; refine ext_E2 ?_ ?_
        · simp only [g, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, coeff_R0_XY_zero (hsph z hz),
            coeff_inclYX, hdet, hc_eq, Matrix.cons_val_zero]
          field_simp [hzc, hzp]
          simp only [omegaVal_def, Sign.toReal_pos, hΩsq]; dsimp only [Ωc]; push_cast; ring
        · simp only [g, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, coeff_R0_XY_one (hsph z hz),
            coeff_inclYX, hdet, hc_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
          field_simp [hzc, hzp]
          simp only [omegaVal_def, Sign.toReal_pos]; dsimp only [Ωc]; push_cast; ring
      rw [Cycle.integral_congr hcongr]
      exact integral_pole_cancel_eq_zero hr₀.1 <| toE2.comp_differentiableOn <|
        differentiableOn_pi.2 fun i ↦ by
          fin_cases i <;> exact (differentiableOn_const _).mul (hd_not_mem .pos hpos_ne)
    · by_cases hkp : n = kPrimeIdx p
      · subst hkp
        have hc_eq : I * (omegaVal (kPrimeIdx p) .pos μ₀ : ℂ) = c := by
          simp [c, μ₀, omegaVal_kPrimeIdx_pos hp]
        have hneg_ne : (kPrimeIdx p, Sign.neg) ≠ (kIdx p, .neg) ∧
            (kPrimeIdx p, Sign.neg) ≠ (kPrimeIdx p, .pos) :=
          ⟨fun h ↦ (kIdx_ne_kPrimeIdx hp).symm (Prod.mk.inj h).1, by simp⟩
        let g : ℂ → E2 := fun z ↦ WithLp.toLp 2
          ![(I * Ωc * v.coeff (kPrimeIdx p) 0 + Ωc ^ 2 * v.coeff (kPrimeIdx p) 1) *
              (z - I * (omegaVal (kPrimeIdx p) .neg μ₀ : ℂ))⁻¹,
            (-v.coeff (kPrimeIdx p) 0 + I * Ωc * v.coeff (kPrimeIdx p) 1) *
              (z - I * (omegaVal (kPrimeIdx p) .neg μ₀ : ℂ))⁻¹]
        have hcongr : EqOn (fun z ↦ φ (R0_XY μ₀ z (inclYX v))) g
            (Cycle.trace (circleCycle c r₀)) := fun z hz ↦ by
          rw [Cycle.trace_circleCycle] at hz
          have hzc : z - c ≠ 0 := fun h0 ↦ hr₀.1.ne <| by
            simpa [sub_eq_zero.1 h0, abs_of_pos hr₀.1] using hz
          have hzn := sub_ne_zero.2 (hsph z hz (kPrimeIdx p) .neg)
          dsimp only; rw [hphi_val hz]; refine ext_E2 ?_ ?_
          · simp only [g, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
              coeff_R0_XY_zero (hsph z hz), coeff_inclYX, hdet, hc_eq, Matrix.cons_val_zero]
            field_simp [hzc, hzn]
            simp only [omegaVal_def, Sign.toReal_neg, hΩsq]; dsimp only [Ωc]; push_cast; ring
          · simp only [g, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
              coeff_R0_XY_one (hsph z hz), coeff_inclYX, hdet, hc_eq, Matrix.cons_val_one,
              Matrix.cons_val_zero]
            field_simp [hzc, hzn]
            simp only [omegaVal_def, Sign.toReal_neg]; dsimp only [Ωc]; push_cast; ring
        rw [Cycle.integral_congr hcongr]
        exact integral_pole_cancel_eq_zero hr₀.1 <| toE2.comp_differentiableOn <|
          differentiableOn_pi.2 fun i ↦ by
            fin_cases i <;> exact (differentiableOn_const _).mul (hd_not_mem .neg hneg_ne)
      · have hp_ne : (n, Sign.pos) ≠ (kIdx p, .neg) ∧ (n, Sign.pos) ≠ (kPrimeIdx p, .pos) :=
          ⟨by simp, fun h ↦ hkp (Prod.mk.inj h).1⟩
        have hn_ne : (n, Sign.neg) ≠ (kIdx p, .neg) ∧ (n, Sign.neg) ≠ (kPrimeIdx p, .pos) :=
          ⟨fun h ↦ hk (Prod.mk.inj h).1, by simp⟩
        let g : ℂ → E2 := fun z ↦ WithLp.toLp 2
          ![(z - c) * ((z - a₀) * v.coeff n 0 + Ωc ^ 2 * v.coeff n 1) *
              (z - I * (omegaVal n .pos μ₀ : ℂ))⁻¹ *
              (z - I * (omegaVal n .neg μ₀ : ℂ))⁻¹ - v.coeff n 0,
            (z - c) * (-v.coeff n 0 + (z - a₀) * v.coeff n 1) *
              (z - I * (omegaVal n .pos μ₀ : ℂ))⁻¹ *
              (z - I * (omegaVal n .neg μ₀ : ℂ))⁻¹ - v.coeff n 1]
        have hcongr : EqOn (fun z ↦ φ (R0_XY μ₀ z (inclYX v))) g
            (Cycle.trace (circleCycle c r₀)) := fun z hz ↦ by
          rw [Cycle.trace_circleCycle] at hz; dsimp only; rw [hphi_val hz]; refine ext_E2 ?_ ?_
          · simp only [g, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
              coeff_R0_XY_zero (hsph z hz), coeff_inclYX, hdet, Matrix.cons_val_zero,
              div_eq_mul_inv, mul_inv]
            rw [hΩsq]; dsimp only [a₀, Ωc]; ring
          · simp only [g, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
              coeff_R0_XY_one (hsph z hz), coeff_inclYX, hdet, Matrix.cons_val_one,
              Matrix.cons_val_zero, div_eq_mul_inv, mul_inv]
            dsimp only [a₀, Ωc]; ring
        rw [Cycle.integral_congr hcongr]
        exact integral_pole_cancel_eq_zero hr₀.1 <| toE2.comp_differentiableOn <|
          differentiableOn_pi.2 fun i ↦ by
            fin_cases i
            · exact (((((differentiableOn_id.sub (differentiableOn_const _)).mul
                (((differentiableOn_id.sub (differentiableOn_const _)).mul
                  (differentiableOn_const _)).add (differentiableOn_const _))).mul
                (hd_not_mem .pos hp_ne)).mul (hd_not_mem .neg hn_ne)).sub
                (differentiableOn_const _))
            · exact (((((differentiableOn_id.sub (differentiableOn_const _)).mul
                ((differentiableOn_const _).add ((differentiableOn_id.sub
                  (differentiableOn_const _)).mul (differentiableOn_const _)))).mul
                (hd_not_mem .pos hp_ne)).mul (hd_not_mem .neg hn_ne)).sub
                (differentiableOn_const _))
  · refine Submodule.span_le.2 ?_
    rintro u (rfl | rfl)
    · exact ⟨fEig (kPrimeIdx p) .pos (muBar p),
        katoP_zero_fEig S hp hr₀ (omegaVal_kPrimeIdx_pos hp)⟩
    · exact ⟨fEig (kIdx p) .neg (muBar p), katoP_zero_fEig S hp hr₀ (omegaVal_kIdx_neg hp)⟩

/-- Perturbed spectral subspace `V_{μ,ε} = range P(μ, ε) ⊆ Y` (`\label{lem:Kato1}`). -/
def spectralSubspaceY (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) : Submodule ℂ YSpace :=
  LinearMap.range (katoP S p r₀ μ ε).toLinearMap
theorem spectralSubspaceY_def (S : StokesWaveFamily) (p : ℕ) (r₀ μ ε : ℝ) :
    spectralSubspaceY S p r₀ μ ε = LinearMap.range (katoP S p r₀ μ ε).toLinearMap := by rfl

theorem linearIndependent_fEig_pair {p : ℕ} (hp : 2 ≤ p) :
    LinearIndependent ℂ ![fEig (kPrimeIdx p) .pos (muBar p), fEig (kIdx p) .neg (muBar p)] := by
  refine Fintype.linearIndependent_iff.2 fun g hg ↦ ?_
  have h1 := fEig_ne_zero (σ := .pos) (add_muBar_ne_zero hp (omegaVal_kPrimeIdx_pos hp))
  have h2 := fEig_ne_zero (σ := .neg) (add_muBar_ne_zero hp (omegaVal_kIdx_neg hp))
  have hne : kPrimeIdx p ≠ kIdx p := (kIdx_ne_kPrimeIdx hp).symm
  rw [Fin.sum_univ_two] at hg
  intro i; fin_cases i
  · have hc := congrArg (fun u : YSpace ↦ u.coeff (kPrimeIdx p)) hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, CircleSobolev.coeff_add,
      CircleSobolev.coeff_smul, Pi.add_apply, Pi.smul_apply, coeff_fEig, ↓reduceIte,
      hne, smul_zero, add_zero, CircleSobolev.coeff_zero, Pi.zero_apply] at hc
    exact (smul_eq_zero.1 hc).resolve_right fun hv ↦ h1 (by rw [fEig_def, hv, map_zero])
  · have hc := congrArg (fun u : YSpace ↦ u.coeff (kIdx p)) hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, CircleSobolev.coeff_add,
      CircleSobolev.coeff_smul, Pi.add_apply, Pi.smul_apply, coeff_fEig, ↓reduceIte,
      hne.symm, smul_zero, zero_add, CircleSobolev.coeff_zero, Pi.zero_apply] at hc
    exact (smul_eq_zero.1 hc).resolve_right fun hv ↦ h2 (by rw [fEig_def, hv, map_zero])

theorem finrank_spectralSubspaceY_zero (S : StokesWaveFamily) {p : ℕ} (hp : 2 ≤ p) {r₀ : ℝ}
    (hr₀ : IsSpectralGapRadius p r₀) :
    Module.finrank ℂ (spectralSubspaceY S p r₀ (muBar p) 0) = 2 := by
  have hsp : spectralSubspaceY S p r₀ (muBar p) 0 =
      Submodule.span ℂ (Set.range
        ![fEig (kPrimeIdx p) .pos (muBar p), fEig (kIdx p) .neg (muBar p)]) := by
    rw [spectralSubspaceY_def, range_katoP_zero_eq_span S hp hr₀]; congr 1; ext x; simp [or_comm]
  rw [hsp, finrank_span_eq_card (linearIndependent_fEig_pair hp), Fintype.card_fin]

theorem katoP_zero_mul_self (S : StokesWaveFamily) {p : ℕ} (hp : 2 ≤ p) {r₀ : ℝ}
    (hr₀ : IsSpectralGapRadius p r₀) :
    katoP S p r₀ (muBar p) 0 * katoP S p r₀ (muBar p) 0 = katoP S p r₀ (muBar p) 0 := by
  rw [katoP_def, LOp_zero]
  exact katoP_Y_op_mul_self hr₀.1
    (fun z hz ↦ isSpectralGap_sphere hp hr₀ (by simpa [abs_of_pos hr₀.1] using hz))
    (fun z _ ↦ by simp)

theorem katoPX_zero_mul_self (S : StokesWaveFamily) {p : ℕ} (hp : 2 ≤ p) {r₀ : ℝ}
    (hr₀ : IsSpectralGapRadius p r₀) :
    katoPX S p r₀ (muBar p) 0 * katoPX S p r₀ (muBar p) 0 = katoPX S p r₀ (muBar p) 0 := by
  rw [katoPX_def, LOp_zero]
  exact katoP_X_op_mul_self hr₀.1
    (fun z hz ↦ isSpectralGap_sphere hp hr₀ (by simpa [abs_of_pos hr₀.1] using hz))
    (fun z _ ↦ by simp)

/-- Linear isomorphism `V_{μ̄_p, 0} ≃ₗ[ℂ] V_{μ, ε}` induced by `U(μ, ε)`. -/
def katoUEquivSubspace (S : StokesWaveFamily) {p : ℕ} (hp : 2 ≤ p) {r₀ μ ε : ℝ}
    (hr₀ : IsSpectralGapRadius p r₀)
    (hP : katoP S p r₀ μ ε * katoP S p r₀ μ ε = katoP S p r₀ μ ε)
    (hnorm : ‖(katoP S p r₀ μ ε - katoP S p r₀ (muBar p) 0) ^ 2‖ < 1) :
    spectralSubspaceY S p r₀ (muBar p) 0 ≃ₗ[ℂ] spectralSubspaceY S p r₀ μ ε := by
  have hP₀ := katoP_zero_mul_self S hp hr₀
  obtain ⟨hUU, hUU'⟩ := katoU_op_mul_katoUInv_op hP hP₀ hnorm
  have himg := katoU_op_image_range (katoP S p r₀ μ ε) (katoP S p r₀ (muBar p) 0) hP hP₀ hnorm
  exact
    { toFun := fun x ↦ ⟨katoU S p r₀ μ ε x.1,
        SetLike.mem_coe.1 (himg ▸ Set.mem_image_of_mem _ (SetLike.mem_coe.2 x.2))⟩
      invFun := fun y ↦ ⟨katoUInv S p r₀ μ ε y.1, by
        have hy : y.1 ∈ (LinearMap.range (katoP S p r₀ μ ε).toLinearMap : Set YSpace) := y.2
        rw [← himg] at hy; obtain ⟨x, hx, hux⟩ := hy
        rw [← hux, katoUInv_def, ← mul_apply_eq_comp, hUU']; exact hx⟩
      left_inv := fun x ↦ Subtype.ext <| by
        simpa [katoU_def, katoUInv_def] using congrArg (fun M : YSpace →L[ℂ] YSpace ↦ M x.1) hUU'
      right_inv := fun y ↦ Subtype.ext <| by
        simpa [katoU_def, katoUInv_def] using congrArg (fun M : YSpace →L[ℂ] YSpace ↦ M y.1) hUU
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }

@[simp] theorem coe_katoUEquivSubspace_apply (S : StokesWaveFamily) {p : ℕ} (hp : 2 ≤ p)
    {r₀ μ ε : ℝ} (hr₀ : IsSpectralGapRadius p r₀)
    (hP : katoP S p r₀ μ ε * katoP S p r₀ μ ε = katoP S p r₀ μ ε)
    (hnorm : ‖(katoP S p r₀ μ ε - katoP S p r₀ (muBar p) 0) ^ 2‖ < 1)
    (x : spectralSubspaceY S p r₀ (muBar p) 0) :
    (katoUEquivSubspace S hp hr₀ hP hnorm x : YSpace) = katoU S p r₀ μ ε x.1 := by rfl

theorem finrank_spectralSubspaceY (S : StokesWaveFamily) {p : ℕ} (hp : 2 ≤ p) {r₀ μ ε : ℝ}
    (hr₀ : IsSpectralGapRadius p r₀)
    (hP : katoP S p r₀ μ ε * katoP S p r₀ μ ε = katoP S p r₀ μ ε)
    (hnorm : ‖(katoP S p r₀ μ ε - katoP S p r₀ (muBar p) 0) ^ 2‖ < 1) :
    Module.finrank ℂ (spectralSubspaceY S p r₀ μ ε) = 2 := by
  rw [← (katoUEquivSubspace S hp hr₀ hP hnorm).finrank_eq, finrank_spectralSubspaceY_zero S hp hr₀]

theorem resolvent_LUnbounded_eq (S : StokesWaveFamily) {μ₀ μ ε : ℝ} {z : ℂ}
    (hz : ∀ j : ℤ, ∀ σ : Sign, z ≠ I * (omegaVal j σ μ₀ : ℂ))
    (hunit : ‖(LOp S μ ε - L0 μ₀).comp (R0_XY μ₀ z)‖ < 1) :
    (LUnbounded S μ ε).resolvent z = inclYX.comp (perturbedResXY_op (LOp S μ ε) μ₀ z) := by
  rw [LUnbounded_eq_LUnboundedOf]
  exact resolvent_LUnboundedOf_eq (LOp S μ ε) hz (isUnit_one_sub_of_norm_lt_one hunit)

theorem sphere_subset_resolventSet_LUnbounded (S : StokesWaveFamily) {μ₀ μ ε : ℝ}
    {c : ℂ} {r₀ : ℝ}
    (hsph : ∀ z ∈ sphere c |r₀|, ∀ j : ℤ, ∀ σ : Sign, z ≠ I * (omegaVal j σ μ₀ : ℂ))
    (hunit : ∀ z ∈ sphere c |r₀|, ‖(LOp S μ ε - L0 μ₀).comp (R0_XY μ₀ z)‖ < 1) :
    sphere c |r₀| ⊆ (LUnbounded S μ ε).resolventSet := by
  rw [LUnbounded_eq_LUnboundedOf]; exact sphere_subset_resolventSet_of_op hsph hunit

end Papers.arxiv_2401_14689

end
