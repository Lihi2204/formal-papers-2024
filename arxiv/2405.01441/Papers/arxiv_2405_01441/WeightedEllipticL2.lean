module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Courtade, Max Fathi, "Stability
   of the Poincaré–Korn Inequality", arXiv:2405.01441, https://arxiv.org/abs/2405.01441, DOI:
   https://doi.org/10.1007/s00205-025-02127-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01441.WeightedEllipticInterior
public import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Interior $H^2$ Regularity and $L^2_0(\mu)$ Density of Smooth Drift-Laplacians

Interior $W^{2,2}$ elliptic regularity, smooth radial cutoffs, and $L^2_0(\mu)$ density of
$\{ L\eta : \eta \in \mathcal{D}(\top, \mathbb{R}) \}$, supporting Proposition 1 Part B of
Thomas A. Courtade and Max Fathi, *Stability of the Poincaré--Korn inequality*
(`arXiv:2405.01441v1`, `main.tex`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2405_01441.exists_testFunction_weightedEllipticOp_approx_L2`: $L^2_0(\mu)$
  density of smooth compactly supported drift-Laplacians.

## Source correspondence

- `main.tex`, Proposition 1 (`lines 109--113`), citing
  Carrapatoso--Dolbeault--Hérau--Mischler--Mouhot `[CDHMM, Theorem 1]`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_01441

open Filter InnerProductSpace Laplacian MeasureTheory ProbabilityTheory Set TopologicalSpace
  Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal
  RealInnerProductSpace

local notation "Euc" n:max => EuclideanSpace ℝ (Fin n)

private lemma sq_add_two_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma sq_add_four_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * a ^ 2 + 4 * b ^ 2 + 4 * c ^ 2 + 4 * d ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

private lemma lt_of_le_two_mul_add {a x y ε : ℝ} (h : a ≤ 2 * x + 2 * y)
    (hx : x < ε / 4) (hy : y < ε / 4) : a < ε := by
  linarith

private lemma laplacian_eq_trace_fderiv_gradient' {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Δ u x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      ((fderiv ℝ (gradient u) x :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).toLinearMap) := by
  rw [TauCeti.laplacian_eq_trace_iteratedGradientChain_one,
    TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero]

private lemma tsupport_gradient_subset {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (u : E → ℝ) : tsupport (gradient u) ⊆ tsupport u :=
  closure_minimal (fun x hx ↦ tsupport_fderiv_subset ℝ
    (subset_tsupport (fderiv ℝ u) fun h0 ↦ hx (ext_inner_right ℝ fun v ↦ by
      rw [inner_gradient_left, h0, zero_apply, inner_zero_left])))
    (isClosed_tsupport u)

private lemma tsupport_laplacian_subset {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    tsupport (fun x ↦ Δ u x) ⊆ tsupport u :=
  (closure_minimal (s := Function.support (fun x ↦ Δ u x)) (t := tsupport (gradient u))
    (fun x hx ↦ tsupport_fderiv_subset ℝ
      (subset_tsupport (fderiv ℝ (gradient u)) fun h0 ↦ hx (by
        dsimp only; rw [laplacian_eq_trace_fderiv_gradient', h0]; simp)))
    (isClosed_tsupport (gradient u))).trans (tsupport_gradient_subset u)

private lemma contDiff_gradient_of_succ' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {k : ℕ} {u : E → ℝ} (hu : ContDiff ℝ (k + 1) u) :
    ContDiff ℝ k (gradient u) :=
  ((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap).contDiff.comp
    (hu.fderiv_right (m := k) (by norm_cast))

private lemma contDiff_laplacian_of_add_two' {n : ℕ} {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (k + 2) u) :
    ContDiff ℝ k (fun x ↦ Δ u x) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hgu : ContDiff ℝ (k + 1) (gradient u) := contDiff_gradient_of_succ' hu
  have hfgu : ContDiff ℝ k (fderiv ℝ (gradient u)) :=
    hgu.fderiv_right (m := k) (by norm_cast)
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ Δ u x) =
      fun x ↦ ∑ i : Fin n, ⟪b i, fderiv ℝ (gradient u) x (b i)⟫_ℝ := by
    funext x
    rw [laplacian_eq_trace_fderiv_gradient',
      LinearMap.trace_eq_sum_inner (fderiv ℝ (gradient u) x).toLinearMap b]
    rfl
  rw [heq]
  exact ContDiff.sum fun i _ ↦ contDiff_const.inner ℝ (hfgu.clm_apply contDiff_const)

private lemma hasCompactSupport_laplacian_of' {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : HasCompactSupport u) :
    HasCompactSupport (fun x ↦ Δ u x) :=
  HasCompactSupport.of_support_subset_isCompact hu.isCompact
    ((subset_tsupport _).trans (tsupport_laplacian_subset u))

private lemma integrableOn_mul_of_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {s : Set E}
    {f g : E → ℝ} (hf : IntegrableOn f s μ) (hg : Continuous g) (hgc : HasCompactSupport g) :
    IntegrableOn (fun x ↦ f x * g x) s μ := by
  obtain ⟨M, hM⟩ := hgc.isCompact.exists_bound_of_continuousOn hg.continuousOn
  refine (hf.norm.const_mul (max M 0)).mono'
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
  have hbd : |g x| ≤ max M 0 := by
    by_cases hx : x ∈ tsupport g
    · exact (Real.norm_eq_abs _ ▸ hM x hx).trans (le_max_left _ _)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)

private lemma integrable_smul_of_tsupport_subset {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {s : Set E}
    {g f : E → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ s)
    (hf : IntegrableOn f s μ) :
    Integrable (fun x ↦ g x • f x) μ := by
  have hsub : Function.support (fun x ↦ g x • f x) ⊆ s :=
    fun x hx ↦ hgs (subset_tsupport g fun h0 ↦ hx (by simp [h0]))
  rw [← integrableOn_iff_integrable_of_support_subset hsub]
  exact (integrableOn_mul_of_hasCompactSupport hf hg hgc).congr
    (ae_of_all _ fun x ↦ mul_comm (f x) (g x))

private lemma laplacian_comp_smul {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y ↦ u (c • y)) x = c ^ 2 * Δ u (c • x) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hgrad (y : E) : gradient (fun z ↦ u (c • z)) y = c • gradient u (c • y) := by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := ((hu.of_le one_le_two).differentiable one_ne_zero (c • y)).hasGradientAt.hasFDerivAt
    have h2 : HasFDerivAt (fun z : E ↦ c • z) (c • ContinuousLinearMap.id ℝ E) y :=
      (hasFDerivAt_id y).const_smul c
    refine (h1.comp y h2).congr_fderiv ?_
    ext v
    dsimp only [E] at *
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  have hgu : ContDiff ℝ 1 (gradient u) := contDiff_gradient_of_succ' hu
  have hfd : fderiv ℝ (gradient (fun z ↦ u (c • z))) x =
      (c ^ 2) • fderiv ℝ (gradient u) (c • x) := by
    have h1 : HasFDerivAt (gradient u) (fderiv ℝ (gradient u) (c • x)) (c • x) :=
      (hgu.differentiable one_ne_zero (c • x)).hasFDerivAt
    have h2 : HasFDerivAt (fun z : E ↦ c • z) (c • ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).const_smul c
    have h3 := ((h1.comp x h2).const_smul c).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ hgrad y)
    rw [h3.fderiv]
    dsimp only [E] at *
    ext v
    simp [smul_smul, sq]
  rw [laplacian_eq_trace_fderiv_gradient', laplacian_eq_trace_fderiv_gradient', hfd]
  exact LinearMap.map_smul (LinearMap.trace ℝ E) (c ^ 2)
    (fderiv ℝ (gradient u) (c • x)).toLinearMap

/-! ### 1. Radial Bump Cutoffs and Cutoff Right-Hand Side -/

private def radialBumpTemplate (n : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) where
  rIn := 1
  rOut := 2
  rIn_pos := zero_lt_one
  rIn_lt_rOut := one_lt_two

private def radialBump (n : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  radialBumpTemplate n (R⁻¹ • x)

private lemma contDiff_radialBump (n : ℕ) (R : ℝ) : ContDiff ℝ ∞ (radialBump n R) :=
  ((radialBumpTemplate n).contDiff :
    ContDiff ℝ ∞ (radialBumpTemplate n : EuclideanSpace ℝ (Fin n) → ℝ)).comp
    (contDiff_id.const_smul R⁻¹)

private lemma radialBump_nonneg (n : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ radialBump n R x :=
  (radialBumpTemplate n).nonneg' (R⁻¹ • x)

private lemma radialBump_le_one (n : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    radialBump n R x ≤ 1 :=
  (radialBumpTemplate n).le_one

private lemma abs_radialBump_le_one (n : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    |radialBump n R x| ≤ 1 :=
  abs_le.mpr ⟨by linarith [radialBump_nonneg n R x], radialBump_le_one n R x⟩

private lemma radialBump_eq_one_of_norm_le {n : ℕ} {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ R) : radialBump n R x = 1 := by
  refine (radialBumpTemplate n).one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_le_iff₀ hR]
  simpa [radialBumpTemplate] using hx

private lemma gradient_radialBump (n : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (radialBump n R) x =
      R⁻¹ • gradient (radialBumpTemplate n : EuclideanSpace ℝ (Fin n) → ℝ) (R⁻¹ • x) := by
  let E := EuclideanSpace ℝ (Fin n)
  let χ₀ := radialBumpTemplate n
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 :=
    ((χ₀.contDiff (n := 1)).differentiable one_ne_zero (R⁻¹ • x)).hasGradientAt.hasFDerivAt
  have h2 : HasFDerivAt (fun z : E ↦ R⁻¹ • z) (R⁻¹ • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).const_smul R⁻¹
  refine (h1.comp x h2).congr_fderiv ?_
  ext v
  dsimp only [E, χ₀] at *
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]

private lemma laplacian_radialBump (n : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Δ (radialBump n R) x =
      (R⁻¹) ^ 2 * Δ (radialBumpTemplate n : EuclideanSpace ℝ (Fin n) → ℝ) (R⁻¹ • x) :=
  laplacian_comp_smul ((radialBumpTemplate n).contDiff (n := 2)) R⁻¹ x

private lemma tsupport_radialBump_subset {n : ℕ} {R : ℝ} (hR : 0 < R) :
    tsupport (radialBump n R) ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R) := by
  refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
  have hne : R⁻¹ • x ∈ Function.support (radialBumpTemplate n) :=
    fun h0 ↦ hx (by simp [radialBump, h0])
  rw [(radialBumpTemplate n).support_eq, Metric.mem_ball, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hR.le)] at hne
  rw [Metric.mem_closedBall, dist_zero_right]
  exact ((inv_mul_lt_iff₀' hR).mp hne).le

private lemma hasCompactSupport_radialBump {n : ℕ} {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (radialBump n R) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R))
    ((subset_tsupport _).trans (tsupport_radialBump_subset hR))

private lemma exists_radialBump_bounds (n : ℕ) :
    ∃ B₁ B₂ : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
      (∀ {R : ℝ}, 0 < R → ∀ x, ‖gradient (radialBump n R) x‖ ≤ B₁ * R⁻¹) ∧
      (∀ {R : ℝ}, 0 < R → ∀ x, |Δ (radialBump n R) x| ≤ B₂ * (R⁻¹) ^ 2) := by
  let χ₀ := radialBumpTemplate n
  obtain ⟨B₁, hB₁_nn, _, hgradχ₀⟩ := (χ₀.contDiff (n := 1)).exists_abs_le_and_norm_gradient_le
    χ₀.hasCompactSupport
  have hΔχ₀_cont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
      Δ (χ₀ : EuclideanSpace ℝ (Fin n) → ℝ) y) :=
    (contDiff_laplacian_of_add_two' (k := 0) (χ₀.contDiff (n := 2))).continuous
  obtain ⟨B₂, hB₂_bd⟩ := hΔχ₀_cont.bounded_above_of_compact_support
    (hasCompactSupport_laplacian_of' χ₀.hasCompactSupport)
  let B₂' : ℝ := max |B₂| 0
  have hΔχ₀ (y : EuclideanSpace ℝ (Fin n)) :
      |Δ (χ₀ : EuclideanSpace ℝ (Fin n) → ℝ) y| ≤ B₂' := by
    have h := hB₂_bd y
    rw [Real.norm_eq_abs] at h
    exact h.trans ((le_abs_self B₂).trans (le_max_left _ _))
  refine ⟨B₁, B₂', hB₁_nn, le_max_right _ _, fun {R} hR x ↦ ?_, fun {R} hR x ↦ ?_⟩
  · rw [gradient_radialBump, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), mul_comm]
    exact mul_le_mul_of_nonneg_right (hgradχ₀ _) (inv_nonneg.mpr hR.le)
  · rw [laplacian_radialBump, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hΔχ₀ _) (sq_nonneg _)

private def cutoffRHS {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasureOnCompacts μ]
    (f₀ : Lp ℝ 2 μ) (ψ : WeightedH1 μ)
    (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  radialBump n R x * f₀ x - 2 * ⟪gradient (radialBump n R) x, WeightedH1.gradL ψ x⟫_ℝ +
    (-Δ (radialBump n R) x + ⟪gradient φ x, gradient (radialBump n R) x⟫_ℝ) *
      WeightedH1.valL ψ x

private lemma exists_cutoffRHS_approx_L2 {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 2 φ)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasureOnCompacts μ]
    (f₀ : Lp ℝ 2 μ) (ψ : WeightedH1 μ)
    (hψ_ag_int : Integrable (fun x ↦ WeightedH1.valL ψ x ^ 2 * ‖gradient φ x‖ ^ 2) μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ Integrable (fun x ↦ (cutoffRHS φ f₀ ψ R x - f₀ x) ^ 2) μ ∧
      ∫ x, (cutoffRHS φ f₀ ψ R x - f₀ x) ^ 2 ∂μ < ε / 4 := by
  obtain ⟨B₁, B₂, _, _, hgrad_bd, hlap_bd⟩ := exists_radialBump_bounds n
  have hf₀_sq : Integrable (fun x ↦ f₀ x ^ 2) μ := by
    simpa using (Lp.memLp f₀).integrable_sq
  have hgψ_sq : Integrable (fun x ↦ ‖WeightedH1.gradL ψ x‖ ^ 2) μ := by
    simpa using
      (Lp.memLp (WeightedH1.gradL ψ)).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hvψ_sq : Integrable (fun x ↦ WeightedH1.valL ψ x ^ 2) μ := by
    simpa using (Lp.memLp (WeightedH1.valL ψ)).integrable_sq
  have ht1 : Tendsto
      (fun k : ℕ ↦ ∫ x, (radialBump n ((k : ℝ) + 1) x - 1) ^ 2 * f₀ x ^ 2 ∂μ)
      atTop (𝓝 0) := by
    have hmeas (k : ℕ) :
        AEStronglyMeasurable (fun x ↦ (radialBump n ((k : ℝ) + 1) x - 1) ^ 2 * f₀ x ^ 2) μ :=
      ((((contDiff_radialBump n ((k : ℝ) + 1)).continuous.sub continuous_const).pow 2
        ).aestronglyMeasurable).mul hf₀_sq.aestronglyMeasurable
    have hbd (k : ℕ) :
        ∀ᵐ x ∂μ, ‖(radialBump n ((k : ℝ) + 1) x - 1) ^ 2 * f₀ x ^ 2‖ ≤ f₀ x ^ 2 := by
      refine ae_of_all _ fun x ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      have h01 : |radialBump n ((k : ℝ) + 1) x - 1| ≤ 1 :=
        abs_le.mpr ⟨by linarith [radialBump_nonneg n ((k : ℝ) + 1) x],
          by linarith [radialBump_le_one n ((k : ℝ) + 1) x]⟩
      have hsq1 : (radialBump n ((k : ℝ) + 1) x - 1) ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h01 2
      exact (mul_le_mul_of_nonneg_right hsq1 (sq_nonneg (f₀ x))).trans_eq (one_mul _)
    have hpt : ∀ᵐ x ∂μ,
        Tendsto (fun k : ℕ ↦ (radialBump n ((k : ℝ) + 1) x - 1) ^ 2 * f₀ x ^ 2)
          atTop (𝓝 0) := by
      refine ae_of_all _ fun x ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hle : ‖x‖ ≤ (k : ℝ) + 1 := hN.trans (by exact_mod_cast hk.trans (Nat.le_succ k))
      simp [radialBump_eq_one_of_norm_le hk_pos hle]
    simpa using tendsto_integral_of_dominated_convergence (fun x ↦ f₀ x ^ 2) hmeas hf₀_sq hbd hpt
  let C_tail : ℝ :=
    16 * B₁ ^ 2 * ∫ x, ‖WeightedH1.gradL ψ x‖ ^ 2 ∂μ +
      4 * B₂ ^ 2 * ∫ x, WeightedH1.valL ψ x ^ 2 ∂μ +
      4 * B₁ ^ 2 * ∫ x, WeightedH1.valL ψ x ^ 2 * ‖gradient φ x‖ ^ 2 ∂μ
  have ht_inv2 : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
  have ht_ub : Tendsto (fun k : ℕ ↦
      4 * ∫ x, (radialBump n ((k : ℝ) + 1) x - 1) ^ 2 * f₀ x ^ 2 ∂μ +
        C_tail * (((k : ℝ) + 1)⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using (ht1.const_mul 4).add (ht_inv2.const_mul C_tail)
  obtain ⟨k, hk⟩ := (ht_ub.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))).exists
  let Rk : ℝ := (k : ℝ) + 1
  have hRk_ge1 : 1 ≤ Rk := by dsimp [Rk]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hRk_pos : 0 < Rk := by positivity
  refine ⟨Rk, hRk_ge1, ?_⟩
  have hinv4_le : (Rk⁻¹) ^ 4 ≤ (Rk⁻¹) ^ 2 := by
    have hi1 : Rk⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hRk_ge1
    have hi0 : 0 ≤ Rk⁻¹ := inv_nonneg.mpr hRk_pos.le
    have hsq1 : (Rk⁻¹) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg Rk⁻¹]
  have hpt_le (x : EuclideanSpace ℝ (Fin n)) :
      (cutoffRHS φ f₀ ψ Rk x - f₀ x) ^ 2 ≤
        4 * ((radialBump n Rk x - 1) ^ 2 * f₀ x ^ 2) +
          16 * B₁ ^ 2 * (Rk⁻¹) ^ 2 * ‖WeightedH1.gradL ψ x‖ ^ 2 +
          4 * B₂ ^ 2 * (Rk⁻¹) ^ 2 * WeightedH1.valL ψ x ^ 2 +
          4 * B₁ ^ 2 * (Rk⁻¹) ^ 2 * (WeightedH1.valL ψ x ^ 2 * ‖gradient φ x‖ ^ 2) := by
    let a := (radialBump n Rk x - 1) * f₀ x
    let b1 := -2 * ⟪gradient (radialBump n Rk) x, WeightedH1.gradL ψ x⟫_ℝ
    let c1 := -Δ (radialBump n Rk) x * WeightedH1.valL ψ x
    let d1 := ⟪gradient φ x, gradient (radialBump n Rk) x⟫_ℝ * WeightedH1.valL ψ x
    have heq : cutoffRHS φ f₀ ψ Rk x - f₀ x = a + b1 + c1 + d1 := by
      dsimp [cutoffRHS, a, b1, c1, d1]; ring
    have h4 := sq_add_four_le a b1 c1 d1
    have ha4 : 4 * a ^ 2 ≤ 4 * ((radialBump n Rk x - 1) ^ 2 * f₀ x ^ 2) := by
      dsimp [a]; exact le_of_eq (by ring)
    have hb4 : 4 * b1 ^ 2 ≤ 16 * B₁ ^ 2 * (Rk⁻¹) ^ 2 * ‖WeightedH1.gradL ψ x‖ ^ 2 := by
      have hcs : |⟪gradient (radialBump n Rk) x, WeightedH1.gradL ψ x⟫_ℝ| ≤
          (B₁ * Rk⁻¹) * ‖WeightedH1.gradL ψ x‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hgrad_bd hRk_pos x) (norm_nonneg _))
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rw [sq_abs] at hsq
      dsimp [b1]
      calc 4 * (-2 * ⟪gradient (radialBump n Rk) x, WeightedH1.gradL ψ x⟫_ℝ) ^ 2
          = 16 * ⟪gradient (radialBump n Rk) x, WeightedH1.gradL ψ x⟫_ℝ ^ 2 := by ring
        _ ≤ 16 * ((B₁ * Rk⁻¹) * ‖WeightedH1.gradL ψ x‖) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by norm_num)
        _ = 16 * B₁ ^ 2 * (Rk⁻¹) ^ 2 * ‖WeightedH1.gradL ψ x‖ ^ 2 := by ring
    have hc4 : 4 * c1 ^ 2 ≤ 4 * B₂ ^ 2 * (Rk⁻¹) ^ 2 * WeightedH1.valL ψ x ^ 2 := by
      have h1 : |Δ (radialBump n Rk) x| ^ 2 ≤ (B₂ * (Rk⁻¹) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hlap_bd hRk_pos x) 2
      rw [sq_abs] at h1
      have h2 : (B₂ * (Rk⁻¹) ^ 2) ^ 2 ≤ B₂ ^ 2 * (Rk⁻¹) ^ 2 := by
        have : (B₂ * (Rk⁻¹) ^ 2) ^ 2 = B₂ ^ 2 * (Rk⁻¹) ^ 4 := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hinv4_le (sq_nonneg B₂)
      dsimp [c1]
      calc 4 * (-Δ (radialBump n Rk) x * WeightedH1.valL ψ x) ^ 2
          = 4 * (Δ (radialBump n Rk) x ^ 2 * WeightedH1.valL ψ x ^ 2) := by ring
        _ ≤ 4 * ((B₂ ^ 2 * (Rk⁻¹) ^ 2) * WeightedH1.valL ψ x ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg _)) (by norm_num)
        _ = 4 * B₂ ^ 2 * (Rk⁻¹) ^ 2 * WeightedH1.valL ψ x ^ 2 := by ring
    have hd4 : 4 * d1 ^ 2 ≤
        4 * B₁ ^ 2 * (Rk⁻¹) ^ 2 * (WeightedH1.valL ψ x ^ 2 * ‖gradient φ x‖ ^ 2) := by
      have hcs : |⟪gradient φ x, gradient (radialBump n Rk) x⟫_ℝ| ≤
          ‖gradient φ x‖ * (B₁ * Rk⁻¹) :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hgrad_bd hRk_pos x) (norm_nonneg _))
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rw [sq_abs] at hsq
      dsimp [d1]
      calc 4 * (⟪gradient φ x, gradient (radialBump n Rk) x⟫_ℝ * WeightedH1.valL ψ x) ^ 2
          = 4 * (⟪gradient φ x, gradient (radialBump n Rk) x⟫_ℝ ^ 2 *
              WeightedH1.valL ψ x ^ 2) := by ring
        _ ≤ 4 * ((‖gradient φ x‖ * (B₁ * Rk⁻¹)) ^ 2 * WeightedH1.valL ψ x ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)) (by norm_num)
        _ = 4 * B₁ ^ 2 * (Rk⁻¹) ^ 2 * (WeightedH1.valL ψ x ^ 2 * ‖gradient φ x‖ ^ 2) := by ring
    rw [heq]
    exact h4.trans (add_le_add (add_le_add (add_le_add ha4 hb4) hc4) hd4)
  have hint_c1 : Integrable (fun x ↦ (radialBump n Rk x - 1) ^ 2 * f₀ x ^ 2) μ := by
    refine hf₀_sq.mono'
      ((((contDiff_radialBump n Rk).continuous.sub continuous_const).pow 2).aestronglyMeasurable.mul
        hf₀_sq.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have h01 : |radialBump n Rk x - 1| ≤ 1 :=
      abs_le.mpr ⟨by linarith [radialBump_nonneg n Rk x],
        by linarith [radialBump_le_one n Rk x]⟩
    have hsq1 : (radialBump n Rk x - 1) ^ 2 ≤ 1 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h01 2
    exact (mul_le_mul_of_nonneg_right hsq1 (sq_nonneg (f₀ x))).trans_eq (one_mul _)
  have hi12 : Integrable (fun x ↦
      4 * ((radialBump n Rk x - 1) ^ 2 * f₀ x ^ 2) +
        16 * B₁ ^ 2 * (Rk⁻¹) ^ 2 * ‖WeightedH1.gradL ψ x‖ ^ 2) μ :=
    (hint_c1.const_mul 4).add (hgψ_sq.const_mul (16 * B₁ ^ 2 * (Rk⁻¹) ^ 2))
  have hi123 : Integrable (fun x ↦
      4 * ((radialBump n Rk x - 1) ^ 2 * f₀ x ^ 2) +
        16 * B₁ ^ 2 * (Rk⁻¹) ^ 2 * ‖WeightedH1.gradL ψ x‖ ^ 2 +
        4 * B₂ ^ 2 * (Rk⁻¹) ^ 2 * WeightedH1.valL ψ x ^ 2) μ :=
    hi12.add (hvψ_sq.const_mul (4 * B₂ ^ 2 * (Rk⁻¹) ^ 2))
  have hint_rhs : Integrable (fun x ↦
      4 * ((radialBump n Rk x - 1) ^ 2 * f₀ x ^ 2) +
        16 * B₁ ^ 2 * (Rk⁻¹) ^ 2 * ‖WeightedH1.gradL ψ x‖ ^ 2 +
        4 * B₂ ^ 2 * (Rk⁻¹) ^ 2 * WeightedH1.valL ψ x ^ 2 +
        4 * B₁ ^ 2 * (Rk⁻¹) ^ 2 * (WeightedH1.valL ψ x ^ 2 * ‖gradient φ x‖ ^ 2)) μ :=
    hi123.add (hψ_ag_int.const_mul (4 * B₁ ^ 2 * (Rk⁻¹) ^ 2))
  have hgradφ_cont : Continuous (gradient φ) := (contDiff_gradient_of_succ' hφ).continuous
  have hgradχ_cont : Continuous (gradient (radialBump n Rk)) :=
    (contDiff_gradient_of_succ' (k := 0) ((contDiff_radialBump n Rk).of_le (by simp))).continuous
  have hlapχ_cont : Continuous (fun x ↦ Δ (radialBump n Rk) x) :=
    (contDiff_laplacian_of_add_two' (k := 0)
      ((contDiff_radialBump n Rk).of_le (by simp))).continuous
  have hFR_meas : AEStronglyMeasurable (fun x ↦ (cutoffRHS φ f₀ ψ Rk x - f₀ x) ^ 2) μ := by
    have hm1 : AEStronglyMeasurable (fun x ↦ radialBump n Rk x * f₀ x) μ :=
      (contDiff_radialBump n Rk).continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f₀)
    have hm2 : AEStronglyMeasurable
        (fun x ↦ 2 * ⟪gradient (radialBump n Rk) x, WeightedH1.gradL ψ x⟫_ℝ) μ :=
      aestronglyMeasurable_const.mul
        (hgradχ_cont.aestronglyMeasurable.inner (Lp.aestronglyMeasurable (WeightedH1.gradL ψ)))
    have hm3 : AEStronglyMeasurable
        (fun x ↦ (-Δ (radialBump n Rk) x + ⟪gradient φ x, gradient (radialBump n Rk) x⟫_ℝ) *
          WeightedH1.valL ψ x) μ :=
      (hlapχ_cont.neg.add (hgradφ_cont.inner hgradχ_cont)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable (WeightedH1.valL ψ))
    exact (((hm1.sub hm2).add hm3).sub (Lp.aestronglyMeasurable f₀)).pow 2
  have hint_lhs : Integrable (fun x ↦ (cutoffRHS φ f₀ ψ Rk x - f₀ x) ^ 2) μ :=
    hint_rhs.mono' hFR_meas (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_le x)
  have hle := integral_mono hint_lhs hint_rhs hpt_le
  rw [integral_add hi123 (hψ_ag_int.const_mul _),
    integral_add hi12 (hvψ_sq.const_mul _),
    integral_add (hint_c1.const_mul 4) (hgψ_sq.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hle
  refine ⟨hint_lhs, (hle.trans_eq ?_).trans_lt hk⟩
  dsimp only [Rk, C_tail]
  ring

/-! ### 2. Smooth Radial Cutoff in $W^{2,2}_0(V)$ -/

private lemma exists_wkp0_cutoff_drift_laplacian {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasureOnCompacts μ]
    (f₀ : Lp ℝ 2 μ) (ψ : WeightedH1 μ) {R : ℝ} (hR_pos : 0 < R)
    {V : Opens (EuclideanSpace ℝ (Fin n))}
    (hV_eq : (V : Set (EuclideanSpace ℝ (Fin n))) =
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R + 1))
    (Ψ_V : TauCeti.Wkp volume V 2 2)
    (hΨ_val : (TauCeti.Wkp.value 2 Ψ_V : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (V : Set _)] WeightedH1.valL ψ)
    (hΨ_grad : (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (V : Set _)]
      WeightedH1.gradL ψ)
    (hgΨ_int : IntegrableOn (fun x ↦ ⟪gradient φ x, WeightedH1.gradL ψ x⟫_ℝ - f₀ x)
      (V : Set _) volume)
    (hΨ_tr : (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (TauCeti.Wkp.iteratedGradient 1 Ψ_V x)) =ᵐ[volume.restrict (V : Set _)]
      fun x ↦ ⟪gradient φ x, WeightedH1.gradL ψ x⟫_ℝ - f₀ x) :
    ∃ Φ_V : TauCeti.Wkp volume V 2 2,
      Φ_V ∈ TauCeti.wkp0Submodule volume V 2 2 ∧
      (fun x ↦ -LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
          (TauCeti.Wkp.iteratedGradient 1 Φ_V x) +
        ⟪gradient φ x, TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Φ_V) x⟫_ℝ)
        =ᵐ[volume.restrict (V : Set _)] cutoffRHS φ f₀ ψ R := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  obtain ⟨B₁, B₂, _, _, hgrad_bd, hlap_bd⟩ := exists_radialBump_bounds n
  have hts_V : tsupport (radialBump n R) ⊆ (V : Set (Euc n)) := by
    rw [hV_eq]
    exact (tsupport_radialBump_subset hR_pos).trans (Metric.closedBall_subset_ball (by linarith))
  obtain ⟨Φ_V, hΦ_mem, hΦ_val⟩ :=
    TauCeti.Wkp.exists_mem_wkp0Submodule_value_ae_eq_mul (mu := volume) (Omega := V) (p := 2)
      (by norm_num) (contDiff_radialBump n R) (hasCompactSupport_radialBump hR_pos) hts_V 2 Ψ_V
  let Mχ : ℝ := max 1 (B₁ * R⁻¹)
  have hMχ_nn : 0 ≤ Mχ := zero_le_one.trans (le_max_left _ _)
  have hχ_M : ∀ x ∈ V, |radialBump n R x| ≤ Mχ := fun x _ ↦
    (abs_radialBump_le_one n R x).trans (le_max_left _ _)
  have hdχ_M : ∀ x ∈ V, ‖gradient (radialBump n R) x‖ ≤ Mχ := fun x _ ↦
    (hgrad_bd hR_pos x).trans (le_max_right _ _)
  have hΦ_low_eq :
      TauCeti.Wkp.lowerOrder 1 Φ_V =
        TauCeti.W1p.contDiffSMul (radialBump n R) (contDiff_radialBump n R) hMχ_nn hχ_M hdχ_M
          (TauCeti.Wkp.lowerOrder 1 Ψ_V) := by
    refine TauCeti.W1p.ext_value (Lp.ext ?_)
    have hv1 :
        (TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 Φ_V) : (Euc n) → ℝ)
          =ᵐ[volume.restrict (V : Set (Euc n))]
          fun x ↦ radialBump n R x * TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 Ψ_V) x := by
      have h := hΦ_val
      rwa [TauCeti.Wkp.value_succ, TauCeti.Wkp.value_one,
        TauCeti.Wkp.value_succ, TauCeti.Wkp.value_one] at h
    have hv2 := TauCeti.W1p.value_contDiffSMul_ae (contDiff_radialBump n R) hMχ_nn hχ_M hdχ_M
      (TauCeti.Wkp.lowerOrder 1 Ψ_V)
    exact hv1.trans (hv2.mono fun x hx ↦ by simpa [smul_eq_mul] using hx.symm)
  have hΦ_grad :
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Φ_V) : (Euc n) → (Euc n))
        =ᵐ[volume.restrict (V : Set (Euc n))]
        fun x ↦ radialBump n R x • WeightedH1.gradL ψ x +
          WeightedH1.valL ψ x • gradient (radialBump n R) x := by
    rw [hΦ_low_eq]
    filter_upwards [TauCeti.W1p.gradient_contDiffSMul_ae (contDiff_radialBump n R) hMχ_nn
      hχ_M hdχ_M (TauCeti.Wkp.lowerOrder 1 Ψ_V), hΨ_grad, hΨ_val] with x hx hg hv
    rw [hx, hg, ← TauCeti.Wkp.value_one, ← TauCeti.Wkp.value_succ, hv]
  let gΨ : (Euc n) → ℝ := fun x ↦ ⟪gradient φ x, WeightedH1.gradL ψ x⟫_ℝ - f₀ x
  let gΦ_V : (Euc n) → ℝ := fun x ↦
    radialBump n R x * gΨ x +
      2 * ⟪gradient (radialBump n R) x, TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) x⟫_ℝ +
      Δ (radialBump n R) x * TauCeti.Wkp.value 2 Ψ_V x
  have : IsFiniteMeasure (volume.restrict (V : Set (Euc n))) :=
    ⟨by rw [Measure.restrict_apply_univ, hV_eq]; exact Metric.isBounded_ball.measure_lt_top⟩
  have ht3_on :
      IntegrableOn (fun x ↦ Δ (radialBump n R) x * TauCeti.Wkp.value 2 Ψ_V x)
        (V : Set (Euc n)) volume := by
    have hv0 : Integrable (TauCeti.Wkp.value 2 Ψ_V : (Euc n) → ℝ)
        (volume.restrict (V : Set (Euc n))) :=
      (Lp.memLp _).integrable one_le_two
    have hlapχ_cont : Continuous (fun x ↦ Δ (radialBump n R) x) :=
      (contDiff_laplacian_of_add_two' (k := 0)
        ((contDiff_radialBump n R).of_le (by simp))).continuous
    refine (hv0.norm.const_mul (B₂ * (R⁻¹) ^ 2)).mono'
      (hlapχ_cont.aestronglyMeasurable.mul hv0.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hlap_bd hR_pos x) (abs_nonneg _)
  have hgΦ_int : IntegrableOn gΦ_V (V : Set (Euc n)) volume := by
    have ht1 : IntegrableOn (fun x ↦ radialBump n R x * gΨ x) (V : Set (Euc n)) volume := by
      refine (hgΨ_int.norm.const_mul 1).mono'
        ((contDiff_radialBump n R).continuous.aestronglyMeasurable.mul hgΨ_int.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_radialBump_le_one n R x) (abs_nonneg _)
    have ht2 : IntegrableOn
        (fun x ↦ 2 * ⟪gradient (radialBump n R) x,
          TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) x⟫_ℝ)
        (V : Set (Euc n)) volume := by
      have hg0 : Integrable
          (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) : (Euc n) → (Euc n))
          (volume.restrict (V : Set (Euc n))) := (Lp.memLp _).integrable one_le_two
      have hgradχ_cont : Continuous (gradient (radialBump n R)) :=
        (contDiff_gradient_of_succ' (k := 0)
          ((contDiff_radialBump n R).of_le (by simp))).continuous
      refine (hg0.norm.const_mul (2 * Mχ)).mono'
        (aestronglyMeasurable_const.mul
          (hgradχ_cont.aestronglyMeasurable.inner hg0.aestronglyMeasurable)) ?_
      rw [ae_restrict_iff' V.isOpen.measurableSet]
      exact ae_of_all _ fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hdχ_M x hx) (norm_nonneg _)))
          (by norm_num)
    exact (ht1.add ht2).add ht3_on
  have hgradχ_cd : ContDiff ℝ ∞ (gradient (radialBump n R)) :=
    ((InnerProductSpace.toDual ℝ (Euc n)).symm.toLinearIsometry.toContinuousLinearMap).contDiff.comp
      ((contDiff_radialBump n R).fderiv_right (m := ∞) (by simp))
  have hΦ_tr :
      (fun x ↦ LinearMap.trace ℝ (Euc n) (TauCeti.Wkp.iteratedGradient 1 Φ_V x))
        =ᵐ[volume.restrict (V : Set (Euc n))] gΦ_V := by
    rw [← TauCeti.Wkp.forall_integral_laplacian_smul_value_eq_iff Φ_V hgΦ_int.locallyIntegrableOn]
    intro θ
    have hval_int :
        (∫ x, Δ (θ : (Euc n) → ℝ) x • TauCeti.Wkp.value 2 Φ_V x) =
          ∫ x, (radialBump n R x * Δ (θ : (Euc n) → ℝ) x) * TauCeti.Wkp.value 2 Ψ_V x := by
      have hlhs_V : (∫ x, Δ (θ : (Euc n) → ℝ) x • TauCeti.Wkp.value 2 Φ_V x) =
          ∫ x in (V : Set (Euc n)), Δ (θ : (Euc n) → ℝ) x • TauCeti.Wkp.value 2 Φ_V x := by
        rw [← integral_indicator V.isOpen.measurableSet]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        by_cases hxV : x ∈ (V : Set (Euc n))
        · rw [Set.indicator_of_mem hxV]
        · have hΔ0 : Δ (θ : (Euc n) → ℝ) x = 0 :=
            image_eq_zero_of_notMem_tsupport fun h ↦
              hxV (θ.tsupport_subset (tsupport_laplacian_subset _ h))
          rw [Set.indicator_of_notMem hxV]
          exact (congr_arg (· • TauCeti.Wkp.value 2 Φ_V x) hΔ0).trans (zero_smul ℝ _)
      have hcongr : (∫ x in (V : Set (Euc n)), Δ (θ : (Euc n) → ℝ) x • TauCeti.Wkp.value 2 Φ_V x) =
          ∫ x in (V : Set (Euc n)),
            (radialBump n R x * Δ (θ : (Euc n) → ℝ) x) * TauCeti.Wkp.value 2 Ψ_V x :=
        integral_congr_ae (hΦ_val.mono fun x hx ↦ by dsimp only; rw [smul_eq_mul, hx]; ring)
      rw [hlhs_V, hcongr, ← integral_indicator V.isOpen.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hxV : x ∈ (V : Set (Euc n))
      · rw [Set.indicator_of_mem hxV]
      · have hΔ0 : Δ (θ : (Euc n) → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦
            hxV (θ.tsupport_subset (tsupport_laplacian_subset _ h))
        rw [Set.indicator_of_notMem hxV]
        exact (mul_eq_zero_of_left (mul_eq_zero_of_right _ hΔ0) _).symm
    let θ_mul : 𝓓(V, ℝ) :=
      ⟨fun x ↦ radialBump n R x * θ x, (contDiff_radialBump n R).mul θ.contDiff,
        θ.hasCompactSupport.mul_left, tsupport_mul_subset_right.trans θ.tsupport_subset⟩
    have hΨ_mul := (TauCeti.Wkp.forall_integral_laplacian_smul_value_eq_iff Ψ_V
      hgΨ_int.locallyIntegrableOn).mpr hΨ_tr θ_mul
    let θ_i : Fin n → 𝓓(V, ℝ) := fun i ↦
      ⟨fun x ↦ ⟪gradient (radialBump n R) x, b i⟫_ℝ * θ x,
        (hgradχ_cd.inner ℝ contDiff_const).mul θ.contDiff,
        θ.hasCompactSupport.mul_left,
        tsupport_mul_subset_right.trans θ.tsupport_subset⟩
    have hdir (i : Fin n) :
        (∫ x, lineDeriv ℝ (θ_i i : (Euc n) → ℝ) x (b i) • TauCeti.Wkp.value 2 Ψ_V x) =
          -∫ x, (θ_i i : (Euc n) → ℝ) x •
            ⟪TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) x, b i⟫_ℝ := by
      have hw0 := TauCeti.hasWeakFDerivOn_iff.mp
        (TauCeti.W1p.hasWeakFDerivOn (TauCeti.Wkp.lowerOrder 1 Ψ_V)) (b i)
      have hw := hw0.integral_lineDeriv_smul_eq_neg_integral_smul (θ_i i)
      rw [TauCeti.Wkp.value_succ, TauCeti.Wkp.value_one]
      simpa only [innerSL_apply_apply] using hw
    have hline_pt (i : Fin n) (x : (Euc n)) :
        lineDeriv ℝ (θ_i i : (Euc n) → ℝ) x (b i) =
          ⟪b i, fderiv ℝ (gradient (radialBump n R)) x (b i)⟫_ℝ * θ x +
            ⟪gradient (radialBump n R) x, b i⟫_ℝ * ⟪gradient (θ : (Euc n) → ℝ) x, b i⟫_ℝ := by
      rw [((θ_i i).contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
      have hd1' : HasFDerivAt (fun y ↦ ⟪b i, gradient (radialBump n R) y⟫_ℝ)
          ((innerSL ℝ (b i)).comp (fderiv ℝ (gradient (radialBump n R)) x)) x :=
        (innerSL ℝ (b i)).hasFDerivAt.comp x ((hgradχ_cd.differentiable (by simp) x).hasFDerivAt)
      have hd1 : HasFDerivAt (fun y ↦ ⟪gradient (radialBump n R) y, b i⟫_ℝ)
          ((innerSL ℝ (b i)).comp (fderiv ℝ (gradient (radialBump n R)) x)) x := by
        simpa only [real_inner_comm (b i)] using hd1'
      have hd2 := (θ.contDiff.differentiable (by simp) x).hasFDerivAt
      change fderiv ℝ ((fun y ↦ ⟪gradient (radialBump n R) y, b i⟫_ℝ) * (θ : (Euc n) → ℝ)) x
        (b i) = _
      rw [(hd1.mul hd2).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, ← inner_gradient_left (f := (θ : (Euc n) → ℝ))]
      ring
    have hv0_V : IntegrableOn (TauCeti.Wkp.value 2 Ψ_V : (Euc n) → ℝ) (V : Set (Euc n)) volume :=
      (Lp.memLp _).integrable one_le_two
    have hi_lhs_i (i : Fin n) :
        Integrable (fun x ↦ lineDeriv ℝ (θ_i i : (Euc n) → ℝ) x (b i) • TauCeti.Wkp.value 2 Ψ_V x)
          volume := by
      have hl_eq : (fun x ↦ lineDeriv ℝ (θ_i i : (Euc n) → ℝ) x (b i)) =
          fun x ↦ fderiv ℝ (θ_i i : (Euc n) → ℝ) x (b i) :=
        funext fun x ↦ ((θ_i i).contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
      have hl_cont : Continuous (fun x ↦ lineDeriv ℝ (θ_i i : (Euc n) → ℝ) x (b i)) := by
        rw [hl_eq]
        exact ((θ_i i).contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
      have hl_sub : tsupport (fun x ↦ fderiv ℝ (θ_i i : (Euc n) → ℝ) x (b i)) ⊆
          tsupport (θ_i i : (Euc n) → ℝ) :=
        closure_minimal (fun x hx ↦ tsupport_fderiv_subset ℝ
          (subset_tsupport (fderiv ℝ (θ_i i : (Euc n) → ℝ)) fun h0 ↦ hx (by simp [h0])))
          (isClosed_tsupport _)
      have hl_ts :
          tsupport (fun x ↦ lineDeriv ℝ (θ_i i : (Euc n) → ℝ) x (b i)) ⊆ (V : Set (Euc n)) := by
        rw [hl_eq]; exact hl_sub.trans (θ_i i).tsupport_subset
      have hl_supp : HasCompactSupport (fun x ↦ lineDeriv ℝ (θ_i i : (Euc n) → ℝ) x (b i)) :=
        HasCompactSupport.of_support_subset_isCompact (θ_i i).hasCompactSupport.isCompact
          ((subset_tsupport _).trans (by rw [hl_eq]; exact hl_sub))
      exact integrable_smul_of_tsupport_subset hl_cont hl_supp hl_ts hv0_V
    have hi_rhs_i (i : Fin n) :
        Integrable (fun x ↦ (θ_i i : (Euc n) → ℝ) x •
          ⟪TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) x, b i⟫_ℝ) volume := by
      have hg0 : Integrable
          (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) : (Euc n) → (Euc n))
          (volume.restrict (V : Set (Euc n))) := (Lp.memLp _).integrable one_le_two
      have hg_in : IntegrableOn
          (fun x ↦ ⟪TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) x, b i⟫_ℝ)
          (V : Set (Euc n)) volume :=
        (hg0.norm.const_mul 1).mono'
          (hg0.aestronglyMeasurable.inner aestronglyMeasurable_const)
          (ae_of_all _ fun x ↦ by
            simpa [Real.norm_eq_abs, b.orthonormal.1 i] using
              abs_real_inner_le_norm
                (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) x) (b i))
      exact integrable_smul_of_tsupport_subset (θ_i i).continuous (θ_i i).hasCompactSupport
        (θ_i i).tsupport_subset hg_in
    have hl_sum (x : (Euc n)) :
        (∑ i : Fin n, lineDeriv ℝ (θ_i i : (Euc n) → ℝ) x (b i) • TauCeti.Wkp.value 2 Ψ_V x) =
          (Δ (radialBump n R) x * θ x +
            ⟪gradient (radialBump n R) x, gradient (θ : (Euc n) → ℝ) x⟫_ℝ) *
            TauCeti.Wkp.value 2 Ψ_V x := by
      simp_rw [smul_eq_mul, ← Finset.sum_mul, hline_pt, Finset.sum_add_distrib,
        ← Finset.sum_mul]
      congr 2
      · rw [laplacian_eq_trace_fderiv_gradient',
          LinearMap.trace_eq_sum_inner (fderiv ℝ (gradient (radialBump n R)) x).toLinearMap b]
        rfl
      · calc ∑ i : Fin n, ⟪gradient (radialBump n R) x, b i⟫_ℝ *
              ⟪gradient (θ : (Euc n) → ℝ) x, b i⟫_ℝ
            = ∑ i : Fin n, ⟪gradient (radialBump n R) x, b i⟫_ℝ *
                ⟪b i, gradient (θ : (Euc n) → ℝ) x⟫_ℝ :=
              Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (gradient (θ : (Euc n) → ℝ) x)]
          _ = ⟪gradient (radialBump n R) x, gradient (θ : (Euc n) → ℝ) x⟫_ℝ :=
              b.sum_inner_mul_inner _ _
    have hr_sum (x : (Euc n)) :
        (∑ i : Fin n, (θ_i i : (Euc n) → ℝ) x •
          ⟪TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) x, b i⟫_ℝ) =
          θ x * ⟪gradient (radialBump n R) x,
            TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) x⟫_ℝ := by
      simp_rw [smul_eq_mul]
      calc ∑ i : Fin n, (⟪gradient (radialBump n R) x, b i⟫_ℝ * θ x) *
            ⟪TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) x, b i⟫_ℝ
          = θ x * ∑ i : Fin n, ⟪gradient (radialBump n R) x, b i⟫_ℝ *
              ⟪b i, TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) x⟫_ℝ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [real_inner_comm (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) x)]
              ring
        _ = θ x * ⟪gradient (radialBump n R) x,
              TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) x⟫_ℝ := by
              rw [b.sum_inner_mul_inner]
    have hsum_dir :
        (∫ x, (Δ (radialBump n R) x * θ x +
          ⟪gradient (radialBump n R) x, gradient (θ : (Euc n) → ℝ) x⟫_ℝ) *
          TauCeti.Wkp.value 2 Ψ_V x) =
          -∫ x, θ x * ⟪gradient (radialBump n R) x,
            TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) x⟫_ℝ := by
      have hsum_eq := (Finset.sum_congr rfl fun (i : Fin n) (_ : i ∈ Finset.univ) ↦ hdir i).trans
        (Finset.sum_neg_distrib _)
      rw [← integral_finsetSum _ fun i _ ↦ hi_lhs_i i,
        ← integral_finsetSum _ fun i _ ↦ hi_rhs_i i] at hsum_eq
      rwa [integral_congr_ae (ae_of_all _ hl_sum), integral_congr_ae (ae_of_all _ hr_sum)]
        at hsum_eq
    have hlap_mul (x : (Euc n)) :
        (radialBump n R x * Δ (θ : (Euc n) → ℝ) x) * TauCeti.Wkp.value 2 Ψ_V x =
          Δ (θ_mul : (Euc n) → ℝ) x • TauCeti.Wkp.value 2 Ψ_V x -
            2 * ((Δ (radialBump n R) x * θ x +
              ⟪gradient (radialBump n R) x, gradient (θ : (Euc n) → ℝ) x⟫_ℝ) *
              TauCeti.Wkp.value 2 Ψ_V x) +
            (θ x * (Δ (radialBump n R) x * TauCeti.Wkp.value 2 Ψ_V x)) := by
      have hm := (((contDiff_radialBump n R).of_le (by decide)).contDiffAt).laplacian_fun_mul
        ((θ.contDiff.of_le (by decide)).contDiffAt (x := x))
      change (radialBump n R x * Δ (θ : (Euc n) → ℝ) x) * TauCeti.Wkp.value 2 Ψ_V x =
        Δ (fun y ↦ radialBump n R y * θ y) x * TauCeti.Wkp.value 2 Ψ_V x - _ + _
      rw [hm]
      ring
    have hint_t1 :
        Integrable (fun x ↦ Δ (θ_mul : (Euc n) → ℝ) x • TauCeti.Wkp.value 2 Ψ_V x) volume :=
      integrable_smul_of_tsupport_subset
        (contDiff_laplacian_of_add_two' (k := 0) (θ_mul.contDiff.of_le (by simp))).continuous
        (hasCompactSupport_laplacian_of' θ_mul.hasCompactSupport)
        ((tsupport_laplacian_subset _).trans θ_mul.tsupport_subset) hv0_V
    have hint_t2 : Integrable (fun x ↦ (Δ (radialBump n R) x * θ x +
        ⟪gradient (radialBump n R) x, gradient (θ : (Euc n) → ℝ) x⟫_ℝ) *
        TauCeti.Wkp.value 2 Ψ_V x) volume := by
      rw [← funext hl_sum]
      exact integrable_finsetSum _ fun i _ ↦ hi_lhs_i i
    have hint_t12 : Integrable (fun x ↦
        Δ (θ_mul : (Euc n) → ℝ) x • TauCeti.Wkp.value 2 Ψ_V x -
          2 * ((Δ (radialBump n R) x * θ x +
            ⟪gradient (radialBump n R) x, gradient (θ : (Euc n) → ℝ) x⟫_ℝ) *
            TauCeti.Wkp.value 2 Ψ_V x)) volume :=
      hint_t1.sub (hint_t2.const_mul 2)
    have hint_t3 :
        Integrable (fun x ↦ θ x * (Δ (radialBump n R) x * TauCeti.Wkp.value 2 Ψ_V x)) volume :=
      integrable_smul_of_tsupport_subset θ.continuous θ.hasCompactSupport
        θ.tsupport_subset ht3_on
    rw [hval_int, integral_congr_ae (ae_of_all _ hlap_mul),
      integral_add hint_t12 hint_t3,
      integral_sub hint_t1 (hint_t2.const_mul 2), integral_const_mul, hΨ_mul, hsum_dir]
    have hi_p1 : Integrable (fun x ↦ (θ_mul : (Euc n) → ℝ) x • gΨ x) volume :=
      integrable_smul_of_tsupport_subset θ_mul.continuous θ_mul.hasCompactSupport
        θ_mul.tsupport_subset hgΨ_int
    have hi_p2 : Integrable (fun x ↦ θ x * ⟪gradient (radialBump n R) x,
        TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) x⟫_ℝ) volume := by
      rw [← funext hr_sum]
      exact integrable_finsetSum _ fun i _ ↦ hi_rhs_i i
    have hi_p12 : Integrable (fun x ↦ (θ_mul : (Euc n) → ℝ) x • gΨ x +
        2 * (θ x * ⟪gradient (radialBump n R) x,
          TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) x⟫_ℝ)) volume :=
      hi_p1.add (hi_p2.const_mul 2)
    have heq_sub :
        (∫ x, (θ_mul : (Euc n) → ℝ) x • gΨ x) -
          2 * (-∫ x, θ x * ⟪gradient (radialBump n R) x,
            TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) x⟫_ℝ) =
        ∫ x, ((θ_mul : (Euc n) → ℝ) x • gΨ x +
          2 * (θ x * ⟪gradient (radialBump n R) x,
            TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) x⟫_ℝ)) := by
      have hring : (∫ x, (θ_mul : (Euc n) → ℝ) x • gΨ x) -
          2 * (-∫ x, θ x * ⟪gradient (radialBump n R) x,
            TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) x⟫_ℝ) =
          (∫ x, (θ_mul : (Euc n) → ℝ) x • gΨ x) +
            2 * ∫ x, θ x * ⟪gradient (radialBump n R) x,
              TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) x⟫_ℝ := by ring
      exact hring.trans
        ((congr_arg _ (integral_const_mul 2 _).symm).trans
          (integral_add hi_p1 (hi_p2.const_mul 2)).symm)
    rw [heq_sub, ← integral_add hi_p12 hint_t3]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hθm_x : θ_mul x = radialBump n R x * θ x := rfl
    dsimp only [gΦ_V]
    simp only [smul_eq_mul, hθm_x]
    ring
  refine ⟨Φ_V, hΦ_mem, ?_⟩
  filter_upwards [hΦ_tr, hΦ_grad, hΨ_grad, hΨ_val] with x htr hgr hΨg hΨv
  rw [htr, hgr]
  dsimp only [gΦ_V, gΨ, cutoffRHS]
  rw [hΨg, hΨv, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  ring

/-! ### 4. Meyers--Serrin Smooth Approximation and $L^2_0(\mu)$ Density -/

private lemma exists_testFunction_approx_of_wkp0 {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 2 φ)
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))
    {R : ℝ} (hR_pos : 0 < R)
    {V : Opens (EuclideanSpace ℝ (Fin n))}
    (hV_eq : (V : Set (EuclideanSpace ℝ (Fin n))) =
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R + 1))
    {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_zero : ∀ x, x ∉ (V : Set (EuclideanSpace ℝ (Fin n))) → F x = 0)
    (hF_meas : AEStronglyMeasurable F (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))))
    (Φ_V : TauCeti.Wkp volume V 2 2)
    (hΦ_mem : Φ_V ∈ TauCeti.wkp0Submodule volume V 2 2)
    (hΦ_op : (fun x ↦ -LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
          (TauCeti.Wkp.iteratedGradient 1 Φ_V x) +
        ⟪gradient φ x, TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Φ_V) x⟫_ℝ)
        =ᵐ[volume.restrict (V : Set _)] F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
      Integrable (fun x ↦ (weightedEllipticOp φ (η : EuclideanSpace ℝ (Fin n) → ℝ) x - F x) ^ 2)
        μ ∧
      ∫ x, (weightedEllipticOp φ (η : EuclideanSpace ℝ (Fin n) → ℝ) x - F x) ^ 2 ∂μ < ε / 4 := by
  have hgradφ_cont : Continuous (gradient φ) := (contDiff_gradient_of_succ' hφ).continuous
  obtain ⟨Mφ_V, hMφ_V⟩ :=
    (isCompact_closedBall (0 : (Euc n)) (2 * R + 1)).exists_bound_of_continuousOn
      hgradφ_cont.continuousOn
  obtain ⟨x_min, _, hx_min⟩ := (isCompact_closedBall (0 : (Euc n)) (2 * R + 1)).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self (by positivity)⟩
    (Real.continuous_exp.comp hφ.continuous.neg).continuousOn
  let M_V : ℝ := Real.exp (-φ x_min)
  have hMV_pos : 0 < M_V := Real.exp_pos _
  let trCLM : TauCeti.Wkp volume V 2 2 →L[ℝ] Lp ℝ 2 (volume.restrict (V : Set (Euc n))) :=
    ((TauCeti.traceCLM ℝ (Euc n)).compLpL 2 (volume.restrict (V : Set (Euc n)))).comp
      (TauCeti.Wkp.iteratedGradientL 1)
  let grCLM : TauCeti.Wkp volume V 2 2 →L[ℝ] Lp (Euc n) 2 (volume.restrict (V : Set (Euc n))) :=
    TauCeti.W1p.gradientL.comp (TauCeti.Wkp.lowerOrderL 1)
  let Mφ' : ℝ := max Mφ_V 0 + 1
  have hMφ'_pos : 0 < Mφ' := by positivity
  let δ_V : ℝ := Real.sqrt (ε / (16 * M_V * (1 + Mφ' ^ 2)))
  have hδV_pos : 0 < δ_V := Real.sqrt_pos.mpr (by positivity)
  have hcont_prod : Continuous (fun U : TauCeti.Wkp volume V 2 2 ↦ (trCLM U, grCLM U)) :=
    trCLM.continuous.prodMk grCLM.continuous
  have hdense_Φ := TauCeti.Wkp0.denseRange_ofTestFunctionₗ (mu := volume) (Omega := V)
    (p := 2) 2 ⟨Φ_V, hΦ_mem⟩
  have hopen_ball : IsOpen ((fun w : TauCeti.Wkp0 volume V 2 2 ↦
      (trCLM (w : TauCeti.Wkp volume V 2 2), grCLM (w : TauCeti.Wkp volume V 2 2))) ⁻¹'
      Metric.ball (trCLM Φ_V, grCLM Φ_V) δ_V) :=
    Metric.isOpen_ball.preimage (hcont_prod.comp continuous_subtype_val)
  obtain ⟨_, hq_ball, η_V, rfl⟩ :=
    mem_closure_iff.mp hdense_Φ _ hopen_ball (Metric.mem_ball_self hδV_pos)
  rw [Set.mem_preimage, Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hq_ball
  rcases hq_ball with ⟨htr_dist, hgr_dist⟩
  rw [TauCeti.Wkp0.coe_ofTestFunctionₗ, dist_eq_norm] at htr_dist hgr_dist
  let η : 𝓓((⊤ : Opens (Euc n)), ℝ) :=
    ⟨(η_V : (Euc n) → ℝ), η_V.contDiff, η_V.hasCompactSupport, Set.subset_univ _⟩
  refine ⟨η, ?_⟩
  have htrCLM_eq (U : TauCeti.Wkp volume V 2 2) :
      trCLM U =
        (TauCeti.traceCLM ℝ (Euc n)).compLpL 2 (volume.restrict (V : Set (Euc n)))
          (TauCeti.Wkp.iteratedGradient 1 U) :=
    congr_arg ((TauCeti.traceCLM ℝ (Euc n)).compLpL 2 (volume.restrict (V : Set (Euc n))))
      (TauCeti.Wkp.iteratedGradientL_apply 1 U)
  have hgrCLM_eq (U : TauCeti.Wkp volume V 2 2) :
      grCLM U = TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 U) :=
    (congr_arg TauCeti.W1p.gradientL (TauCeti.Wkp.lowerOrderL_apply 1 U)).trans
      (TauCeti.W1p.gradientL_apply _)
  have htr_η_ae :
      (trCLM (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 η_V) : (Euc n) → ℝ)
        =ᵐ[volume.restrict (V : Set (Euc n))] fun x ↦ Δ (η : (Euc n) → ℝ) x := by
    rw [htrCLM_eq]
    have h1 := (TauCeti.traceCLM ℝ (Euc n)).coeFn_compLpL
      (μ := volume.restrict (V : Set (Euc n))) (p := 2)
      (TauCeti.Wkp.iteratedGradient 1
        (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 η_V))
    have h2 : TauCeti.Wkp.iteratedGradient 1
        (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 η_V)
          =ᵐ[volume.restrict (V : Set (Euc n))] fderiv ℝ (gradient (η : (Euc n) → ℝ)) := by
      rw [TauCeti.Wkp.iteratedGradient_ofTestFunctionₗ]
      filter_upwards [TauCeti.iteratedGradientTestFunctionLp_apply_ae (mu := volume) 2 1 η_V]
        with x hx
      rw [hx, TauCeti.iteratedGradientTestFunction_succ,
        TauCeti.iteratedGradientTestFunction_zero]
      rfl
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, hx2, TauCeti.traceCLM_apply, TauCeti.laplacian_eq_trace_iteratedGradientChain_one,
      TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero]
  have htr_Φ_ae :
      (trCLM Φ_V : (Euc n) → ℝ) =ᵐ[volume.restrict (V : Set (Euc n))]
        fun x ↦ LinearMap.trace ℝ (Euc n) (TauCeti.Wkp.iteratedGradient 1 Φ_V x) := by
    rw [htrCLM_eq]
    filter_upwards [(TauCeti.traceCLM ℝ (Euc n)).coeFn_compLpL
      (μ := volume.restrict (V : Set (Euc n)))
      (p := 2) (TauCeti.Wkp.iteratedGradient 1 Φ_V)] with x hx
    rw [hx, TauCeti.traceCLM_apply]
  have hgr_η_ae :
      (grCLM (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 η_V) : (Euc n) → (Euc n))
        =ᵐ[volume.restrict (V : Set (Euc n))] gradient (η : (Euc n) → ℝ) := by
    have hlo :
        (TauCeti.Wkp.lowerOrder 1
          (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 η_V) :
          TauCeti.W1p volume V 2) =
        TauCeti.W1p.ofTestFunctionₗ volume V 2 η_V := by
      rw [TauCeti.Wkp.lowerOrder_ofTestFunctionₗ, TauCeti.Wkp.ofTestFunctionₗ_one]
      rfl
    rw [hgrCLM_eq, hlo, TauCeti.W1p.gradient_ofTestFunctionₗ]
    exact TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := V) 2 η_V
  have htr_int :
      ∫ x in (V : Set (Euc n)), (Δ (η : (Euc n) → ℝ) x -
        LinearMap.trace ℝ (Euc n) (TauCeti.Wkp.iteratedGradient 1 Φ_V x)) ^ 2 ≤ δ_V ^ 2 := by
    have heq : ∫ x in (V : Set (Euc n)), (Δ (η : (Euc n) → ℝ) x -
        LinearMap.trace ℝ (Euc n) (TauCeti.Wkp.iteratedGradient 1 Φ_V x)) ^ 2 =
        ‖trCLM (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 η_V) -
          trCLM Φ_V‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub
        (trCLM (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 η_V)) (trCLM Φ_V),
        htr_η_ae, htr_Φ_ae] with x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2, Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact pow_le_pow_left₀ (norm_nonneg _) htr_dist.le 2
  have hgr_int :
      ∫ x in (V : Set (Euc n)),
        ‖gradient (η : (Euc n) → ℝ) x -
          TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Φ_V) x‖ ^ 2 ≤ δ_V ^ 2 := by
    have heq : ∫ x in (V : Set (Euc n)),
        ‖gradient (η : (Euc n) → ℝ) x -
          TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Φ_V) x‖ ^ 2 =
        ‖grCLM (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 η_V) -
          grCLM Φ_V‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub
        (grCLM (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 η_V)) (grCLM Φ_V),
        hgr_η_ae] with x hsub h1
      change _ = ‖(grCLM _ - grCLM Φ_V) x‖ ^ 2
      rw [hsub, Pi.sub_apply, h1, hgrCLM_eq Φ_V]
    rw [heq]
    exact pow_le_pow_left₀ (norm_nonneg _) hgr_dist.le 2
  have hi_tr_sq : IntegrableOn
      (fun x ↦ (Δ (η : (Euc n) → ℝ) x -
        LinearMap.trace ℝ (Euc n) (TauCeti.Wkp.iteratedGradient 1 Φ_V x)) ^ 2)
      (V : Set (Euc n)) volume := by
    have heq : (fun x ↦ (Δ (η : (Euc n) → ℝ) x -
        LinearMap.trace ℝ (Euc n) (TauCeti.Wkp.iteratedGradient 1 Φ_V x)) ^ 2)
        =ᵐ[volume.restrict (V : Set (Euc n))]
        fun x ↦ ((trCLM (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 η_V) -
          trCLM Φ_V) x) ^ 2 := by
      filter_upwards [Lp.coeFn_sub
        (trCLM (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 η_V)) (trCLM Φ_V),
        htr_η_ae, htr_Φ_ae] with x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
    exact Integrable.congr
      (by simpa using (Lp.memLp (trCLM (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 η_V) -
        trCLM Φ_V)).integrable_sq) heq.symm
  have hi_gr_sq : IntegrableOn
      (fun x ↦ ‖gradient (η : (Euc n) → ℝ) x -
        TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Φ_V) x‖ ^ 2)
      (V : Set (Euc n)) volume := by
    have heq : (fun x ↦ ‖gradient (η : (Euc n) → ℝ) x -
        TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Φ_V) x‖ ^ 2)
        =ᵐ[volume.restrict (V : Set (Euc n))]
        fun x ↦ ‖(grCLM (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 η_V) -
          grCLM Φ_V) x‖ ^ 2 := by
      filter_upwards [Lp.coeFn_sub
        (grCLM (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 η_V)) (grCLM Φ_V),
        hgr_η_ae] with x hsub h1
      rw [hsub, Pi.sub_apply, h1, hgrCLM_eq Φ_V]
    exact Integrable.congr
      (by simpa using (Lp.memLp (grCLM (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 η_V) -
        grCLM Φ_V)).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top)
      heq.symm
  have hzero_off_V (x : (Euc n)) (hxV : x ∉ (V : Set (Euc n))) :
      weightedEllipticOp φ (η : (Euc n) → ℝ) x - F x = 0 := by
    have hΔ0 : Δ (η : (Euc n) → ℝ) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦
        hxV (η_V.tsupport_subset (tsupport_laplacian_subset _ h))
    have hg0 : gradient (η : (Euc n) → ℝ) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦
        hxV (η_V.tsupport_subset (tsupport_gradient_subset _ h))
    rw [weightedEllipticOp_apply, hΔ0, hg0, hF_zero x hxV, inner_zero_right]
    ring
  have hind_eq :
      (∫ x, Real.exp (-φ x) * (weightedEllipticOp φ (η : (Euc n) → ℝ) x - F x) ^ 2) =
        ∫ x in (V : Set (Euc n)), Real.exp (-φ x) *
          (weightedEllipticOp φ (η : (Euc n) → ℝ) x - F x) ^ 2 := by
    rw [← integral_indicator V.isOpen.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hxV : x ∈ (V : Set (Euc n))
    · rw [Set.indicator_of_mem hxV]
    · rw [Set.indicator_of_notMem hxV]
      exact mul_eq_zero_of_right _
        ((congr_arg (· ^ 2) (hzero_off_V x hxV)).trans (zero_pow two_ne_zero))
  have hpt_V : ∀ᵐ x ∂volume.restrict (V : Set (Euc n)),
      Real.exp (-φ x) * (weightedEllipticOp φ (η : (Euc n) → ℝ) x - F x) ^ 2 ≤
        M_V * (2 * (Δ (η : (Euc n) → ℝ) x -
          LinearMap.trace ℝ (Euc n) (TauCeti.Wkp.iteratedGradient 1 Φ_V x)) ^ 2 +
          2 * Mφ' ^ 2 * ‖gradient (η : (Euc n) → ℝ) x -
            TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Φ_V) x‖ ^ 2) := by
    rw [ae_restrict_iff' V.isOpen.measurableSet]
    filter_upwards [ae_imp_of_ae_restrict hΦ_op] with x hx_op hxV
    have hx_cb : x ∈ Metric.closedBall (0 : (Euc n)) (2 * R + 1) :=
      Metric.ball_subset_closedBall (hV_eq ▸ hxV)
    have hexp : Real.exp (-φ x) ≤ M_V := hx_min hx_cb
    have hφ_bd : ‖gradient φ x‖ ≤ Mφ' :=
      ((hMφ_V x hx_cb).trans (le_max_left Mφ_V 0)).trans (le_add_of_nonneg_right zero_le_one)
    rw [← hx_op hxV, weightedEllipticOp_apply]
    let a := -(Δ (η : (Euc n) → ℝ) x -
      LinearMap.trace ℝ (Euc n) (TauCeti.Wkp.iteratedGradient 1 Φ_V x))
    let b0 := ⟪gradient φ x,
      gradient (η : (Euc n) → ℝ) x - TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Φ_V) x⟫_ℝ
    have hdiff_eq : (-Δ (η : (Euc n) → ℝ) x + ⟪gradient φ x, gradient (η : (Euc n) → ℝ) x⟫_ℝ) -
        (-LinearMap.trace ℝ (Euc n) (TauCeti.Wkp.iteratedGradient 1 Φ_V x) +
          ⟪gradient φ x, TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Φ_V) x⟫_ℝ) =
        a + b0 := by
      dsimp only [a, b0]; rw [inner_sub_right]; ring
    have hab := sq_add_two_le a b0
    have ha2 : 2 * a ^ 2 = 2 * (Δ (η : (Euc n) → ℝ) x -
        LinearMap.trace ℝ (Euc n) (TauCeti.Wkp.iteratedGradient 1 Φ_V x)) ^ 2 := by
      dsimp only [a]; ring
    have hb0_2 : 2 * b0 ^ 2 ≤ 2 * Mφ' ^ 2 *
        ‖gradient (η : (Euc n) → ℝ) x -
          TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Φ_V) x‖ ^ 2 := by
      have hcs : |b0| ≤ Mφ' * ‖gradient (η : (Euc n) → ℝ) x -
          TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Φ_V) x‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right hφ_bd (norm_nonneg _))
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rw [sq_abs, mul_pow] at hsq
      calc 2 * b0 ^ 2 ≤ 2 * (Mφ' ^ 2 *
            ‖gradient (η : (Euc n) → ℝ) x -
              TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Φ_V) x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq zero_le_two
        _ = _ := by ring
    rw [hdiff_eq]
    exact mul_le_mul hexp (hab.trans (add_le_add (le_of_eq ha2) hb0_2))
      (sq_nonneg _) hMV_pos.le
  have hi_ub : IntegrableOn
      (fun x ↦ M_V * (2 * (Δ (η : (Euc n) → ℝ) x -
        LinearMap.trace ℝ (Euc n) (TauCeti.Wkp.iteratedGradient 1 Φ_V x)) ^ 2 +
        2 * Mφ' ^ 2 * ‖gradient (η : (Euc n) → ℝ) x -
          TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Φ_V) x‖ ^ 2))
      (V : Set (Euc n)) volume :=
    ((hi_tr_sq.const_mul 2).add (hi_gr_sq.const_mul (2 * Mφ' ^ 2))).const_mul M_V
  have hLη_cont : Continuous (weightedEllipticOp φ (η : (Euc n) → ℝ)) := by
    change Continuous (fun x ↦ weightedEllipticOp φ (η : (Euc n) → ℝ) x)
    simp_rw [weightedEllipticOp_apply]
    exact ((contDiff_laplacian_of_add_two' (k := 0) (η.contDiff.of_le (by simp))).neg.add
      ((contDiff_gradient_of_succ' (k := 0) (hφ.of_le one_le_two)).inner ℝ
        (contDiff_gradient_of_succ' (k := 0) (η.contDiff.of_le (by simp))))).continuous
  have hi_lhs_V : IntegrableOn
      (fun x ↦ Real.exp (-φ x) * (weightedEllipticOp φ (η : (Euc n) → ℝ) x - F x) ^ 2)
      (V : Set (Euc n)) volume :=
    hi_ub.mono'
      ((Real.continuous_exp.comp hφ.continuous.neg).aestronglyMeasurable.restrict.mul
        ((hLη_cont.aestronglyMeasurable.restrict.sub hF_meas).pow 2))
      (hpt_V.mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]; exact hx)
  have hle := integral_mono_ae hi_lhs_V hi_ub hpt_V
  rw [integral_const_mul, integral_add (hi_tr_sq.const_mul 2) (hi_gr_sq.const_mul _),
    integral_const_mul, integral_const_mul] at hle
  have hδ_sq : δ_V ^ 2 = ε / (16 * M_V * (1 + Mφ' ^ 2)) :=
    Real.sq_sqrt (by positivity)
  have hub_val :
      M_V * ((2 * ∫ x in (V : Set (Euc n)), (Δ (η : (Euc n) → ℝ) x -
        LinearMap.trace ℝ (Euc n) (TauCeti.Wkp.iteratedGradient 1 Φ_V x)) ^ 2) +
        2 * Mφ' ^ 2 * ∫ x in (V : Set (Euc n)),
          ‖gradient (η : (Euc n) → ℝ) x -
            TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Φ_V) x‖ ^ 2) ≤ ε / 8 := by
    have h1 : (2 * ∫ x in (V : Set (Euc n)), (Δ (η : (Euc n) → ℝ) x -
          LinearMap.trace ℝ (Euc n) (TauCeti.Wkp.iteratedGradient 1 Φ_V x)) ^ 2) +
        2 * Mφ' ^ 2 * ∫ x in (V : Set (Euc n)),
          ‖gradient (η : (Euc n) → ℝ) x -
            TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Φ_V) x‖ ^ 2 ≤
        2 * (1 + Mφ' ^ 2) * δ_V ^ 2 := by
      calc (2 * ∫ x in (V : Set (Euc n)), (Δ (η : (Euc n) → ℝ) x -
            LinearMap.trace ℝ (Euc n) (TauCeti.Wkp.iteratedGradient 1 Φ_V x)) ^ 2) +
          2 * Mφ' ^ 2 * ∫ x in (V : Set (Euc n)),
            ‖gradient (η : (Euc n) → ℝ) x -
              TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Φ_V) x‖ ^ 2
          ≤ 2 * δ_V ^ 2 + 2 * Mφ' ^ 2 * δ_V ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left htr_int zero_le_two)
              (mul_le_mul_of_nonneg_left hgr_int (by positivity))
        _ = 2 * (1 + Mφ' ^ 2) * δ_V ^ 2 := by ring
    calc _ ≤ M_V * (2 * (1 + Mφ' ^ 2) * δ_V ^ 2) :=
          mul_le_mul_of_nonneg_left h1 hMV_pos.le
      _ = ε / 8 := by
          rw [hδ_sq, mul_div_assoc', mul_div_assoc',
            div_eq_div_iff (by positivity) (by norm_num)]
          ring
  have hint_μ : Integrable (fun x ↦ (weightedEllipticOp φ (η : (Euc n) → ℝ) x - F x) ^ 2) μ := by
    rw [integrable_withDensity_exp_neg_iff hφ.continuous hμ]
    simp only [smul_eq_mul]
    have hsub_V : Function.support
        (fun x ↦ Real.exp (-φ x) * (weightedEllipticOp φ (η : (Euc n) → ℝ) x - F x) ^ 2) ⊆
        (V : Set (Euc n)) := fun x hx ↦ by
      by_contra hxV
      exact hx (mul_eq_zero_of_right _
        ((congr_arg (· ^ 2) (hzero_off_V x hxV)).trans (zero_pow two_ne_zero)))
    exact (integrableOn_iff_integrable_of_support_subset hsub_V).mp hi_lhs_V
  have hlt84 : ε / 8 < ε / 4 := div_lt_div_of_pos_left hε zero_lt_four (by norm_num)
  refine ⟨hint_μ, ?_⟩
  rw [integral_withDensity_exp_neg hφ.continuous hμ]
  simpa only [smul_eq_mul, hind_eq] using hle.trans_lt (hub_val.trans_lt hlt84)

/-- **$L^2_0(\mu)$ density of smooth compactly supported drift-Laplacians**: under
$d\mu = e^{-\phi}\,dx$ with $\phi \in C^2$, `hφ_hess`, and `Measure.PoincareInequality μ C_P`,
for every $f_0 \in L^2(\mu)$ with $\int f_0\,d\mu = 0$ and every $\varepsilon > 0$, there exists
$\eta \in \mathcal{D}(\top, \mathbb{R})$ such that
$$\int \bigl(L\eta(x) - f_0(x)\bigr)^2\,d\mu < \varepsilon.$$ -/
theorem exists_testFunction_weightedEllipticOp_approx_L2 {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ_hess : ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, 0 < Cε ∧
      ∀ x, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient φ) x) ≤ ε * ‖gradient φ x‖ ^ 2 + Cε)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))
    {C_P : ℝ} (hP : Measure.PoincareInequality μ C_P)
    (f₀ : Lp ℝ 2 μ) (hf₀_mean : ∫ x, f₀ x ∂μ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
      ∫ x, (weightedEllipticOp φ (η : EuclideanSpace ℝ (Fin n) → ℝ) x - f₀ x) ^ 2 ∂μ < ε := by
  have : IsFiniteMeasureOnCompacts μ :=
    isFiniteMeasureOnCompacts_withDensity_exp_neg hφ.continuous hμ
  obtain ⟨C_A, hCA_pos, hAg⟩ := agmon_ineq_of_hasCompactSupport hφ hφ_hess
  obtain ⟨ψ, hψ_sol⟩ := WeightedH1.exists_weak_drift_laplacian_sol hP f₀ hf₀_mean
  obtain ⟨hψ_ag_int, _⟩ := WeightedH1.agmon_ineq hφ hμ hCA_pos.le (hAg hμ) ψ
  obtain ⟨R, hR_ge1, hint_FR_f₀, hFR_close⟩ :=
    exists_cutoffRHS_approx_L2 hφ f₀ ψ hψ_ag_int hε
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  let V : Opens (Euc n) := ⟨Metric.ball (0 : (Euc n)) (2 * R + 1), Metric.isOpen_ball⟩
  obtain ⟨Ψ_V, hΨ_val, hΨ_grad, hgΨ_int, hΨ_tr⟩ :=
    WeightedH1.exists_interior_w22_drift_laplacian hφ hμ f₀ ψ hψ_sol (r := 2 * R + 1)
      (by positivity)
  obtain ⟨Φ_V, hΦ_mem, hΦ_op⟩ :=
    exists_wkp0_cutoff_drift_laplacian f₀ ψ hR_pos (V := V) rfl Ψ_V hΨ_val hΨ_grad hgΨ_int hΨ_tr
  have hts_V : tsupport (radialBump n R) ⊆ (V : Set (Euc n)) :=
    (tsupport_radialBump_subset hR_pos).trans (Metric.closedBall_subset_ball (by linarith))
  have hFR_zero (x : (Euc n)) (hxV : x ∉ (V : Set (Euc n))) : cutoffRHS φ f₀ ψ R x = 0 := by
    have hχ0 : radialBump n R x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hxV (hts_V h)
    have hgχ0 : gradient (radialBump n R) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hxV (hts_V (tsupport_gradient_subset _ h))
    have hΔχ0 : Δ (radialBump n R) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hxV (hts_V (tsupport_laplacian_subset _ h))
    dsimp only [cutoffRHS]
    rw [hΔχ0, hgχ0, hχ0, inner_zero_left, inner_zero_right]
    ring
  have hFR_meas :
      AEStronglyMeasurable (cutoffRHS φ f₀ ψ R) (volume.restrict (V : Set (Euc n))) := by
    have hgradφ_cont : Continuous (gradient φ) := (contDiff_gradient_of_succ' hφ).continuous
    have htr_ae :
        (((TauCeti.traceCLM ℝ (Euc n)).compLpL 2 (volume.restrict (V : Set (Euc n)))
          (TauCeti.Wkp.iteratedGradient 1 Φ_V) : Lp ℝ 2 _) : (Euc n) → ℝ)
          =ᵐ[volume.restrict (V : Set (Euc n))]
          fun x ↦ LinearMap.trace ℝ (Euc n) (TauCeti.Wkp.iteratedGradient 1 Φ_V x) := by
      filter_upwards [(TauCeti.traceCLM ℝ (Euc n)).coeFn_compLpL
        (μ := volume.restrict (V : Set (Euc n)))
        (p := 2) (TauCeti.Wkp.iteratedGradient 1 Φ_V)] with x hx
      rw [hx, TauCeti.traceCLM_apply]
    have htr_m : AEStronglyMeasurable
        (fun x ↦ LinearMap.trace ℝ (Euc n) (TauCeti.Wkp.iteratedGradient 1 Φ_V x))
        (volume.restrict (V : Set (Euc n))) :=
      (Lp.aestronglyMeasurable _).congr htr_ae
    have hgr_m : AEStronglyMeasurable
        (fun x ↦ ⟪gradient φ x, TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Φ_V) x⟫_ℝ)
        (volume.restrict (V : Set (Euc n))) :=
      hgradφ_cont.aestronglyMeasurable.restrict.inner
        (Lp.aestronglyMeasurable (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Φ_V)))
    exact (htr_m.neg.add hgr_m).congr hΦ_op
  obtain ⟨η, hint_Lη_FR, hLη_FR_close⟩ :=
    exists_testFunction_approx_of_wkp0 hφ hμ hR_pos (V := V) rfl hFR_zero hFR_meas Φ_V hΦ_mem
      hΦ_op hε
  refine ⟨η, ?_⟩
  have hpt_tri (x : (Euc n)) :
      (weightedEllipticOp φ (η : (Euc n) → ℝ) x - f₀ x) ^ 2 ≤
        2 * (weightedEllipticOp φ (η : (Euc n) → ℝ) x - cutoffRHS φ f₀ ψ R x) ^ 2 +
          2 * (cutoffRHS φ f₀ ψ R x - f₀ x) ^ 2 := by
    let a := weightedEllipticOp φ (η : (Euc n) → ℝ) x - cutoffRHS φ f₀ ψ R x
    let b0 := cutoffRHS φ f₀ ψ R x - f₀ x
    have heq : weightedEllipticOp φ (η : (Euc n) → ℝ) x - f₀ x = a + b0 := by
      dsimp only [a, b0]; ring
    rw [heq]
    exact sq_add_two_le a b0
  have hLη_cont : Continuous (weightedEllipticOp φ (η : (Euc n) → ℝ)) := by
    change Continuous (fun x ↦ weightedEllipticOp φ (η : (Euc n) → ℝ) x)
    simp_rw [weightedEllipticOp_apply]
    exact ((contDiff_laplacian_of_add_two' (k := 0) (η.contDiff.of_le (by simp))).neg.add
      ((contDiff_gradient_of_succ' (k := 0) (hφ.of_le one_le_two)).inner ℝ
        (contDiff_gradient_of_succ' (k := 0) (η.contDiff.of_le (by simp))))).continuous
  have hint_tot : Integrable (fun x ↦ (weightedEllipticOp φ (η : (Euc n) → ℝ) x - f₀ x) ^ 2) μ :=
    ((hint_Lη_FR.const_mul 2).add (hint_FR_f₀.const_mul 2)).mono'
      ((hLη_cont.aestronglyMeasurable.sub (Lp.aestronglyMeasurable f₀)).pow 2)
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_tri x)
  have hint_ub : Integrable (fun x ↦
      2 * (weightedEllipticOp φ (η : (Euc n) → ℝ) x - cutoffRHS φ f₀ ψ R x) ^ 2 +
        2 * (cutoffRHS φ f₀ ψ R x - f₀ x) ^ 2) μ :=
    (hint_Lη_FR.const_mul 2).add (hint_FR_f₀.const_mul 2)
  have htri_int := integral_mono hint_tot hint_ub hpt_tri
  rw [integral_add (hint_Lη_FR.const_mul 2) (hint_FR_f₀.const_mul 2),
    integral_const_mul, integral_const_mul] at htri_int
  exact lt_of_le_two_mul_add htri_int hLη_FR_close hFR_close

end Papers.arxiv_2405_01441
