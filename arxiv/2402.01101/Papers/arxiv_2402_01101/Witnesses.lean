module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengyan Wang, Huiting Chang, "Some Hardy
   and Rellich type inequalities for affine connections", arXiv:2402.01101 (v1),
   https://arxiv.org/abs/2402.01101. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2402_01101.AffineRicci
public import Papers.arxiv_2402_01101.Euclidean3Model
public import Papers.arxiv_2402_01101.Hardy
public import Papers.arxiv_2402_01101.LpHardy
public import Papers.arxiv_2402_01101.WeightedHardy
public import Papers.arxiv_2402_01101.Rellich
public import Papers.arxiv_2402_01101.HardyPoincare
public import Papers.arxiv_2402_01101.HeisenbergImprovedHardy

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Intended-Domain Non-Vacuity Witnesses (`arXiv:2402.01101v1`)

Establishes joint intended-domain non-vacuity for all main theorem and corollary families in the
formalization on genuine non-degenerate Euclidean $3$-space models (`E3 = EuclideanSpace ℝ (Fin 3)`
equipped with `TauCeti.riemannianVolume 𝓘(ℝ, E3) E3`), using genuinely non-Levi-Civita affine
connections (`lam ≠ 0`, `lam ≠ -mu`), non-constant potential `u(x) = ‖x‖^2`, weight-asymmetric
potentials (`lam = 1, mu = 0, u ≡ 1`), and strictly positive test-function integrals:

1. **Witness 1 (`witness1_superharmonic_nonconst_potential`, `witness1_inequalities_inhabited`,
   `witness1_two_weight_thm4`, `witness1_affineRicci_eq_ricciTensor`)**: `lam = 1, mu = 1`,
   non-constant `u(x) = ‖x‖^2`, `ρ(x) = ‖x‖`,
   `C = 2` on `Ω = {x : E3 | 0 < ‖x‖}`, inhabiting `thm1_ge`, `thm2_ge`, `cor01`–`cor04`,
   `thm6`, `thm7_ge`, `thm9_ge`, `thm5`, `thm5_drop_remainder`, `thm10_one`, `thm10_two`,
   `affineConnection_ricciTensor_eq_affineRicci`, and `thm4` / `thm4_drop_remainder` (`a = 1`,
   `w = ‖·‖^{-1/2}`, `b = (1/4)‖·‖^{-2}`).
2. **Witness 2 (`witness2_asymmetric_thm11`)**: `lam = 1, mu = 0`, `u ≡ 1` (`V^{τ+λ-μ} ≠
   V^{τ+μ-λ}`), `ρ(x) = exp 1 * ‖x‖`, `C = 2`, `a = ρ`, `δ(x) = 1 + ‖x‖^{-1}` on `Ω`,
   inhabiting `thm11` and `thm11_drop_remainder` with every term strictly positive, as well as
   `thm6` and `thm9_ge`.
3. **Witness 3 (`witness3_subharmonic_halfspace`)**: `lam = 1, mu = 0`, `u ≡ 1`, `C = 1/2 > 0`,
   half-space `Ω_pos = {x : E3 | 0 < x 0}`, `ρ(x) = exp 1 * x 0`, inhabiting `thm1_le`,
   `thm2_le`, `thm7_le`, and `thm9_le` with strictly positive integrals.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff InnerProductSpace Laplacian Manifold Topology

noncomputable section

namespace Papers.arxiv_2402_01101

local instance instIsContMDiffRiemannianBundleTopE3Witnesses :
    IsContMDiffRiemannianBundle 𝓘(ℝ, E3) ∞ E3 (fun x : E3 ↦ TangentSpace 𝓘(ℝ, E3) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)

local instance instIsContMDiffRiemannianBundleE3Witnesses :
    IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : E3 ↦ TangentSpace 𝓘(ℝ, E3) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)

local instance instIsContinuousRiemannianBundleE3Witnesses :
    IsContinuousRiemannianBundle E3 (fun x : E3 ↦ TangentSpace 𝓘(ℝ, E3) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E3)) (n := ω)

private noncomputable def witnessE0 : E3 :=
  EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

private lemma inner_witnessE0 (v : E3) : inner ℝ witnessE0 v = v 0 := by
  simp [witnessE0, EuclideanSpace.inner_single_left]

private lemma norm_witnessE0 : ‖witnessE0‖ = 1 := by
  simp [witnessE0]

private lemma hasGradientAt_coord0_witness (x : E3) :
    HasGradientAt (fun y : E3 ↦ y 0) witnessE0 x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, inner_witnessE0]

private lemma gradient_coord0_witness (x : E3) :
    gradient (fun y : E3 ↦ y 0) x = witnessE0 :=
  (hasGradientAt_coord0_witness x).gradient

private lemma laplacian_coord0_witness (x : E3) :
    Δ (fun y : E3 ↦ y 0) x = 0 := by
  have hf : fderiv ℝ (fun y : E3 ↦ y 0) =
      fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : E3 →L[ℝ] ℝ) :=
    funext fun y ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.fderiv
  rw [TauCeti.laplacian_eq_traceL, hf]
  simp

private noncomputable def witnessCenter : E3 :=
  EuclideanSpace.single (0 : Fin 3) (2 : ℝ)

private lemma witnessCenter_norm : ‖witnessCenter‖ = 2 := by
  simp [witnessCenter]

private lemma witnessCenter_coord0 : witnessCenter 0 = 2 := by
  simp [witnessCenter, EuclideanSpace.single]

private noncomputable def witnessBump : ContDiffBump witnessCenter :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private noncomputable def witnessPhi : E3 → ℝ := witnessBump

private lemma witnessPhi_contMDiff : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ witnessPhi :=
  contMDiff_iff_contDiff.mpr witnessBump.contDiff

private lemma witnessPhi_cs : HasCompactSupport witnessPhi :=
  witnessBump.hasCompactSupport

private lemma witnessPhi_at_center : witnessPhi witnessCenter = 1 :=
  witnessBump.one_of_mem_closedBall (Metric.mem_closedBall_self witnessBump.rIn_pos.le)

private lemma witnessPhi_tsupport_omega3 :
    tsupport witnessPhi ⊆ {x : E3 | 0 < ‖x‖} := by
  intro x hx
  dsimp only [witnessPhi] at hx
  rw [witnessBump.tsupport_eq, Metric.mem_closedBall, dist_eq_norm] at hx
  change ‖x - witnessCenter‖ ≤ 1 / 2 at hx
  have htri : ‖witnessCenter‖ - ‖x‖ ≤ ‖witnessCenter - x‖ := norm_sub_norm_le witnessCenter x
  rw [norm_sub_rev, witnessCenter_norm] at htri
  change 0 < ‖x‖
  linarith

private lemma witnessPhi_tsupport_ball_le :
    ∀ x ∈ tsupport witnessPhi, ‖x‖ ≤ 5 / 2 := by
  intro x hx
  dsimp only [witnessPhi] at hx
  rw [witnessBump.tsupport_eq, Metric.mem_closedBall, dist_eq_norm] at hx
  change ‖x - witnessCenter‖ ≤ 1 / 2 at hx
  calc ‖x‖ = ‖(x - witnessCenter) + witnessCenter‖ := by rw [sub_add_cancel]
    _ ≤ ‖x - witnessCenter‖ + ‖witnessCenter‖ := norm_add_le _ _
    _ ≤ 1 / 2 + 2 := by linarith [witnessCenter_norm]
    _ = 5 / 2 := by norm_num

private lemma witnessPhi_tsupport_halfspace :
    tsupport witnessPhi ⊆ {x : E3 | 0 < x 0} := by
  intro x hx
  dsimp only [witnessPhi] at hx
  rw [witnessBump.tsupport_eq, Metric.mem_closedBall, dist_eq_norm] at hx
  change ‖x - witnessCenter‖ ≤ 1 / 2 at hx
  have h0 : |x 0 - witnessCenter 0| ≤ ‖x - witnessCenter‖ := by
    simpa [Real.norm_eq_abs] using
      (PiLp.norm_apply_le (p := (2 : ENNReal)) (x - witnessCenter) (0 : Fin 3))
  rw [witnessCenter_coord0, abs_le] at h0
  change 0 < x 0
  linarith [h0.1]

private lemma integrable_a_norm_sq_affineGrad_e3 (lam mu : ℝ) {Ω : Set E3} (hΩ : IsOpen Ω)
    {u a φ : E3 → ℝ} (hu : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) 1 u) (ha : ContinuousOn a Ω)
    (hφ : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    Integrable (fun x ↦ a x * ‖affineGrad 𝓘(ℝ, E3) lam mu u φ x‖ ^ 2 *
      Real.exp ((affineTau E3 lam mu + lam - mu) * u x))
      (TauCeti.riemannianVolume 𝓘(ℝ, E3) E3) := by
  refine integrable_of_continuousOn_of_eq_zero_outside hφc hΩ hφsupp ?_ fun x hx ↦ ?_
  · have hgw := continuousOn_affineGrad lam mu hΩ hu.contMDiffOn hφ.contMDiffOn
    have hnorm : ContinuousOn (fun x ↦ ‖affineGrad 𝓘(ℝ, E3) lam mu u φ x‖ ^ 2) Ω :=
      (hgw.inner_bundle hgw).congr fun x _ ↦ (real_inner_self_eq_norm_sq _).symm
    have hexp : ContinuousOn (fun x ↦ Real.exp ((affineTau E3 lam mu + lam - mu) * u x)) Ω :=
      (Real.continuous_exp.comp (continuous_const.mul hu.continuous)).continuousOn
    exact (ha.mul hnorm).mul hexp
  · rw [affineGrad_eq_zero_of_notMem_tsupport lam mu u hx]; simp

private lemma pos_integral_bump_weight_rpow {Ω : Set E3} (hΩ : IsOpen Ω) (w : E3 → ℝ)
    (hw_cont : ContinuousOn w Ω) (hw_pos : ∀ x ∈ Ω, 0 < w x)
    {φ : E3 → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω)
    {x0 : E3} (hx0 : φ x0 ≠ 0) {p : ℝ} (hp : 0 < p) :
    0 < ∫ x, w x * |φ x| ^ p ∂TauCeti.riemannianVolume 𝓘(ℝ, E3) E3 := by
  rw [riemannianVolume_e3_eq_volume]
  have hcont : Continuous (fun x : E3 ↦ w x * |φ x| ^ p) := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    by_cases hx : x ∈ tsupport φ
    · have hxΩ : x ∈ Ω := hφsupp hx
      have hwc : ContinuousAt w x := hw_cont.continuousAt (hΩ.mem_nhds hxΩ)
      exact hwc.mul (hφ.continuousAt.abs.rpow_const (Or.inr hp.le))
    · refine (continuousAt_const : ContinuousAt (fun _ : E3 ↦ (0 : ℝ)) x).congr ?_
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy, Real.zero_rpow hp.ne']
  have hcs : HasCompactSupport (fun x : E3 ↦ w x * |φ x| ^ p) :=
    (HasCompactSupport.comp_left (g := fun t : ℝ ↦ |t| ^ p) hφc
      (by simp [Real.zero_rpow hp.ne'])).mul_left
  have hnn : ∀ x : E3, 0 ≤ w x * |φ x| ^ p := fun x ↦ by
    by_cases hx : x ∈ Ω
    · exact mul_nonneg (hw_pos x hx).le (Real.rpow_nonneg (abs_nonneg _) _)
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφsupp h)
      simp [h0, Real.zero_rpow hp.ne']
  refine integral_pos_of_continuous_nonneg hcont hcs hnn ⟨x0, ?_⟩
  have hx0Ω : x0 ∈ Ω := hφsupp (subset_tsupport φ hx0)
  exact mul_pos (hw_pos x0 hx0Ω) (Real.rpow_pos_of_pos (abs_pos.mpr hx0) _)

private lemma pos_integral_bump_weight {Ω : Set E3} (hΩ : IsOpen Ω) (w : E3 → ℝ)
    (hw_cont : ContinuousOn w Ω) (hw_pos : ∀ x ∈ Ω, 0 < w x)
    {φ : E3 → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω)
    {x0 : E3} (hx0 : φ x0 ≠ 0) :
    0 < ∫ x, w x * φ x ^ 2 ∂TauCeti.riemannianVolume 𝓘(ℝ, E3) E3 := by
  simpa only [Real.rpow_two, sq_abs] using
    pos_integral_bump_weight_rpow hΩ w hw_cont hw_pos hφ hφc hφsupp hx0 (p := 2) (by norm_num)

/-! ### Witness 1: Non-Levi-Civita `lam = 1, mu = 1` with non-constant `u(x) = ‖x‖^2` -/

/-- **Witness 1 setup**: on Euclidean $3$-space with `lam = 1, mu = 1` (genuinely
non-Levi-Civita since `lam ≠ 0` and `lam ≠ -mu`), non-constant potential `u(x) = ‖x‖^2`,
`ρ(x) = ‖x‖`, and `Ω = {x : E3 | 0 < ‖x‖}`, all standing regularity, unit-gradient, and
superharmonicity hypotheses hold at `C = 2`. -/
theorem witness1_superharmonic_nonconst_potential :
    let I := 𝓘(ℝ, E3)
    let Ω : Set E3 := {x : E3 | 0 < ‖x‖}
    let u : E3 → ℝ := fun x ↦ ‖x‖ ^ 2
    let ρ : E3 → ℝ := fun x ↦ ‖x‖
    let lam : ℝ := 1
    let mu : ℝ := 1
    let C : ℝ := 2
    (lam ≠ 0 ∧ lam ≠ -mu ∧ u 0 ≠ u (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) ∧
      ContMDiff I 𝓘(ℝ) ∞ u ∧ ContMDiffOn I 𝓘(ℝ) ∞ ρ Ω ∧
      (∀ x ∈ Ω, 0 < ρ x) ∧ (∀ x ∈ Ω, ‖affineGrad I lam mu u ρ x‖ = 1) ∧
      IsWeakAffineLaplacianGe I lam mu u ρ
        (fun x ↦ C / ρ x * Real.exp ((lam - mu) * u x)) Ω := by
  intro I Ω u ρ lam mu C
  have hneq : lam ≠ 0 ∧ lam ≠ -mu ∧ u 0 ≠ u (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
    refine ⟨one_ne_zero, by norm_num [lam, mu], ?_⟩
    change u 0 ≠ u witnessE0
    simp [u, norm_witnessE0]
  have hu : ContMDiff I 𝓘(ℝ) ∞ u := contMDiff_iff_contDiff.mpr (contDiff_norm_sq ℝ)
  have hρ : ContMDiffOn I 𝓘(ℝ) ∞ ρ Ω := contMDiffOn_norm_omega3
  have hρpos : ∀ x ∈ Ω, 0 < ρ x := fun _ hx ↦ hx
  have hgrad1 : ∀ x ∈ Ω, ‖affineGrad I lam mu u ρ x‖ = 1 := fun x hx ↦ by
    rw [norm_affineGrad, TauCeti.Manifold.norm_mgradient_eq_norm_gradient_of_eq rfl,
      norm_gradient_norm_e3 (norm_pos_iff.mp hx)]
    simp [lam, mu]
  have hΔ : IsWeakAffineLaplacianGe I lam mu u ρ
      (fun x ↦ C / ρ x * Real.exp ((lam - mu) * u x)) Ω := by
    refine isWeakAffineLaplacianGe_of_ge lam mu isOpen_omega3 (hu.of_le (m := 1) (by simp))
      (hρ.of_le (m := 2) (by simp)) ?_ ?_
    · exact (continuousOn_const.div hρ.continuousOn fun x hx ↦ hx.ne').mul
        (Real.continuous_exp.comp (continuous_const.mul hu.continuous)).continuousOn
    · intro x hx
      have hx0 : x ≠ 0 := norm_pos_iff.mp hx
      have hρdiff : DifferentiableAt ℝ (gradient ρ) x :=
        ((contDiffAt_norm (n := 2) ℝ hx0).gradient_right (m := 1) le_rfl).differentiableAt
          one_ne_zero
      have hdu : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * ‖x‖) ‖x‖ := by
        simpa [pow_one] using hasDerivAt_pow 2 ‖x‖
      have hgu : gradient u x = (2 : ℝ) • x := by
        have h := gradient_radial_e3 (F := fun r : ℝ ↦ r ^ 2) hx0 (by rw [hdu.deriv]; exact hdu)
        rw [hdu.deriv, mul_div_cancel_right₀ _ hx.ne'] at h
        exact h
      rw [affineLaplacian_e3_eq lam mu hρdiff, laplacian_norm_e3 hx0, hgu,
        gradient_norm_e3 hx0, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      have hinner_nonneg : 0 ≤ (2 : ℝ) * (‖x‖⁻¹ * ‖x‖ ^ 2) := by positivity
      dsimp only [lam, mu, C, ρ]
      norm_num only [sub_self, zero_mul, Real.exp_zero, one_mul]
      linarith
  exact ⟨hneq, hu, hρ, hρpos, hgrad1, hΔ⟩

/-- **Witness 1 inequalities**: on the non-Levi-Civita, non-constant-potential Euclidean model
from `witness1_superharmonic_nonconst_potential`, all superharmonic theorem/corollary families
(`thm1_ge`, `thm2_ge`, `cor01`, `cor02`, `cor03`, `cor04`, `thm6`, `thm7_ge`, `thm9_ge`, `thm5`,
`thm10_one`, `thm10_two`) hold simultaneously with a `C^∞_c(Ω)` test function `φ` and strictly
positive left- and right-hand integrals. -/
theorem witness1_inequalities_inhabited :
    let I := 𝓘(ℝ, E3)
    let μ := TauCeti.riemannianVolume I E3
    let u : E3 → ℝ := fun x ↦ ‖x‖ ^ 2
    let ρ : E3 → ℝ := fun x ↦ ‖x‖
    let τ : ℝ := affineTau E3 1 1
    ∃ φ : E3 → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ {x : E3 | 0 < ‖x‖} ∧
    (0 < ∫ x, ρ x ^ (-2 : ℝ) * φ x ^ 2 * Real.exp (τ * u x) ∂μ ∧
      ((0 + 2 - 1 : ℝ) / 2) ^ 2 * ∫ x, ρ x ^ (-2 : ℝ) * φ x ^ 2 * Real.exp (τ * u x) ∂μ ≤
        ∫ x, ρ x ^ (0 : ℝ) * ‖affineGrad I 1 1 u φ x‖ ^ 2 * Real.exp (τ * u x) ∂μ ∧
      0 < ∫ x, ρ x ^ (0 : ℝ) * ‖affineGrad I 1 1 u φ x‖ ^ 2 * Real.exp (τ * u x) ∂μ) ∧
    (0 < ∫ x, |φ x| ^ (2 : ℝ) / ρ x ^ (2 : ℝ) * Real.exp (τ * u x) ∂μ ∧
      ∫ x, |φ x| ^ (2 : ℝ) / ρ x ^ (2 : ℝ) * Real.exp (τ * u x) ∂μ ≤
        ((2 : ℝ) / (2 + 1 - 2)) ^ (2 : ℝ) *
          (∫ x, ‖affineGrad I 1 1 u φ x‖ ^ (2 : ℝ) * Real.exp (τ * u x) ∂μ) ^ ((2 : ℝ) / 2) *
          (∫ x, |φ x| ^ (2 : ℝ) * Real.exp (τ * u x) ∂μ) ^ (((2 : ℝ) - 2) / 2) ∧
      0 < ∫ x, ‖affineGrad I 1 1 u φ x‖ ^ (2 : ℝ) * Real.exp (τ * u x) ∂μ ∧
      0 < ∫ x, |φ x| ^ (2 : ℝ) * Real.exp (τ * u x) ∂μ) ∧
    (0 < ∫ x, ρ x ^ (0 : ℝ) * (|φ x| ^ 2 / (1 + ρ x ^ 2) ^ 2) * Real.exp (τ * u x) ∂μ ∧
      (0 + 2 - 1 : ℝ) * (0 + 2 + 1) *
          ∫ x, ρ x ^ (0 : ℝ) * (|φ x| ^ 2 / (1 + ρ x ^ 2) ^ 2) * Real.exp (τ * u x) ∂μ ≤
        ∫ x, ρ x ^ (0 : ℝ) * ‖affineGrad I 1 1 u φ x‖ ^ 2 * Real.exp (τ * u x) ∂μ) ∧
    (0 < ∫ x, (1 + ρ x ^ (2 : ℝ)) ^ (1 : ℝ) / ρ x ^ (2 : ℝ) * φ x ^ 2 *
          Real.exp (τ * u x) ∂μ ∧
      ((2 - 2 * 0 - 1 : ℝ) / 2) ^ 2 *
          ∫ x, (1 + ρ x ^ (2 : ℝ)) ^ (1 : ℝ) / ρ x ^ (2 : ℝ) * φ x ^ 2 *
            Real.exp (τ * u x) ∂μ ≤
        ∫ x, (1 + ρ x ^ (2 : ℝ)) ^ (1 : ℝ) / ρ x ^ (0 : ℝ) * ‖affineGrad I 1 1 u φ x‖ ^ 2 *
          Real.exp (τ * u x) ∂μ) ∧
    (0 < ∫ x, |φ x| ^ 2 / (1 + ρ x ^ 2) ^ (1 - 2 : ℝ) * Real.exp (τ * u x) ∂μ ∧
      2 * (2 - 1 : ℝ) * (2 + 1) *
          ∫ x, |φ x| ^ 2 / (1 + ρ x ^ 2) ^ (1 - 2 : ℝ) * Real.exp (τ * u x) ∂μ ≤
        ∫ x, ‖affineGrad I 1 1 u φ x‖ ^ 2 / (1 + ρ x ^ 2) ^ (-2 : ℝ) *
          Real.exp (τ * u x) ∂μ ∧
      0 < ∫ x, ‖affineGrad I 1 1 u φ x‖ ^ 2 / (1 + ρ x ^ 2) ^ (-2 : ℝ) *
          Real.exp (τ * u x) ∂μ) ∧
    (0 < ∫ x, ρ x ^ (3 / 2 - 4 : ℝ) * φ x ^ 2 * Real.exp (τ * u x) ∂μ ∧
      ((2 + 3 / 2 - 3 : ℝ) ^ 2 * (2 - 3 / 2 + 1) ^ 2 / 16) *
          ∫ x, ρ x ^ (3 / 2 - 4 : ℝ) * φ x ^ 2 * Real.exp (τ * u x) ∂μ ≤
        ∫ x, ρ x ^ (3 / 2 : ℝ) * affineLaplacian I 1 1 u φ x ^ 2 * Real.exp (τ * u x) ∂μ ∧
      0 < ∫ x, ρ x ^ (3 / 2 : ℝ) * affineLaplacian I 1 1 u φ x ^ 2 *
          Real.exp (τ * u x) ∂μ) ∧
    (0 < ∫ x, ρ x ^ (11 / 6 - 2 : ℝ) * ‖affineGrad I 1 1 u φ x‖ ^ 2 * Real.exp (τ * u x) ∂μ ∧
      ((2 - 11 / 6 + 1 : ℝ) ^ 2 / 4) *
          ∫ x, ρ x ^ (11 / 6 - 2 : ℝ) * ‖affineGrad I 1 1 u φ x‖ ^ 2 *
            Real.exp (τ * u x) ∂μ ≤
        ∫ x, ρ x ^ (11 / 6 : ℝ) * affineLaplacian I 1 1 u φ x ^ 2 * Real.exp (τ * u x) ∂μ ∧
      0 < ∫ x, ρ x ^ (11 / 6 : ℝ) * affineLaplacian I 1 1 u φ x ^ 2 *
          Real.exp (τ * u x) ∂μ) ∧
    (0 < ∫ x, ρ x ^ (0 : ℝ) * |φ x| ^ (2 : ℝ) * Real.exp (τ * u x) ∂μ ∧
      ((2 + 0 + 1 : ℝ) / 2) ^ (2 : ℝ) *
          ∫ x, ρ x ^ (0 : ℝ) * |φ x| ^ (2 : ℝ) * Real.exp (τ * u x) ∂μ ≤
        ∫ x, ρ x ^ (0 + 2 : ℝ) *
          |inner ℝ (affineGrad I 1 1 u ρ x) (affineGrad I 1 1 u φ x)| ^ (2 : ℝ) *
          Real.exp (τ * u x) ∂μ ∧
      0 < ∫ x, ρ x ^ (0 + 2 : ℝ) *
          |inner ℝ (affineGrad I 1 1 u ρ x) (affineGrad I 1 1 u φ x)| ^ (2 : ℝ) *
          Real.exp (τ * u x) ∂μ) ∧
    (0 < ∫ x, ρ x ^ (0 + 1 : ℝ) * |φ x| ^ (2 : ℝ) *
          inner ℝ (affineGrad I 1 1 u ρ x) (affineGrad I 1 1 u ρ x) * Real.exp (τ * u x) ∂μ ∧
      ((2 + 0 + 1 : ℝ) / 2) ^ (2 : ℝ) *
          ∫ x, ρ x * ρ x ^ (0 : ℝ) * |φ x| ^ (2 : ℝ) * Real.exp (τ * u x) ∂μ +
        ((2 + 0 + 1 : ℝ) / 2) ^ ((2 : ℝ) - 1) *
          ∫ x, ρ x ^ (0 + 1 : ℝ) * |φ x| ^ (2 : ℝ) *
            inner ℝ (affineGrad I 1 1 u ρ x) (affineGrad I 1 1 u ρ x) *
            Real.exp (τ * u x) ∂μ ≤
        ∫ x, ρ x * ρ x ^ (0 + 2 : ℝ) *
          |inner ℝ (affineGrad I 1 1 u ρ x) (affineGrad I 1 1 u φ x)| ^ (2 : ℝ) *
          Real.exp (τ * u x) ∂μ ∧
      0 < ∫ x, ρ x * ρ x ^ (0 + 2 : ℝ) *
          |inner ℝ (affineGrad I 1 1 u ρ x) (affineGrad I 1 1 u φ x)| ^ (2 : ℝ) *
          Real.exp (τ * u x) ∂μ) ∧
    (0 < ∫ x, φ x ^ 2 * Real.exp (τ * u x) ∂μ ∧
      (((2 + 1 : ℝ) ^ 2 / 4) * (∫ x, φ x ^ 2 * Real.exp (τ * u x) ∂μ) ^ 2 ≤
        (∫ x, ρ x ^ 2 * φ x ^ 2 * Real.exp (τ * u x) ∂μ) *
          (∫ x, ‖affineGrad I 1 1 u φ x‖ ^ 2 * Real.exp (τ * u x) ∂μ) ∧
      0 < ∫ x, ρ x ^ 2 * φ x ^ 2 * Real.exp (τ * u x) ∂μ ∧
      0 < ∫ x, ‖affineGrad I 1 1 u φ x‖ ^ 2 * Real.exp (τ * u x) ∂μ) ∧
      (((2 + 1 : ℝ) ^ 4 / 16) * (∫ x, φ x ^ 2 * Real.exp (τ * u x) ∂μ) ^ 2 ≤
        (∫ x, ρ x ^ 4 * φ x ^ 2 * Real.exp (τ * u x) ∂μ) *
          (∫ x, affineLaplacian I 1 1 u φ x ^ 2 * Real.exp (τ * u x) ∂μ) ∧
      0 < ∫ x, ρ x ^ 4 * φ x ^ 2 * Real.exp (τ * u x) ∂μ ∧
      0 < ∫ x, affineLaplacian I 1 1 u φ x ^ 2 * Real.exp (τ * u x) ∂μ)) := by
  intro I μ u ρ τ
  refine ⟨witnessPhi, witnessPhi_contMDiff, witnessPhi_cs, witnessPhi_tsupport_omega3, ?_⟩
  let φ : E3 → ℝ := witnessPhi
  obtain ⟨_, hu, hρ, hρpos, hgrad1, hΔ⟩ := witness1_superharmonic_nonconst_potential
  let Ω : Set E3 := {x : E3 | 0 < ‖x‖}
  have hΩ : IsOpen Ω := isOpen_omega3
  have hφ : ContMDiff I 𝓘(ℝ) ∞ φ := witnessPhi_contMDiff
  have hφ1 : ContMDiff I 𝓘(ℝ) 1 φ := hφ.of_le (m := 1) (by simp)
  have hφ2 : ContMDiff I 𝓘(ℝ) 2 φ := hφ.of_le (m := 2) (by simp)
  have hφc : HasCompactSupport φ := witnessPhi_cs
  have hφsupp : tsupport φ ⊆ Ω := witnessPhi_tsupport_omega3
  have hx0_ne : φ witnessCenter ≠ 0 := by dsimp [φ]; rw [witnessPhi_at_center]; exact one_ne_zero
  have hu_c : Continuous u := hu.continuous
  have hexp_c : Continuous (fun x : E3 ↦ Real.exp (τ * u x)) :=
    Real.continuous_exp.comp (continuous_const.mul hu_c)
  have hρ1 : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω := hρ.of_le (m := 1) (by simp)
  have hρ_c : ContinuousOn ρ Ω := hρ.continuousOn
  have hwpos : ∀ s : ℝ, 0 < ∫ x, ρ x ^ s * φ x ^ 2 * Real.exp (τ * u x) ∂μ := fun s ↦ by
    have heq : (fun x ↦ ρ x ^ s * φ x ^ 2 * Real.exp (τ * u x)) =
        fun x ↦ (ρ x ^ s * Real.exp (τ * u x)) * φ x ^ 2 := by funext x; ring
    rw [heq]
    exact pos_integral_bump_weight hΩ (fun x ↦ ρ x ^ s * Real.exp (τ * u x))
      (((contMDiffOn_rpow_of_ne s hρ1 fun x hx ↦ (hρpos x hx).ne').continuousOn).mul
        hexp_c.continuousOn)
      (fun x hx ↦ mul_pos (Real.rpow_pos_of_pos (hρpos x hx) _) (Real.exp_pos _))
      hφ.continuous hφc hφsupp hx0_ne
  have htau_eq : affineTau E3 1 1 + 1 - 1 = τ := by ring
  have hthm1 := thm1_ge 1 1 0 2 hΩ (hu.of_le (m := 1) (by simp)) hρ1
    hρpos hgrad1 hΔ (by norm_num) hφ1 hφc hφsupp
  have hthm1' : ((0 + 2 - 1 : ℝ) / 2) ^ 2 *
        ∫ x, ρ x ^ (-2 : ℝ) * φ x ^ 2 * Real.exp (τ * u x) ∂μ ≤
      ∫ x, ρ x ^ (0 : ℝ) * ‖affineGrad I 1 1 u φ x‖ ^ 2 * Real.exp (τ * u x) ∂μ := by
    simpa only [show (0 : ℝ) - 2 = -2 by norm_num, htau_eq] using hthm1
  have hthm1_lhs_pos := hwpos (-2)
  have hthm1_rhs_pos :
      0 < ∫ x, ρ x ^ (0 : ℝ) * ‖affineGrad I 1 1 u φ x‖ ^ 2 * Real.exp (τ * u x) ∂μ :=
    lt_of_lt_of_le (mul_pos (by norm_num) hthm1_lhs_pos) hthm1'
  have hthm2 := thm2_ge 1 1 2 2 2 hΩ (by norm_num) (Or.inr (by norm_num)) le_rfl (by norm_num)
    (hu.of_le (m := 1) (by simp)) hρ1 hρpos hgrad1 hΔ hφ1 hφc hφsupp
  have hthm2_lhs_pos : 0 < ∫ x, |φ x| ^ (2 : ℝ) / ρ x ^ (2 : ℝ) * Real.exp (τ * u x) ∂μ := by
    have heq : (fun x ↦ |φ x| ^ (2 : ℝ) / ρ x ^ (2 : ℝ) * Real.exp (τ * u x)) =
        fun x ↦ ((ρ x ^ (2 : ℝ))⁻¹ * Real.exp (τ * u x)) * |φ x| ^ (2 : ℝ) := by
      funext x; ring
    rw [heq]
    refine pos_integral_bump_weight_rpow hΩ (fun x ↦ (ρ x ^ (2 : ℝ))⁻¹ * Real.exp (τ * u x)) ?_
      (fun x hx ↦ mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos (hρpos x hx) _)) (Real.exp_pos _))
      hφ.continuous hφc hφsupp hx0_ne (by norm_num)
    exact ((contMDiffOn_rpow_of_ne 2 hρ1 fun x hx ↦ (hρpos x hx).ne').continuousOn.inv₀
      fun x hx ↦ (Real.rpow_pos_of_pos (hρpos x hx) _).ne').mul hexp_c.continuousOn
  have hthm2_grad_pos : 0 < ∫ x, ‖affineGrad I 1 1 u φ x‖ ^ (2 : ℝ) * Real.exp (τ * u x) ∂μ := by
    simpa [Real.rpow_two] using hthm1_rhs_pos
  have hthm2_l2_pos : 0 < ∫ x, |φ x| ^ (2 : ℝ) * Real.exp (τ * u x) ∂μ := by
    simpa [Real.rpow_two, sq_abs] using hwpos 0
  have hcor02 := cor02 1 1 0 2 hΩ (hu.of_le (m := 1) (by simp)) hρ1
    hρpos hgrad1 hΔ (by norm_num) hφ1 hφc hφsupp
  have hcor02' : (0 + 2 - 1 : ℝ) * (0 + 2 + 1) *
        ∫ x, ρ x ^ (0 : ℝ) * (|φ x| ^ 2 / (1 + ρ x ^ 2) ^ 2) * Real.exp (τ * u x) ∂μ ≤
      ∫ x, ρ x ^ (0 : ℝ) * ‖affineGrad I 1 1 u φ x‖ ^ 2 * Real.exp (τ * u x) ∂μ := by
    simpa only [show (2 + 0 - 1 : ℝ) * (2 + 0 + 1) = (0 + 2 - 1) * (0 + 2 + 1) by ring, htau_eq]
      using hcor02
  have hcor02_pos :
      0 < ∫ x, ρ x ^ (0 : ℝ) * (|φ x| ^ 2 / (1 + ρ x ^ 2) ^ 2) * Real.exp (τ * u x) ∂μ := by
    have heq : (fun x ↦ ρ x ^ (0 : ℝ) * (|φ x| ^ 2 / (1 + ρ x ^ 2) ^ 2) * Real.exp (τ * u x)) =
        fun x ↦ (((1 + ρ x ^ 2) ^ 2)⁻¹ * Real.exp (τ * u x)) * φ x ^ 2 := by
      funext x; rw [Real.rpow_zero, sq_abs]; ring
    rw [heq]
    have h1p2 : ContinuousOn (fun x ↦ (1 + ρ x ^ 2) ^ 2) Ω :=
      ((continuousOn_const (c := (1 : ℝ))).add (hρ_c.pow 2)).pow 2
    refine pos_integral_bump_weight hΩ
      (fun x ↦ ((1 + ρ x ^ 2) ^ 2)⁻¹ * Real.exp (τ * u x))
      ((h1p2.inv₀ fun x _ ↦ pow_ne_zero 2 (by positivity)).mul hexp_c.continuousOn)
      (fun x _ ↦ mul_pos (inv_pos.mpr (pow_pos (by positivity) 2)) (Real.exp_pos _))
      hφ.continuous hφc hφsupp hx0_ne
  have hcor03 := cor03 1 1 2 1 0 1 1 2 hΩ (hu.of_le (m := 1) (by simp))
    hρ1 hρpos hgrad1 hΔ one_pos one_pos (by norm_num) (by norm_num)
    hφ1 hφc hφsupp
  have hcor03_pos :
      0 < ∫ x, (1 + ρ x ^ (2 : ℝ)) ^ (1 : ℝ) / ρ x ^ (2 : ℝ) * φ x ^ 2 *
        Real.exp (τ * u x) ∂μ := by
    have heq : (fun x ↦ (1 + ρ x ^ (2 : ℝ)) ^ (1 : ℝ) / ρ x ^ (2 : ℝ) * φ x ^ 2 *
          Real.exp (τ * u x)) =
        fun x ↦ ((1 + ρ x ^ (2 : ℝ)) ^ (1 : ℝ) / ρ x ^ (2 : ℝ) * Real.exp (τ * u x)) *
          φ x ^ 2 := by funext x; ring
    rw [heq]
    refine pos_integral_bump_weight hΩ
      (fun x ↦ (1 + ρ x ^ (2 : ℝ)) ^ (1 : ℝ) / ρ x ^ (2 : ℝ) * Real.exp (τ * u x)) ?_
      (fun x hx ↦ mul_pos (div_pos (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_pos_of_pos (hρpos x hx) _)) (Real.exp_pos _))
      hφ.continuous hφc hφsupp hx0_ne
    have hc1 : ContinuousOn (fun x ↦ (1 + ρ x ^ (2 : ℝ)) ^ (1 : ℝ)) Ω :=
      (contMDiffOn_rpow_of_ne 1 (contMDiffOn_const.add (contMDiffOn_rpow_of_ne 2
        hρ1 fun x hx ↦ (hρpos x hx).ne'))
        (fun x hx ↦ (by positivity : 0 < 1 + ρ x ^ (2 : ℝ)).ne')).continuousOn
    exact (hc1.div (contMDiffOn_rpow_of_ne 2 hρ1 fun x hx ↦ (hρpos x hx).ne').continuousOn
      fun x hx ↦ (Real.rpow_pos_of_pos (hρpos x hx) _).ne').mul hexp_c.continuousOn
  have hcor04 := cor04 1 1 2 2 hΩ (hu.of_le (m := 1) (by simp)) hρ1
    hρpos hgrad1 hΔ one_lt_two hφ1 hφc hφsupp
  have hcor04' : 2 * (2 - 1 : ℝ) * (2 + 1) *
        ∫ x, |φ x| ^ 2 / (1 + ρ x ^ 2) ^ (1 - 2 : ℝ) * Real.exp (τ * u x) ∂μ ≤
      ∫ x, ‖affineGrad I 1 1 u φ x‖ ^ 2 / (1 + ρ x ^ 2) ^ (-2 : ℝ) * Real.exp (τ * u x) ∂μ := by
    simpa only [htau_eq] using hcor04
  have hcor04_lhs_pos :
      0 < ∫ x, |φ x| ^ 2 / (1 + ρ x ^ 2) ^ (1 - 2 : ℝ) * Real.exp (τ * u x) ∂μ := by
    have heq : (fun x ↦ |φ x| ^ 2 / (1 + ρ x ^ 2) ^ (1 - 2 : ℝ) * Real.exp (τ * u x)) =
        fun x ↦ (((1 + ρ x ^ 2) ^ (1 - 2 : ℝ))⁻¹ * Real.exp (τ * u x)) * φ x ^ 2 := by
      funext x; rw [sq_abs]; ring
    rw [heq]
    refine pos_integral_bump_weight hΩ
      (fun x ↦ ((1 + ρ x ^ 2) ^ (1 - 2 : ℝ))⁻¹ * Real.exp (τ * u x)) ?_
      (fun x _ ↦ mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)) (Real.exp_pos _))
      hφ.continuous hφc hφsupp hx0_ne
    have h1r : ContinuousOn (fun x ↦ (1 + ρ x ^ 2) ^ (1 - 2 : ℝ)) Ω :=
      (contMDiffOn_rpow_of_ne (1 - 2 : ℝ) (contMDiffOn_const.add (hρ1.pow 2))
        fun x _ ↦ (by positivity : (0 : ℝ) < 1 + ρ x ^ 2).ne').continuousOn
    exact (h1r.inv₀ fun x _ ↦ (Real.rpow_pos_of_pos (by positivity) _).ne').mul hexp_c.continuousOn
  have hcor04_rhs_pos :
      0 < ∫ x, ‖affineGrad I 1 1 u φ x‖ ^ 2 / (1 + ρ x ^ 2) ^ (-2 : ℝ) *
        Real.exp (τ * u x) ∂μ :=
    lt_of_lt_of_le (mul_pos (by norm_num) hcor04_lhs_pos) hcor04'
  have hthm6 := thm6 1 1 (3 / 2) 2 hΩ one_lt_two (by norm_num) (by norm_num)
    (hu.of_le (m := 1) (by simp)) hρ1 hρpos hgrad1 hΔ hφ2 hφc hφsupp
  have hthm6' : ((2 + 3 / 2 - 3 : ℝ) ^ 2 * (2 - 3 / 2 + 1) ^ 2 / 16) *
        ∫ x, ρ x ^ (3 / 2 - 4 : ℝ) * φ x ^ 2 * Real.exp (τ * u x) ∂μ ≤
      ∫ x, ρ x ^ (3 / 2 : ℝ) * affineLaplacian I 1 1 u φ x ^ 2 * Real.exp (τ * u x) ∂μ := by
    simpa only [htau_eq] using hthm6
  have hthm6_lhs_pos := hwpos (3 / 2 - 4)
  have hthm6_rhs_pos :
      0 < ∫ x, ρ x ^ (3 / 2 : ℝ) * affineLaplacian I 1 1 u φ x ^ 2 * Real.exp (τ * u x) ∂μ :=
    lt_of_lt_of_le (mul_pos (by norm_num) hthm6_lhs_pos) hthm6'
  have hthm7 := thm7_ge 1 1 (11 / 6) 2 hΩ one_lt_two (by norm_num) (by norm_num)
    (hu.of_le (m := 1) (by simp)) hρ1 hρpos hgrad1 hΔ hφ2 hφc hφsupp
  have hthm7' : ((2 - 11 / 6 + 1 : ℝ) ^ 2 / 4) *
        ∫ x, ρ x ^ (11 / 6 - 2 : ℝ) * ‖affineGrad I 1 1 u φ x‖ ^ 2 * Real.exp (τ * u x) ∂μ ≤
      ∫ x, ρ x ^ (11 / 6 : ℝ) * affineLaplacian I 1 1 u φ x ^ 2 * Real.exp (τ * u x) ∂μ := by
    simpa only [htau_eq] using hthm7
  have hthm1_aux := thm1_ge 1 1 (11 / 6 - 2) 2 hΩ (hu.of_le (m := 1) (by simp))
    hρ1 hρpos hgrad1 hΔ (by norm_num) hφ1 hφc hφsupp
  have hthm1_aux' : ((11 / 6 - 2 + 2 - 1 : ℝ) / 2) ^ 2 *
        ∫ x, ρ x ^ (11 / 6 - 2 - 2 : ℝ) * φ x ^ 2 * Real.exp (τ * u x) ∂μ ≤
      ∫ x, ρ x ^ (11 / 6 - 2 : ℝ) * ‖affineGrad I 1 1 u φ x‖ ^ 2 * Real.exp (τ * u x) ∂μ := by
    simpa only [htau_eq] using hthm1_aux
  have hthm7_lhs_pos :
      0 < ∫ x, ρ x ^ (11 / 6 - 2 : ℝ) * ‖affineGrad I 1 1 u φ x‖ ^ 2 * Real.exp (τ * u x) ∂μ :=
    lt_of_lt_of_le (mul_pos (by norm_num) (hwpos (11 / 6 - 2 - 2))) hthm1_aux'
  have hthm7_rhs_pos :
      0 < ∫ x, ρ x ^ (11 / 6 : ℝ) * affineLaplacian I 1 1 u φ x ^ 2 * Real.exp (τ * u x) ∂μ :=
    lt_of_lt_of_le (mul_pos (by norm_num) hthm7_lhs_pos) hthm7'
  have hthm9 := thm9_ge 1 1 0 2 2 hΩ one_lt_two (by norm_num) (hu.of_le (m := 1) (by simp))
    hρ1 hρpos hgrad1 hΔ hφ1 hφc hφsupp
  have hthm9' : ((2 + 0 + 1 : ℝ) / 2) ^ (2 : ℝ) *
        ∫ x, ρ x ^ (0 : ℝ) * |φ x| ^ (2 : ℝ) * Real.exp (τ * u x) ∂μ ≤
      ∫ x, ρ x ^ (0 + 2 : ℝ) *
        |inner ℝ (affineGrad I 1 1 u ρ x) (affineGrad I 1 1 u φ x)| ^ (2 : ℝ) *
        Real.exp (τ * u x) ∂μ := by
    simpa only [htau_eq] using hthm9
  have hthm9_lhs_pos : 0 < ∫ x, ρ x ^ (0 : ℝ) * |φ x| ^ (2 : ℝ) * Real.exp (τ * u x) ∂μ := by
    simpa [Real.rpow_two, sq_abs] using hwpos 0
  have hthm9_rhs_pos :
      0 < ∫ x, ρ x ^ (0 + 2 : ℝ) *
        |inner ℝ (affineGrad I 1 1 u ρ x) (affineGrad I 1 1 u φ x)| ^ (2 : ℝ) *
        Real.exp (τ * u x) ∂μ :=
    lt_of_lt_of_le (mul_pos (by norm_num) hthm9_lhs_pos) hthm9'
  have hthm5 := thm5 1 1 0 2 2 hΩ one_lt_two (by norm_num) (hu.of_le (m := 1) (by simp))
    hρ1 (fun x hx ↦ (hρpos x hx).le) hρ1
    hρpos hgrad1 hΔ hφ1 hφc hφsupp
  have hthm5' : ((2 + 0 + 1 : ℝ) / 2) ^ (2 : ℝ) *
        ∫ x, ρ x * ρ x ^ (0 : ℝ) * |φ x| ^ (2 : ℝ) * Real.exp (τ * u x) ∂μ +
      ((2 + 0 + 1 : ℝ) / 2) ^ ((2 : ℝ) - 1) *
        ∫ x, ρ x ^ (0 + 1 : ℝ) * |φ x| ^ (2 : ℝ) *
          inner ℝ (affineGrad I 1 1 u ρ x) (affineGrad I 1 1 u ρ x) *
          Real.exp (τ * u x) ∂μ ≤
      ∫ x, ρ x * ρ x ^ (0 + 2 : ℝ) *
        |inner ℝ (affineGrad I 1 1 u ρ x) (affineGrad I 1 1 u φ x)| ^ (2 : ℝ) *
        Real.exp (τ * u x) ∂μ := by
    simpa only [htau_eq] using hthm5
  have hthm5_rem_pos :
      0 < ∫ x, ρ x ^ (0 + 1 : ℝ) * |φ x| ^ (2 : ℝ) *
        inner ℝ (affineGrad I 1 1 u ρ x) (affineGrad I 1 1 u ρ x) * Real.exp (τ * u x) ∂μ := by
    have hcongr : ∫ x, ρ x ^ (0 + 1 : ℝ) * |φ x| ^ (2 : ℝ) *
          inner ℝ (affineGrad I 1 1 u ρ x) (affineGrad I 1 1 u ρ x) * Real.exp (τ * u x) ∂μ =
        ∫ x, ρ x ^ (0 + 1 : ℝ) * φ x ^ 2 * Real.exp (τ * u x) ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hx : x ∈ Ω
      · rw [real_inner_self_eq_norm_sq, hgrad1 x hx, one_pow, mul_one, Real.rpow_two, sq_abs]
      · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφsupp h)
        simp [h0]
    rw [hcongr]
    exact hwpos (0 + 1)
  have hthm5_main_pos :
      0 < ∫ x, ρ x * ρ x ^ (0 : ℝ) * |φ x| ^ (2 : ℝ) * Real.exp (τ * u x) ∂μ := by
    simpa only [Real.rpow_two, sq_abs, Real.rpow_zero, Real.rpow_one, mul_one] using hwpos 1
  have hthm5_rhs_pos :
      0 < ∫ x, ρ x * ρ x ^ (0 + 2 : ℝ) *
        |inner ℝ (affineGrad I 1 1 u ρ x) (affineGrad I 1 1 u φ x)| ^ (2 : ℝ) *
        Real.exp (τ * u x) ∂μ :=
    lt_of_lt_of_le (add_pos (mul_pos (by norm_num) hthm5_main_pos)
      (mul_pos (by norm_num) hthm5_rem_pos)) hthm5'
  have hthm10_1 := thm10_one 1 1 2 hΩ (by norm_num) (hu.of_le (m := 1) (by simp))
    hρ1 hρpos hgrad1 hΔ hφ1 hφc hφsupp
  have hthm10_2 := thm10_two 1 1 2 hΩ (by norm_num) (hu.of_le (m := 1) (by simp))
    hρ1 hρpos hgrad1 hΔ hφ2 hφc hφsupp
  have hthm10_2' : ((2 + 1 : ℝ) ^ 4 / 16) * (∫ x, φ x ^ 2 * Real.exp (τ * u x) ∂μ) ^ 2 ≤
      (∫ x, ρ x ^ 4 * φ x ^ 2 * Real.exp (τ * u x) ∂μ) *
        (∫ x, affineLaplacian I 1 1 u φ x ^ 2 * Real.exp (τ * u x) ∂μ) := by
    simpa only [htau_eq] using hthm10_2
  have hA0_pos : 0 < ∫ x, φ x ^ 2 * Real.exp (τ * u x) ∂μ := by
    simpa only [Real.rpow_zero, one_mul] using hwpos 0
  have hB0_pos : 0 < ∫ x, ρ x ^ 2 * φ x ^ 2 * Real.exp (τ * u x) ∂μ := by
    have heq : (fun x ↦ ρ x ^ (2 : ℝ) * φ x ^ 2 * Real.exp (τ * u x)) =
        fun x ↦ ρ x ^ 2 * φ x ^ 2 * Real.exp (τ * u x) := by funext x; rw [Real.rpow_two]
    rw [← heq]
    exact hwpos 2
  have hD0_pos : 0 < ∫ x, ρ x ^ 4 * φ x ^ 2 * Real.exp (τ * u x) ∂μ := by
    have heq : (fun x ↦ ρ x ^ (4 : ℝ) * φ x ^ 2 * Real.exp (τ * u x)) =
        fun x ↦ ρ x ^ 4 * φ x ^ 2 * Real.exp (τ * u x) := by
      funext x
      rw [← Real.rpow_natCast (ρ x) 4]
      norm_num
    rw [← heq]
    exact hwpos 4
  have hG0_pos : 0 < ∫ x, ‖affineGrad I 1 1 u φ x‖ ^ 2 * Real.exp (τ * u x) ∂μ := by
    simpa only [Real.rpow_zero, one_mul] using hthm1_rhs_pos
  have hL0_pos : 0 < ∫ x, affineLaplacian I 1 1 u φ x ^ 2 * Real.exp (τ * u x) ∂μ := by
    have hprod : 0 < (∫ x, ρ x ^ 4 * φ x ^ 2 * Real.exp (τ * u x) ∂μ) *
        (∫ x, affineLaplacian I 1 1 u φ x ^ 2 * Real.exp (τ * u x) ∂μ) :=
      lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos hA0_pos 2)) hthm10_2'
    exact pos_of_mul_pos_right hprod hD0_pos.le
  refine ⟨⟨hthm1_lhs_pos, hthm1', hthm1_rhs_pos⟩,
    ⟨hthm2_lhs_pos, by simpa only [htau_eq] using hthm2, hthm2_grad_pos, hthm2_l2_pos⟩,
    ⟨hcor02_pos, hcor02'⟩,
    ⟨hcor03_pos, ?_⟩,
    ⟨hcor04_lhs_pos, hcor04', hcor04_rhs_pos⟩,
    ⟨hthm6_lhs_pos, hthm6', hthm6_rhs_pos⟩,
    ⟨hthm7_lhs_pos, hthm7', hthm7_rhs_pos⟩,
    ⟨hthm9_lhs_pos, hthm9', hthm9_rhs_pos⟩,
    ⟨hthm5_rem_pos, hthm5', hthm5_rhs_pos⟩,
    ⟨hA0_pos, ⟨by simpa only [htau_eq] using hthm10_1, hB0_pos, hG0_pos⟩,
      ⟨hthm10_2', hD0_pos, hL0_pos⟩⟩⟩
  · simpa only [htau_eq, one_mul, mul_zero, zero_add] using hcor03

/-- **Witness 1 (`thm4` / `thm4_drop_remainder`)**: on the same non-Levi-Civita (`lam = 1, mu = 1`),
non-constant-potential (`u(x) = ‖x‖^2`) model with `a ≡ 1`, `w(x) = ‖x‖^(-1/2)`, and
`b(x) = (1/4)‖x‖^(-2)` on `Ω = {x : E3 | 0 < ‖x‖}`, the two-weight Hardy inequality `thm4` and
`thm4_drop_remainder` hold with strictly positive remainder and strictly positive LHS and RHS. -/
theorem witness1_two_weight_thm4 :
    let I := 𝓘(ℝ, E3)
    let μ := TauCeti.riemannianVolume I E3
    let u : E3 → ℝ := fun x ↦ ‖x‖ ^ 2
    let a : E3 → ℝ := fun _ ↦ 1
    let w : E3 → ℝ := fun x ↦ ‖x‖ ^ (-1 / 2 : ℝ)
    let b : E3 → ℝ := fun x ↦ (1 / 4 : ℝ) * ‖x‖ ^ (-2 : ℝ)
    let τ : ℝ := affineTau E3 1 1
    ∃ φ : E3 → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ {x : E3 | 0 < ‖x‖} ∧
    (0 < ∫ x, a x * w x ^ 2 * ‖affineGrad I 1 1 u (fun y ↦ φ y / w y) x‖ ^ 2 *
        Real.exp (τ * u x) ∂μ ∧
      0 < ∫ x, b x * φ x ^ 2 * Real.exp (τ * u x) ∂μ ∧
      0 < ∫ x, a x * ‖affineGrad I 1 1 u φ x‖ ^ 2 * Real.exp (τ * u x) ∂μ ∧
      ∫ x, a x * w x ^ 2 * ‖affineGrad I 1 1 u (fun y ↦ φ y / w y) x‖ ^ 2 *
          Real.exp (τ * u x) ∂μ ≤
        ∫ x, (a x * ‖affineGrad I 1 1 u φ x‖ ^ 2 * Real.exp (τ * u x) -
          b x * φ x ^ 2 * Real.exp (τ * u x)) ∂μ ∧
      ∫ x, b x * φ x ^ 2 * Real.exp (τ * u x) ∂μ ≤
        ∫ x, a x * ‖affineGrad I 1 1 u φ x‖ ^ 2 * Real.exp (τ * u x) ∂μ) := by
  intro I μ u a w b τ
  refine ⟨witnessPhi, witnessPhi_contMDiff, witnessPhi_cs, witnessPhi_tsupport_omega3, ?_⟩
  let φ : E3 → ℝ := witnessPhi
  obtain ⟨_, hu, hρ, hρpos, hgrad1, hΔ⟩ := witness1_superharmonic_nonconst_potential
  let Ω : Set E3 := {x : E3 | 0 < ‖x‖}
  have hΩ : IsOpen Ω := isOpen_omega3
  have ha_cd : ContMDiffOn I 𝓘(ℝ) 1 a Ω := contMDiffOn_const
  have ha : ContinuousOn a Ω := continuousOn_const
  have ha0 : ∀ x ∈ Ω, 0 ≤ a x := fun _ _ ↦ zero_le_one
  have hw2 : ContMDiffOn I 𝓘(ℝ) 2 w Ω :=
    contMDiffOn_rpow_of_ne (-1 / 2) (contMDiffOn_norm_omega3.of_le (m := 2) (by simp))
      fun _ hx ↦ hx.ne'
  have hw1 : ContMDiffOn I 𝓘(ℝ) 1 w Ω := hw2.of_le one_le_two
  have hwpos : ∀ x ∈ Ω, 0 < w x := fun _ hx ↦ Real.rpow_pos_of_pos hx _
  have hb : ContinuousOn b Ω := continuousOn_const.mul
    ((contMDiffOn_rpow_of_ne (-2) (contMDiffOn_norm_omega3.of_le (m := 1) (by simp))
      fun _ hx ↦ hx.ne').continuousOn)
  have hφ : ContMDiff I 𝓘(ℝ) 1 φ := witnessPhi_contMDiff.of_le (m := 1) (by simp)
  have hφc : HasCompactSupport φ := witnessPhi_cs
  have hφsupp : tsupport φ ⊆ Ω := witnessPhi_tsupport_omega3
  have hw_ineq : IsWeakNegAffineDivWeightedGradGe I 1 1 u a w
      (fun x ↦ b x * w x * Real.exp ((affineTau E3 1 1 + 1 - 1) * u x)) Ω := by
    refine isWeakNegAffineDivWeightedGradGe_of_ge 1 1 hΩ (hu.of_le (m := 1) (by simp)) ha_cd hw2
      (hb.mul hw1.continuousOn |>.mul (Real.continuous_exp.comp
        (continuous_const.mul hu.continuous)).continuousOn) ?_
    intro x hx
    have hx0 : x ≠ 0 := norm_pos_iff.mp hx
    have hw_diff : DifferentiableAt ℝ (gradient w) x :=
      (((contDiffAt_norm (n := 2) ℝ hx0).rpow_const_of_ne hx.ne').gradient_right
        (m := 1) le_rfl).differentiableAt one_ne_zero
    have hdu : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * ‖x‖) ‖x‖ := by
      simpa [pow_one] using hasDerivAt_pow 2 ‖x‖
    have hgu : gradient u x = (2 : ℝ) • x := by
      have h := gradient_radial_e3 (F := fun r : ℝ ↦ r ^ 2) hx0 (by rw [hdu.deriv]; exact hdu)
      rw [hdu.deriv, mul_div_cancel_right₀ _ hx.ne'] at h
      exact h
    have hdw : HasDerivAt (fun r : ℝ ↦ r ^ (-1 / 2 : ℝ))
        ((-1 / 2 : ℝ) * ‖x‖ ^ (-3 / 2 : ℝ)) ‖x‖ := by
      simpa [show (-1 / 2 : ℝ) - 1 = -3 / 2 by norm_num] using
        (hasDerivAt_id ‖x‖).rpow_const (p := (-1 / 2 : ℝ)) (Or.inl hx.ne')
    have hgw : gradient w x = ((-1 / 2 : ℝ) * ‖x‖ ^ (-5 / 2 : ℝ)) • x := by
      have h := gradient_radial_e3 (F := fun r : ℝ ↦ r ^ (-1 / 2 : ℝ)) hx0
        (by rw [hdw.deriv]; exact hdw)
      rw [hdw.deriv, mul_div_assoc, ← Real.rpow_sub_one hx.ne'] at h
      simpa [w, show (-3 / 2 : ℝ) - 1 = -5 / 2 by norm_num] using h
    have hΔw : Δ w x = -(1 / 4 : ℝ) * ‖x‖ ^ (-5 / 2 : ℝ) := by
      have h := TauCeti.laplacian_norm_rpow_of_ne (-1 / 2 : ℝ) hx0
      rw [finrank_euclideanSpace_fin] at h
      simpa [w, show (-1 / 2 : ℝ) * (-1 / 2 + 3 - 2) = -(1 / 4) by norm_num,
        show (-1 / 2 : ℝ) - 2 = -5 / 2 by norm_num] using h
    have hmv : mvfderiv I a x (affineGrad I 1 1 u w x) = 0 := by
      rw [← TauCeti.Manifold.inner_mgradient, show a = fun _ : E3 ↦ (1 : ℝ) from rfl,
        TauCeti.Manifold.mgradient_const, Pi.zero_apply, inner_zero_left]
    have hinn_nonpos : inner ℝ (gradient u x) (gradient w x) ≤ 0 := by
      rw [hgu, hgw, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      nlinarith [Real.rpow_pos_of_pos hx (-5 / 2 : ℝ), sq_nonneg ‖x‖]
    have hlap_le : affineLaplacian I 1 1 u w x ≤ -(1 / 4 : ℝ) * ‖x‖ ^ (-5 / 2 : ℝ) := by
      rw [affineLaplacian_e3_eq 1 1 hw_diff, hΔw]
      norm_num only [sub_self, zero_mul, Real.exp_zero, one_mul]
      linarith
    have hbw : b x * w x = (1 / 4 : ℝ) * ‖x‖ ^ (-5 / 2 : ℝ) := by
      dsimp only [b, w]
      rw [mul_assoc, ← Real.rpow_add hx, show (-2 : ℝ) + -1 / 2 = -5 / 2 by norm_num]
    dsimp only [a]
    rw [hmv, add_zero, one_mul, show affineTau E3 1 1 + 1 - 1 = affineTau E3 1 1 by ring, hbw,
      show -(Real.exp (affineTau E3 1 1 * u x) * affineLaplacian I 1 1 u w x) =
        (-affineLaplacian I 1 1 u w x) * Real.exp (affineTau E3 1 1 * u x) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have h4 := thm4 1 1 hΩ (hu.of_le (m := 1) (by simp)) ha hb hw1 hwpos hw_ineq hφ hφc hφsupp
  have h4_drop := thm4_drop_remainder 1 1 hΩ (hu.of_le (m := 1) (by simp)) ha ha0 hb hw1 hwpos
    hw_ineq hφ hφc hφsupp
  obtain ⟨hψ, hψc, hψsupp, _⟩ := contMDiff_div_of_tsupport_subset hΩ hw1
    (fun x hx ↦ (hwpos x hx).ne') hφ hφc hφsupp
  let ψ : E3 → ℝ := fun y ↦ φ y / w y
  have hψ_sub_φ : tsupport ψ ⊆ tsupport witnessPhi :=
    closure_minimal (fun y hy ↦ subset_tsupport witnessPhi fun h0 ↦ hy (by simp [ψ, φ, h0]))
      (isClosed_tsupport witnessPhi)
  have hψx0 : ψ witnessCenter ≠ 0 := by
    have hw_pos_c : 0 < w witnessCenter := hwpos witnessCenter (witnessPhi_tsupport_omega3
      (subset_tsupport witnessPhi
        (Function.mem_support.mpr (by rw [witnessPhi_at_center]; exact one_ne_zero))))
    simp [ψ, φ, witnessPhi_at_center, hw_pos_c.ne']
  have hψ_l2_pos : 0 < ∫ x, ‖x‖ ^ (-2 : ℝ) * ψ x ^ 2 * Real.exp (τ * u x) ∂μ := by
    have heq : (fun x ↦ ‖x‖ ^ (-2 : ℝ) * ψ x ^ 2 * Real.exp (τ * u x)) =
        fun x ↦ (‖x‖ ^ (-2 : ℝ) * Real.exp (τ * u x)) * ψ x ^ 2 := by funext x; ring
    rw [heq]
    exact pos_integral_bump_weight hΩ (fun x ↦ ‖x‖ ^ (-2 : ℝ) * Real.exp (τ * u x))
      (((contMDiffOn_rpow_of_ne (-2) (contMDiffOn_norm_omega3.of_le (m := 1) (by simp))
        fun _ hx ↦ hx.ne').continuousOn).mul
        (Real.continuous_exp.comp (continuous_const.mul hu.continuous)).continuousOn)
      (fun x hx ↦ mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _))
      hψ.continuous hψc hψsupp hψx0
  have hthm1_ψ := thm1_ge 1 1 0 2 hΩ (hu.of_le (m := 1) (by simp)) (hρ.of_le (m := 1) (by simp))
    hρpos hgrad1 hΔ (by norm_num) hψ hψc hψsupp
  have hthm1_ψ' : ((0 + 2 - 1 : ℝ) / 2) ^ 2 *
        ∫ x, ‖x‖ ^ (-2 : ℝ) * ψ x ^ 2 * Real.exp (τ * u x) ∂μ ≤
      ∫ x, ‖affineGrad I 1 1 u ψ x‖ ^ 2 * Real.exp (τ * u x) ∂μ := by
    simpa only [show (0 : ℝ) - 2 = -2 by norm_num, Real.rpow_zero, one_mul,
      show affineTau E3 1 1 + 1 - 1 = τ by ring] using hthm1_ψ
  have hψ_grad_pos : 0 < ∫ x, ‖affineGrad I 1 1 u ψ x‖ ^ 2 * Real.exp (τ * u x) ∂μ :=
    lt_of_lt_of_le (mul_pos (by norm_num) hψ_l2_pos) hthm1_ψ'
  have hw2_lb : ∀ x, (2 / 5 : ℝ) * (‖affineGrad I 1 1 u ψ x‖ ^ 2 * Real.exp (τ * u x)) ≤
      a x * w x ^ 2 * ‖affineGrad I 1 1 u ψ x‖ ^ 2 * Real.exp (τ * u x) := by
    intro x
    by_cases hx : x ∈ tsupport ψ
    · have hle : ‖x‖ ≤ 5 / 2 := witnessPhi_tsupport_ball_le x (hψ_sub_φ hx)
      have hxpos : 0 < ‖x‖ := witnessPhi_tsupport_omega3 (hψ_sub_φ hx)
      have hw2_ge : 2 / 5 ≤ w x ^ 2 := by
        have hw_sq : w x ^ 2 = ‖x‖⁻¹ := by
          dsimp [w]
          rw [← Real.rpow_two, ← Real.rpow_mul hxpos.le,
            show (-1 / 2 : ℝ) * 2 = -1 by norm_num, Real.rpow_neg_one]
        rw [hw_sq]
        have hinv : (5 / 2 : ℝ)⁻¹ ≤ ‖x‖⁻¹ := inv_anti₀ hxpos hle
        linarith
      dsimp only [a]
      rw [one_mul, mul_assoc (w x ^ 2)]
      exact mul_le_mul_of_nonneg_right hw2_ge (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    · have h0 : affineGrad I 1 1 u ψ x = 0 := affineGrad_eq_zero_of_notMem_tsupport 1 1 u hx
      simp [h0]
  have hint_ψ1 : Integrable (fun x ↦ (2 / 5 : ℝ) *
      (‖affineGrad I 1 1 u ψ x‖ ^ 2 * Real.exp (τ * u x))) μ :=
    ((integrable_a_norm_sq_affineGrad_e3 1 1 hΩ (hu.of_le (m := 1) (by simp))
      (continuousOn_const (c := (1 : ℝ))) hψ hψc hψsupp).const_mul (2 / 5 : ℝ)).congr
      (Filter.Eventually.of_forall fun x ↦ by
        simp [I, u, ψ, show affineTau E3 1 1 + 1 - 1 = τ by ring])
  have hint_ψ2 : Integrable (fun x ↦ a x * w x ^ 2 * ‖affineGrad I 1 1 u ψ x‖ ^ 2 *
      Real.exp (τ * u x)) μ := by
    have hcont : ContinuousOn (fun x ↦ a x * w x ^ 2) Ω := ha.mul (hw1.continuousOn.pow 2)
    simpa [mul_assoc, show affineTau E3 1 1 + 1 - 1 = τ by ring] using
      integrable_a_norm_sq_affineGrad_e3 1 1 hΩ (hu.of_le (m := 1) (by simp)) hcont hψ hψc hψsupp
  have hrem_pos : 0 < ∫ x, a x * w x ^ 2 * ‖affineGrad I 1 1 u ψ x‖ ^ 2 *
      Real.exp (τ * u x) ∂μ := by
    have hmono : (2 / 5 : ℝ) * ∫ x, ‖affineGrad I 1 1 u ψ x‖ ^ 2 * Real.exp (τ * u x) ∂μ ≤
        ∫ x, a x * w x ^ 2 * ‖affineGrad I 1 1 u ψ x‖ ^ 2 * Real.exp (τ * u x) ∂μ := by
      rw [← MeasureTheory.integral_const_mul]
      exact MeasureTheory.integral_mono hint_ψ1 hint_ψ2 hw2_lb
    exact lt_of_lt_of_le (mul_pos (by norm_num) hψ_grad_pos) hmono
  have hb_pos : 0 < ∫ x, b x * φ x ^ 2 * Real.exp (τ * u x) ∂μ := by
    have heq : (fun x ↦ b x * φ x ^ 2 * Real.exp (τ * u x)) =
        fun x ↦ (b x * Real.exp (τ * u x)) * φ x ^ 2 := by funext x; ring
    rw [heq]
    exact pos_integral_bump_weight hΩ (fun x ↦ b x * Real.exp (τ * u x))
      (hb.mul (Real.continuous_exp.comp (continuous_const.mul hu.continuous)).continuousOn)
      (fun x hx ↦ mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hx _)) (Real.exp_pos _))
      hφ.continuous hφc hφsupp (by dsimp [φ]; rw [witnessPhi_at_center]; exact one_ne_zero)
  have ha_pos : 0 < ∫ x, a x * ‖affineGrad I 1 1 u φ x‖ ^ 2 * Real.exp (τ * u x) ∂μ :=
    lt_of_lt_of_le hb_pos (by simpa only [show affineTau E3 1 1 + 1 - 1 = τ by ring] using h4_drop)
  refine ⟨hrem_pos, hb_pos, ha_pos, ?_, ?_⟩
  · simpa only [show affineTau E3 1 1 + 1 - 1 = τ by ring] using h4
  · simpa only [show affineTau E3 1 1 + 1 - 1 = τ by ring] using h4_drop

/-! ### Witness 2: Weight-asymmetric `lam = 1, mu = 0`, `u ≡ 1`, `V^{τ+λ-μ} ≠ V^{τ+μ-λ}` -/

/-- **Witness 2 (`thm11`, `thm11_drop_remainder`, `thm6`, `thm9_ge` with `lam ≠ mu` and
`V^{τ+λ-μ} ≠ V^{τ+μ-λ}`)**: on Euclidean $3$-space with `lam = 1, mu = 0` (`V^{τ+λ-μ} = e^5 ≠
e^3 = V^{τ+μ-λ}`), `u ≡ 1`, `ρ(x) = exp 1 * ‖x‖`, `C = 2`, `a = ρ`, and `δ(x) = 1 + ‖x‖^{-1}` on
`Ω = {x : E3 | 0 < ‖x‖}`, all hypotheses of `thm11`, `thm11_drop_remainder`, `thm6`, and `thm9_ge`
hold simultaneously, with all four integrals in `thm11` strictly positive. -/
theorem witness2_asymmetric_thm11 :
    let I := 𝓘(ℝ, E3)
    let μ := TauCeti.riemannianVolume I E3
    let u : E3 → ℝ := fun _ ↦ 1
    let ρ : E3 → ℝ := fun x ↦ Real.exp 1 * ‖x‖
    let a : E3 → ℝ := ρ
    let δ : E3 → ℝ := fun x ↦ 1 + ‖x‖ ^ (-1 : ℝ)
    let τ1 : ℝ := affineTau E3 1 0 + 1 - 0
    let τ2 : ℝ := affineTau E3 1 0 + 0 - 1
    ∃ φ : E3 → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ {x : E3 | 0 < ‖x‖} ∧
    ((τ1 ≠ τ2) ∧
      (0 < ∫ x, a x * ρ x ^ (0 - 2 : ℝ) * φ x ^ 2 * Real.exp (τ1 * u x) ∂μ ∧
       0 < ∫ x, ρ x ^ (0 - 1 : ℝ) * φ x ^ 2 *
          inner ℝ (affineGrad I 1 0 u a x) (affineGrad I 1 0 u ρ x) *
          Real.exp (τ1 * u x) ∂μ ∧
       0 < ∫ x, a x * ρ x ^ (0 : ℝ) * (‖affineGrad I 1 0 u δ x‖ ^ 2 / δ x ^ 2) * φ x ^ 2 *
          Real.exp (τ1 * u x) ∂μ ∧
       0 < ∫ x, a x * ρ x ^ (0 : ℝ) * ‖affineGrad I 1 0 u φ x‖ ^ 2 * Real.exp (τ1 * u x) ∂μ ∧
      ((2 + 0 - 1 : ℝ) / 2) ^ 2 * ∫ x, a x * ρ x ^ (0 - 2 : ℝ) * φ x ^ 2 *
            Real.exp (τ1 * u x) ∂μ +
          ((2 + 0 - 1 : ℝ) / 2) * ∫ x, ρ x ^ (0 - 1 : ℝ) * φ x ^ 2 *
            inner ℝ (affineGrad I 1 0 u a x) (affineGrad I 1 0 u ρ x) *
            Real.exp (τ1 * u x) ∂μ +
          (1 / 4 : ℝ) * ∫ x, a x * ρ x ^ (0 : ℝ) *
            (‖affineGrad I 1 0 u δ x‖ ^ 2 / δ x ^ 2) * φ x ^ 2 *
            Real.exp (τ1 * u x) ∂μ ≤
        ∫ x, a x * ρ x ^ (0 : ℝ) * ‖affineGrad I 1 0 u φ x‖ ^ 2 * Real.exp (τ1 * u x) ∂μ ∧
      ((2 + 0 - 1 : ℝ) / 2) ^ 2 * ∫ x, a x * ρ x ^ (0 - 2 : ℝ) * φ x ^ 2 *
            Real.exp (τ1 * u x) ∂μ +
          (1 / 4 : ℝ) * ∫ x, a x * ρ x ^ (0 : ℝ) *
            (‖affineGrad I 1 0 u δ x‖ ^ 2 / δ x ^ 2) * φ x ^ 2 *
            Real.exp (τ1 * u x) ∂μ ≤
        ∫ x, a x * ρ x ^ (0 : ℝ) * ‖affineGrad I 1 0 u φ x‖ ^ 2 * Real.exp (τ1 * u x) ∂μ) ∧
      (0 < ∫ x, ρ x ^ (3 / 2 - 4 : ℝ) * φ x ^ 2 * Real.exp (τ1 * u x) ∂μ ∧
      ((2 + 3 / 2 - 3 : ℝ) ^ 2 * (2 - 3 / 2 + 1) ^ 2 / 16) *
          ∫ x, ρ x ^ (3 / 2 - 4 : ℝ) * φ x ^ 2 * Real.exp (τ1 * u x) ∂μ ≤
        ∫ x, ρ x ^ (3 / 2 : ℝ) * affineLaplacian I 1 0 u φ x ^ 2 * Real.exp (τ2 * u x) ∂μ) ∧
      (0 < ∫ x, ρ x ^ (0 : ℝ) * |φ x| ^ (2 : ℝ) * Real.exp (τ1 * u x) ∂μ ∧
      ((2 + 0 + 1 : ℝ) / 2) ^ (2 : ℝ) *
          ∫ x, ρ x ^ (0 : ℝ) * |φ x| ^ (2 : ℝ) * Real.exp (τ1 * u x) ∂μ ≤
        ∫ x, ρ x ^ (0 + 2 : ℝ) *
          |inner ℝ (affineGrad I 1 0 u ρ x) (affineGrad I 1 0 u φ x)| ^ (2 : ℝ) *
          Real.exp (τ1 * u x) ∂μ)) := by
  intro I μ u ρ a δ τ1 τ2
  refine ⟨witnessPhi, witnessPhi_contMDiff, witnessPhi_cs, witnessPhi_tsupport_omega3, ?_⟩
  let φ : E3 → ℝ := witnessPhi
  have hτ : τ1 ≠ τ2 := by dsimp [τ1, τ2]; linarith
  obtain ⟨hu, hρ, _, hρpos, hgrad1, _, _, hΔ⟩ := rho_scale_witness 1 0 1
  have hρ_eq : (fun x : E3 ↦ Real.exp ((1 - 0) * 1) * ‖x‖) = ρ := by ext x; simp [ρ]
  rw [hρ_eq] at hρ hρpos hgrad1 hΔ
  let Ω : Set E3 := {x : E3 | 0 < ‖x‖}
  have hΩ : IsOpen Ω := isOpen_omega3
  have ha : ContMDiffOn I 𝓘(ℝ) 1 a Ω := hρ.of_le (m := 1) (by simp)
  have ha0 : ∀ x ∈ Ω, 0 ≤ a x := fun x hx ↦ (hρpos x hx).le
  have hgrad_a : ∀ x ∈ Ω, 0 ≤ inner ℝ (affineGrad I 1 0 u a x) (affineGrad I 1 0 u ρ x) :=
    fun x hx ↦ by dsimp [a]; rw [real_inner_self_eq_norm_sq]; exact sq_nonneg _
  have hδ2 : ContMDiffOn I 𝓘(ℝ) 2 δ Ω := contMDiffOn_const.add
    (contMDiffOn_rpow_of_ne (-1) (contMDiffOn_norm_omega3.of_le (m := 2) (by simp))
      fun _ hx ↦ hx.ne')
  have hδ1 : ContMDiffOn I 𝓘(ℝ) 1 δ Ω := hδ2.of_le one_le_two
  have hδpos : ∀ x ∈ Ω, 0 < δ x := fun x hx ↦ add_pos one_pos (Real.rpow_pos_of_pos hx _)
  have hδ_ineq : IsWeakNegAffineDivWeightedGradGe I 1 0 u
      (fun x ↦ a x * ρ x ^ (1 - 2 : ℝ)) δ 0 Ω := by
    have ha'_cd : ContMDiffOn I 𝓘(ℝ) 1 (fun x ↦ a x * ρ x ^ (1 - 2 : ℝ)) Ω :=
      ha.mul (contMDiffOn_rpow_of_ne (1 - 2 : ℝ) (hρ.of_le (m := 1) (by simp))
        fun x hx ↦ (hρpos x hx).ne')
    refine isWeakNegAffineDivWeightedGradGe_of_ge 1 0 hΩ (hu.of_le (m := 1) (by simp)) ha'_cd hδ2
      continuousOn_const ?_
    intro x hx
    have hx0 : x ≠ 0 := norm_pos_iff.mp hx
    have ha'_eq : ∀ y ∈ Ω, a y * ρ y ^ (1 - 2 : ℝ) = 1 := fun y hy ↦ by
      dsimp only [a]
      rw [show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one,
        mul_inv_cancel₀ (hρpos y hy).ne']
    have ha'_ev : (fun y ↦ a y * ρ y ^ (1 - 2 : ℝ)) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact ha'_eq y hy
    have hmv : mvfderiv I (fun y ↦ a y * ρ y ^ (1 - 2 : ℝ)) x (affineGrad I 1 0 u δ x) = 0 := by
      change mfderiv I 𝓘(ℝ) (fun y ↦ a y * ρ y ^ (1 - 2 : ℝ)) x (affineGrad I 1 0 u δ x) = 0
      rw [ha'_ev.mfderiv_eq, mfderiv_const]
      rfl
    have hδ_diff : DifferentiableAt ℝ (gradient δ) x := by
      have hcd : ContDiffAt ℝ 2 δ x :=
        contDiffAt_const.add ((contDiffAt_norm (n := 2) ℝ hx0).rpow_const_of_ne hx.ne')
      exact (hcd.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have hΔδ : Δ δ x = 0 := by
      have hfd : fderiv ℝ δ = fderiv ℝ (fun y : E3 ↦ ‖y‖ ^ (-1 : ℝ)) :=
        funext fun y ↦ fderiv_const_add 1
      rw [TauCeti.laplacian_eq_traceL, hfd, ← TauCeti.laplacian_eq_traceL]
      have h := TauCeti.laplacian_norm_rpow_of_ne (-1 : ℝ) hx0
      rw [finrank_euclideanSpace_fin] at h
      rw [h]
      ring
    have hgu : gradient u x = 0 := by simp [u]
    have hlap0 : affineLaplacian I 1 0 u δ x = 0 := by
      rw [affineLaplacian_e3_eq 1 0 hδ_diff, hΔδ, hgu, inner_zero_left, mul_zero, add_zero,
        mul_zero]
    simp only [Pi.zero_apply, hlap0, hmv, mul_zero, add_zero, neg_zero, le_rfl]
  have hφ : ContMDiff I 𝓘(ℝ) 1 φ := witnessPhi_contMDiff.of_le (m := 1) (by simp)
  have hφ2 : ContMDiff I 𝓘(ℝ) 2 φ := witnessPhi_contMDiff.of_le (m := 2) (by simp)
  have hφc : HasCompactSupport φ := witnessPhi_cs
  have hφsupp : tsupport φ ⊆ Ω := witnessPhi_tsupport_omega3
  have hx0_ne : φ witnessCenter ≠ 0 := by dsimp [φ]; rw [witnessPhi_at_center]; exact one_ne_zero
  have hu_c : Continuous u := hu.continuous
  have hexp_c : Continuous (fun x : E3 ↦ Real.exp (τ1 * u x)) :=
    Real.continuous_exp.comp (continuous_const.mul hu_c)
  have hmain_pos : 0 < ∫ x, a x * ρ x ^ (0 - 2 : ℝ) * φ x ^ 2 * Real.exp (τ1 * u x) ∂μ := by
    have heq : (fun x ↦ a x * ρ x ^ (0 - 2 : ℝ) * φ x ^ 2 * Real.exp (τ1 * u x)) =
        fun x ↦ (a x * ρ x ^ (0 - 2 : ℝ) * Real.exp (τ1 * u x)) * φ x ^ 2 := by
      funext x; ring
    rw [heq]
    exact pos_integral_bump_weight hΩ (fun x ↦ a x * ρ x ^ (0 - 2 : ℝ) * Real.exp (τ1 * u x))
      ((ha.continuousOn.mul (contMDiffOn_rpow_of_ne (0 - 2 : ℝ) (hρ.of_le (m := 1) (by simp))
        fun x hx ↦ (hρpos x hx).ne').continuousOn).mul hexp_c.continuousOn)
      (fun x hx ↦ mul_pos (mul_pos (hρpos x hx) (Real.rpow_pos_of_pos (hρpos x hx) _))
        (Real.exp_pos _))
      hφ.continuous hφc hφsupp hx0_ne
  have hmid_pos : 0 < ∫ x, ρ x ^ (0 - 1 : ℝ) * φ x ^ 2 *
      inner ℝ (affineGrad I 1 0 u a x) (affineGrad I 1 0 u ρ x) * Real.exp (τ1 * u x) ∂μ := by
    have hcongr : ∫ x, ρ x ^ (0 - 1 : ℝ) * φ x ^ 2 *
          inner ℝ (affineGrad I 1 0 u a x) (affineGrad I 1 0 u ρ x) * Real.exp (τ1 * u x) ∂μ =
        ∫ x, (ρ x ^ (0 - 1 : ℝ) * Real.exp (τ1 * u x)) * φ x ^ 2 ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hx : x ∈ Ω
      · dsimp [a]
        rw [real_inner_self_eq_norm_sq, hgrad1 x hx, one_pow, mul_one]
        ring
      · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφsupp h)
        simp [h0]
    rw [hcongr]
    exact pos_integral_bump_weight hΩ (fun x ↦ ρ x ^ (0 - 1 : ℝ) * Real.exp (τ1 * u x))
      (((contMDiffOn_rpow_of_ne (0 - 1 : ℝ) (hρ.of_le (m := 1) (by simp))
        fun x hx ↦ (hρpos x hx).ne').continuousOn).mul hexp_c.continuousOn)
      (fun x hx ↦ mul_pos (Real.rpow_pos_of_pos (hρpos x hx) _) (Real.exp_pos _))
      hφ.continuous hφc hφsupp hx0_ne
  have hgrad_δ_norm (x : E3) (hx : x ∈ Ω) :
      ‖affineGrad I 1 0 u δ x‖ = ‖x‖ ^ (-2 : ℝ) * Real.exp (-1) := by
    have hx0 : x ≠ 0 := norm_pos_iff.mp hx
    have hfd : fderiv ℝ δ x = fderiv ℝ (fun y : E3 ↦ ‖y‖ ^ (-1 : ℝ)) x := fderiv_const_add 1
    have hgrad_eq : gradient δ x = gradient (fun y : E3 ↦ ‖y‖ ^ (-1 : ℝ)) x := by
      simp [gradient, hfd]
    have hd : HasDerivAt (fun r : ℝ ↦ r ^ (-1 : ℝ)) ((-1 : ℝ) * ‖x‖ ^ (-2 : ℝ)) ‖x‖ := by
      simpa [show (-1 : ℝ) - 1 = -2 by norm_num] using
        (hasDerivAt_id ‖x‖).rpow_const (p := (-1 : ℝ)) (Or.inl hx.ne')
    have hrad := gradient_radial_e3 (F := fun r : ℝ ↦ r ^ (-1 : ℝ)) hx0 (by rw [hd.deriv]; exact hd)
    rw [hd.deriv] at hrad
    rw [norm_affineGrad, TauCeti.Manifold.norm_mgradient_eq_norm_gradient_of_eq rfl, hgrad_eq, hrad,
      norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_one, one_mul,
      abs_of_pos (Real.rpow_pos_of_pos hx _), abs_of_pos hx, div_mul_cancel₀ _ hx.ne']
    dsimp [u]
    ring_nf
  have hδ_pos : 0 < ∫ x, a x * ρ x ^ (0 : ℝ) * (‖affineGrad I 1 0 u δ x‖ ^ 2 / δ x ^ 2) *
      φ x ^ 2 * Real.exp (τ1 * u x) ∂μ := by
    have heq : (fun x ↦ a x * ρ x ^ (0 : ℝ) * (‖affineGrad I 1 0 u δ x‖ ^ 2 / δ x ^ 2) *
          φ x ^ 2 * Real.exp (τ1 * u x)) =
        fun x ↦ (a x * (‖affineGrad I 1 0 u δ x‖ ^ 2 / δ x ^ 2) *
          Real.exp (τ1 * u x)) * φ x ^ 2 := by
      funext x; rw [Real.rpow_zero]; ring
    rw [heq]
    refine pos_integral_bump_weight hΩ
      (fun x ↦ a x * (‖affineGrad I 1 0 u δ x‖ ^ 2 / δ x ^ 2) * Real.exp (τ1 * u x))
      ?_ ?_ hφ.continuous hφc hφsupp hx0_ne
    · have hgδ := continuousOn_affineGrad 1 0 hΩ (hu.of_le (m := 1) (by simp)).contMDiffOn hδ1
      have hnorm : ContinuousOn (fun x ↦ ‖affineGrad I 1 0 u δ x‖ ^ 2) Ω :=
        (hgδ.inner_bundle hgδ).congr fun x _ ↦ (real_inner_self_eq_norm_sq _).symm
      exact (ha.continuousOn.mul
        (hnorm.div (hδ1.continuousOn.pow 2) fun x hx ↦ pow_ne_zero 2 (hδpos x hx).ne')).mul
        hexp_c.continuousOn
    · intro x hx
      have hgn : 0 < ‖affineGrad I 1 0 u δ x‖ := by
        rw [hgrad_δ_norm x hx]
        exact mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _)
      exact mul_pos (mul_pos (hρpos x hx)
        (div_pos (sq_pos_of_pos hgn) (sq_pos_of_pos (hδpos x hx)))) (Real.exp_pos _)
  have h11 := thm11 1 0 0 2 hΩ (by norm_num) (hu.of_le (m := 1) (by simp)) ha ha0 hδ1 hδpos
    (hρ.of_le (m := 1) (by simp)) hρpos hgrad1 hΔ hδ_ineq hφ hφc hφsupp
  have h11_drop := thm11_drop_remainder 1 0 0 2 hΩ (by norm_num) (hu.of_le (m := 1) (by simp))
    ha ha0 hgrad_a hδ1 hδpos (hρ.of_le (m := 1) (by simp)) hρpos hgrad1 hΔ hδ_ineq hφ hφc hφsupp
  have hrhs11_pos : 0 < ∫ x, a x * ρ x ^ (0 : ℝ) * ‖affineGrad I 1 0 u φ x‖ ^ 2 *
      Real.exp (τ1 * u x) ∂μ :=
    lt_of_lt_of_le (add_pos (mul_pos (by norm_num : (0 : ℝ) < ((2 + 0 - 1 : ℝ) / 2) ^ 2) hmain_pos)
      (mul_pos (by norm_num : (0 : ℝ) < 1 / 4) hδ_pos)) h11_drop
  have h6 := thm6 1 0 (3 / 2) 2 hΩ one_lt_two (by norm_num) (by norm_num)
    (hu.of_le (m := 1) (by simp)) (hρ.of_le (m := 1) (by simp)) hρpos hgrad1 hΔ hφ2 hφc hφsupp
  have h6_pos : 0 < ∫ x, ρ x ^ (3 / 2 - 4 : ℝ) * φ x ^ 2 * Real.exp (τ1 * u x) ∂μ := by
    have heq : (fun x ↦ ρ x ^ (3 / 2 - 4 : ℝ) * φ x ^ 2 * Real.exp (τ1 * u x)) =
        fun x ↦ (ρ x ^ (3 / 2 - 4 : ℝ) * Real.exp (τ1 * u x)) * φ x ^ 2 := by funext x; ring
    rw [heq]
    exact pos_integral_bump_weight hΩ (fun x ↦ ρ x ^ (3 / 2 - 4 : ℝ) * Real.exp (τ1 * u x))
      (((contMDiffOn_rpow_of_ne (3 / 2 - 4 : ℝ) (hρ.of_le (m := 1) (by simp))
        fun x hx ↦ (hρpos x hx).ne').continuousOn).mul hexp_c.continuousOn)
      (fun x hx ↦ mul_pos (Real.rpow_pos_of_pos (hρpos x hx) _) (Real.exp_pos _))
      hφ.continuous hφc hφsupp hx0_ne
  have h9 := thm9_ge 1 0 0 2 2 hΩ one_lt_two (by norm_num) (hu.of_le (m := 1) (by simp))
    (hρ.of_le (m := 1) (by simp)) hρpos hgrad1 hΔ hφ hφc hφsupp
  have h9_pos : 0 < ∫ x, ρ x ^ (0 : ℝ) * |φ x| ^ (2 : ℝ) * Real.exp (τ1 * u x) ∂μ := by
    have heq : (fun x ↦ ρ x ^ (0 : ℝ) * |φ x| ^ (2 : ℝ) * Real.exp (τ1 * u x)) =
        fun x ↦ Real.exp (τ1 * u x) * φ x ^ 2 := by
      funext x; rw [Real.rpow_zero, Real.rpow_two, sq_abs]; ring
    rw [heq]
    exact pos_integral_bump_weight hΩ (fun x ↦ Real.exp (τ1 * u x))
      hexp_c.continuousOn (fun _ _ ↦ Real.exp_pos _) hφ.continuous hφc hφsupp hx0_ne
  exact ⟨hτ, ⟨hmain_pos, hmid_pos, hδ_pos, hrhs11_pos, h11, h11_drop⟩,
    ⟨h6_pos, h6⟩, ⟨h9_pos, h9⟩⟩

/-! ### Witness 3: Subharmonic half-space `C = 1/2 > 0`, `lam = 1, mu = 0`, `u ≡ 1` -/

/-- **Witness 3 (`thm1_le`, `thm2_le`, `thm7_le`, `thm9_le` in the subharmonic weight case)**:
on Euclidean $3$-space half-space `Ω = {x : E3 | 0 < x 0}` with `lam = 1, mu = 0`, `u ≡ 1`,
`ρ(x) = exp 1 * x 0`, and `C = 1/2 > 0`, `|∇^D ρ| = 1` and `Δ^D ρ = 0 ≤ (C/ρ) V^{λ-μ}` hold on
`Ω`, and all four subharmonic theorem families (`thm1_le`, `thm2_le`, `thm7_le`, `thm9_le`) are
simultaneously satisfied with strictly positive integrals. -/
theorem witness3_subharmonic_halfspace :
    let I := 𝓘(ℝ, E3)
    let μ := TauCeti.riemannianVolume I E3
    let u : E3 → ℝ := fun _ ↦ 1
    let ρ : E3 → ℝ := fun x ↦ Real.exp 1 * x 0
    let τ1 : ℝ := affineTau E3 1 0 + 1 - 0
    let τ2 : ℝ := affineTau E3 1 0 + 0 - 1
    ∃ φ : E3 → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ {x : E3 | 0 < x 0} ∧
    ((0 < ∫ x, ρ x ^ (0 - 2 : ℝ) * φ x ^ 2 * Real.exp (τ1 * u x) ∂μ ∧
      ((1 - 0 - 1 / 2 : ℝ) / 2) ^ 2 * ∫ x, ρ x ^ (0 - 2 : ℝ) * φ x ^ 2 *
          Real.exp (τ1 * u x) ∂μ ≤
        ∫ x, ρ x ^ (0 : ℝ) * ‖affineGrad I 1 0 u φ x‖ ^ 2 * Real.exp (τ1 * u x) ∂μ ∧
      0 < ∫ x, ρ x ^ (0 : ℝ) * ‖affineGrad I 1 0 u φ x‖ ^ 2 * Real.exp (τ1 * u x) ∂μ) ∧
    (0 < ∫ x, |φ x| ^ (3 : ℝ) / ρ x ^ (2 : ℝ) * Real.exp (τ1 * u x) ∂μ ∧
      ∫ x, |φ x| ^ (3 : ℝ) / ρ x ^ (2 : ℝ) * Real.exp (τ1 * u x) ∂μ ≤
        ((3 : ℝ) / (2 - 1 / 2 - 1)) ^ (2 : ℝ) *
          (∫ x, ‖affineGrad I 1 0 u φ x‖ ^ (3 : ℝ) * Real.exp (τ1 * u x) ∂μ) ^ ((2 : ℝ) / 3) *
          (∫ x, |φ x| ^ (3 : ℝ) * Real.exp (τ1 * u x) ∂μ) ^ (((3 : ℝ) - 2) / 3) ∧
      0 < ∫ x, ‖affineGrad I 1 0 u φ x‖ ^ (3 : ℝ) * Real.exp (τ1 * u x) ∂μ ∧
      0 < ∫ x, |φ x| ^ (3 : ℝ) * Real.exp (τ1 * u x) ∂μ) ∧
    (0 < ∫ x, ρ x ^ (9 / 4 - 2 : ℝ) * ‖affineGrad I 1 0 u φ x‖ ^ 2 *
          Real.exp (τ1 * u x) ∂μ ∧
      2 * (9 / 4 - 2 : ℝ) * (3 - 9 / 4 - 1 / 2) *
          ∫ x, ρ x ^ (9 / 4 - 2 : ℝ) * ‖affineGrad I 1 0 u φ x‖ ^ 2 *
            Real.exp (τ1 * u x) ∂μ ≤
        ∫ x, ρ x ^ (9 / 4 : ℝ) * affineLaplacian I 1 0 u φ x ^ 2 * Real.exp (τ2 * u x) ∂μ ∧
      0 < ∫ x, ρ x ^ (9 / 4 : ℝ) * affineLaplacian I 1 0 u φ x ^ 2 *
          Real.exp (τ2 * u x) ∂μ) ∧
    (0 < ∫ x, ρ x ^ (-3 : ℝ) * |φ x| ^ (2 : ℝ) * Real.exp (τ1 * u x) ∂μ ∧
      (|(1 / 2 : ℝ) + (-3) + 1| / 2) ^ (2 : ℝ) *
          ∫ x, ρ x ^ (-3 : ℝ) * |φ x| ^ (2 : ℝ) * Real.exp (τ1 * u x) ∂μ ≤
        ∫ x, ρ x ^ (-3 + 2 : ℝ) *
          |inner ℝ (affineGrad I 1 0 u ρ x) (affineGrad I 1 0 u φ x)| ^ (2 : ℝ) *
          Real.exp (τ1 * u x) ∂μ ∧
      0 < ∫ x, ρ x ^ (-3 + 2 : ℝ) *
          |inner ℝ (affineGrad I 1 0 u ρ x) (affineGrad I 1 0 u φ x)| ^ (2 : ℝ) *
          Real.exp (τ1 * u x) ∂μ)) := by
  intro I μ u ρ τ1 τ2
  refine ⟨witnessPhi, witnessPhi_contMDiff, witnessPhi_cs, witnessPhi_tsupport_halfspace, ?_⟩
  let φ : E3 → ℝ := witnessPhi
  let Ω : Set E3 := {x : E3 | 0 < x 0}
  have hproj : Continuous (fun x : E3 ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : E3 →L[ℝ] ℝ).continuous
  have hΩ : IsOpen Ω := isOpen_lt continuous_const hproj
  have hu : ContMDiff I 𝓘(ℝ) 1 u := contMDiff_const
  have hρ_cd : ContDiff ℝ ∞ ρ :=
    (Real.exp 1 • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : E3 →L[ℝ] ℝ)).contDiff
  have hρ2 : ContMDiffOn I 𝓘(ℝ) 2 ρ Ω :=
    (contMDiff_iff_contDiff.mpr hρ_cd).contMDiffOn.of_le (m := 2) (by simp)
  have hρ1 : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω := hρ2.of_le one_le_two
  have hρpos : ∀ x ∈ Ω, 0 < ρ x := fun x hx ↦ mul_pos (Real.exp_pos 1) hx
  have hgrad1 : ∀ x ∈ Ω, ‖affineGrad I 1 0 u ρ x‖ = 1 := fun x _ ↦ by
    have hg : gradient ρ x = Real.exp 1 • witnessE0 := by
      rw [show ρ = Real.exp 1 • fun y : E3 ↦ y 0 from rfl,
        TauCeti.gradient_const_smul (Real.exp 1), starRingEnd_apply, star_trivial,
        gradient_coord0_witness]
    rw [norm_affineGrad, TauCeti.Manifold.norm_mgradient_eq_norm_gradient_of_eq rfl, hg,
      norm_smul, Real.norm_of_nonneg (Real.exp_pos 1).le, norm_witnessE0, mul_one, mul_one,
      show (0 : ℝ) - 1 = -1 by norm_num, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos 1).ne']
  have hΔ : IsWeakAffineLaplacianLe I 1 0 u ρ
      (fun x ↦ (1 / 2 : ℝ) / ρ x * Real.exp ((1 - 0) * u x)) Ω := by
    refine isWeakAffineLaplacianLe_of_le 1 0 hΩ hu hρ2 ?_ ?_
    · exact (continuousOn_const.div hρ1.continuousOn fun x hx ↦ (hρpos x hx).ne').mul
        (Real.continuous_exp.comp (continuous_const.mul hu.continuous)).continuousOn
    · intro x hx
      have hρdiff : DifferentiableAt ℝ (gradient ρ) x :=
        ((hρ_cd.of_le (by simp)).contDiffAt.gradient_right (m := 1) le_rfl).differentiableAt
          one_ne_zero
      have hproj_cd : ContDiffAt ℝ 2 (fun y : E3 ↦ y 0) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff.contDiffAt
      have hΔρ : Δ ρ x = 0 := by
        rw [show ρ = Real.exp 1 • fun y : E3 ↦ y 0 from rfl,
          InnerProductSpace.laplacian_smul (Real.exp 1) hproj_cd,
          laplacian_coord0_witness, smul_zero]
      have hgu : gradient u x = 0 := by simp [u]
      rw [affineLaplacian_e3_eq 1 0 hρdiff, hΔρ, hgu, inner_zero_left, mul_zero, add_zero,
        mul_zero]
      exact mul_nonneg (div_nonneg (by norm_num) (hρpos x hx).le) (Real.exp_pos _).le
  have hφ : ContMDiff I 𝓘(ℝ) 1 φ := witnessPhi_contMDiff.of_le (m := 1) (by simp)
  have hφ2 : ContMDiff I 𝓘(ℝ) 2 φ := witnessPhi_contMDiff.of_le (m := 2) (by simp)
  have hφc : HasCompactSupport φ := witnessPhi_cs
  have hφsupp : tsupport φ ⊆ Ω := witnessPhi_tsupport_halfspace
  have hx0_ne : φ witnessCenter ≠ 0 := by dsimp [φ]; rw [witnessPhi_at_center]; exact one_ne_zero
  have hexp_c : Continuous (fun x : E3 ↦ Real.exp (τ1 * u x)) :=
    Real.continuous_exp.comp (continuous_const.mul hu.continuous)
  have hwpos : ∀ s : ℝ, 0 < ∫ x, ρ x ^ s * φ x ^ 2 * Real.exp (τ1 * u x) ∂μ := fun s ↦ by
    have heq : (fun x ↦ ρ x ^ s * φ x ^ 2 * Real.exp (τ1 * u x)) =
        fun x ↦ (ρ x ^ s * Real.exp (τ1 * u x)) * φ x ^ 2 := by funext x; ring
    rw [heq]
    exact pos_integral_bump_weight hΩ (fun x ↦ ρ x ^ s * Real.exp (τ1 * u x))
      (((contMDiffOn_rpow_of_ne s hρ1 fun x hx ↦ (hρpos x hx).ne').continuousOn).mul
        hexp_c.continuousOn)
      (fun x hx ↦ mul_pos (Real.rpow_pos_of_pos (hρpos x hx) _) (Real.exp_pos _))
      hφ.continuous hφc hφsupp hx0_ne
  have h1 := thm1_le 1 0 0 (1 / 2) hΩ hu hρ1 hρpos hgrad1 hΔ (by norm_num) hφ hφc hφsupp
  have h1_lhs_pos := hwpos (0 - 2)
  have h1_rhs_pos :
      0 < ∫ x, ρ x ^ (0 : ℝ) * ‖affineGrad I 1 0 u φ x‖ ^ 2 * Real.exp (τ1 * u x) ∂μ :=
    lt_of_lt_of_le (mul_pos (by norm_num : (0 : ℝ) < ((1 - 0 - 1 / 2 : ℝ) / 2) ^ 2) h1_lhs_pos) h1
  have h2 := thm2_le 1 0 3 2 (1 / 2) hΩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hu hρ1 hρpos hgrad1 hΔ hφ hφc hφsupp
  have h2_lhs_pos : 0 < ∫ x, |φ x| ^ (3 : ℝ) / ρ x ^ (2 : ℝ) * Real.exp (τ1 * u x) ∂μ := by
    have heq : (fun x ↦ |φ x| ^ (3 : ℝ) / ρ x ^ (2 : ℝ) * Real.exp (τ1 * u x)) =
        fun x ↦ ((ρ x ^ (2 : ℝ))⁻¹ * Real.exp (τ1 * u x)) * |φ x| ^ (3 : ℝ) := by
      funext x; ring
    rw [heq]
    refine pos_integral_bump_weight_rpow hΩ (fun x ↦ (ρ x ^ (2 : ℝ))⁻¹ * Real.exp (τ1 * u x)) ?_
      (fun x hx ↦ mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos (hρpos x hx) _)) (Real.exp_pos _))
      hφ.continuous hφc hφsupp hx0_ne (by norm_num)
    exact ((contMDiffOn_rpow_of_ne 2 hρ1 fun x hx ↦ (hρpos x hx).ne').continuousOn.inv₀
      fun x hx ↦ (Real.rpow_pos_of_pos (hρpos x hx) _).ne').mul hexp_c.continuousOn
  have h2_l3_pos : 0 < ∫ x, |φ x| ^ (3 : ℝ) * Real.exp (τ1 * u x) ∂μ := by
    have heq : (fun x ↦ |φ x| ^ (3 : ℝ) * Real.exp (τ1 * u x)) =
        fun x ↦ Real.exp (τ1 * u x) * |φ x| ^ (3 : ℝ) := by funext x; ring
    rw [heq]
    exact pos_integral_bump_weight_rpow hΩ (fun x ↦ Real.exp (τ1 * u x))
      hexp_c.continuousOn (fun _ _ ↦ Real.exp_pos _) hφ.continuous hφc hφsupp hx0_ne (by norm_num)
  have h2_grad_pos : 0 < ∫ x, ‖affineGrad I 1 0 u φ x‖ ^ (3 : ℝ) * Real.exp (τ1 * u x) ∂μ := by
    have hprod_pos : 0 < (∫ x, ‖affineGrad I 1 0 u φ x‖ ^ (3 : ℝ) * Real.exp (τ1 * u x) ∂μ) ^
        ((2 : ℝ) / 3) := by
      have hc0 : 0 < ((3 : ℝ) / (2 - 1 / 2 - 1)) ^ (2 : ℝ) := by positivity
      have hl3 : 0 < (∫ x, |φ x| ^ (3 : ℝ) * Real.exp (τ1 * u x) ∂μ) ^ (((3 : ℝ) - 2) / 3) :=
        Real.rpow_pos_of_pos h2_l3_pos _
      have hmul : 0 < ((3 : ℝ) / (2 - 1 / 2 - 1)) ^ (2 : ℝ) *
          (∫ x, ‖affineGrad I 1 0 u φ x‖ ^ (3 : ℝ) * Real.exp (τ1 * u x) ∂μ) ^ ((2 : ℝ) / 3) *
          (∫ x, |φ x| ^ (3 : ℝ) * Real.exp (τ1 * u x) ∂μ) ^ (((3 : ℝ) - 2) / 3) :=
        lt_of_lt_of_le h2_lhs_pos h2
      exact pos_of_mul_pos_right (pos_of_mul_pos_left hmul hl3.le) hc0.le
    by_contra hle
    rw [not_lt] at hle
    have hnn : 0 ≤ ∫ x, ‖affineGrad I 1 0 u φ x‖ ^ (3 : ℝ) * Real.exp (τ1 * u x) ∂μ :=
      MeasureTheory.integral_nonneg fun _ ↦
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le
    have hzero : ∫ x, ‖affineGrad I 1 0 u φ x‖ ^ (3 : ℝ) * Real.exp (τ1 * u x) ∂μ = 0 :=
      le_antisymm hle hnn
    rw [hzero, Real.zero_rpow (by norm_num)] at hprod_pos
    exact lt_irrefl 0 hprod_pos
  have h1_aux := thm1_le 1 0 (9 / 4 - 2) (1 / 2) hΩ hu hρ1 hρpos hgrad1 hΔ (by norm_num)
    hφ hφc hφsupp
  have h7 := thm7_le 1 0 (9 / 4) (1 / 2) hΩ (by norm_num) (by norm_num) hu hρ1 hρpos hgrad1 hΔ
    hφ2 hφc hφsupp
  have h7_lhs_pos :
      0 < ∫ x, ρ x ^ (9 / 4 - 2 : ℝ) * ‖affineGrad I 1 0 u φ x‖ ^ 2 * Real.exp (τ1 * u x) ∂μ :=
    lt_of_lt_of_le (mul_pos (by norm_num) (hwpos (9 / 4 - 2 - 2))) h1_aux
  have h7_rhs_pos :
      0 < ∫ x, ρ x ^ (9 / 4 : ℝ) * affineLaplacian I 1 0 u φ x ^ 2 * Real.exp (τ2 * u x) ∂μ :=
    lt_of_lt_of_le (mul_pos (by norm_num) h7_lhs_pos) h7
  have h9 := thm9_le 1 0 (-3) 2 (1 / 2) hΩ one_lt_two (by norm_num) hu hρ1 hρpos hgrad1 hΔ
    hφ hφc hφsupp
  have h9_lhs_pos : 0 < ∫ x, ρ x ^ (-3 : ℝ) * |φ x| ^ (2 : ℝ) * Real.exp (τ1 * u x) ∂μ := by
    have heq : (fun x ↦ ρ x ^ (-3 : ℝ) * |φ x| ^ (2 : ℝ) * Real.exp (τ1 * u x)) =
        fun x ↦ ρ x ^ (-3 : ℝ) * φ x ^ 2 * Real.exp (τ1 * u x) := by
      funext x; rw [Real.rpow_two, sq_abs]
    rw [heq]
    exact hwpos (-3)
  have h9_rhs_pos : 0 < ∫ x, ρ x ^ (-3 + 2 : ℝ) *
      |inner ℝ (affineGrad I 1 0 u ρ x) (affineGrad I 1 0 u φ x)| ^ (2 : ℝ) *
      Real.exp (τ1 * u x) ∂μ :=
    lt_of_lt_of_le (mul_pos (by norm_num) h9_lhs_pos) h9
  exact ⟨⟨h1_lhs_pos, h1, h1_rhs_pos⟩, ⟨h2_lhs_pos, h2, h2_grad_pos, h2_l3_pos⟩,
    ⟨h7_lhs_pos, h7, h7_rhs_pos⟩, ⟨h9_lhs_pos, h9, h9_rhs_pos⟩⟩

/-- **Witness 1 (`affineRicci` / `affineConnection_ricciTensor_eq_affineRicci`)**: on `E3` with
non-Levi-Civita parameters `lam = 1, mu = 1` and smooth non-constant potential `u(x) = ‖x‖^2`,
`affineConnection_ricciTensor_eq_affineRicci` applies directly with zero extra classes. -/
theorem witness1_affineRicci_eq_ricciTensor :
    let u : E3 → ℝ := fun x ↦ ‖x‖ ^ 2
    let hu : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ u := witness1_superharmonic_nonconst_potential.2.1
    ∀ (x : E3) (v w : TangentSpace 𝓘(ℝ, E3) x),
      @CovariantDerivative.ricciTensor E3 _ _ _ E3 _ 𝓘(ℝ, E3) E3 _ _ _ _
        (affineConnection 𝓘(ℝ, E3) E3 1 1 u)
        (contMDiffCovariantDerivative_affineConnection 1 1 hu) x v w =
        affineRicci 𝓘(ℝ, E3) E3 1 1 u x v w := by
  intro u hu x v w
  exact affineConnection_ricciTensor_eq_affineRicci 𝓘(ℝ, E3) E3 1 1 hu x v w

end Papers.arxiv_2402_01101

end
