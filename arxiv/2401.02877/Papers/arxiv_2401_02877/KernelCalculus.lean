module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Global Integration by Parts, Radial Cutoffs, and 3D Kernel Calculus

This module develops the calculus and integral-kernel infrastructure on three-dimensional
velocity space `EuclideanSpace ℝ (Fin 3)` underlying the Fisher-information bounds for
Landau and Landau-Fermi-Dirac entropy dissipation:

1. **Global `L¹` integration by parts on `ℝ³`**: coordinate gradient vanishing, scalar
   integration by parts, and divergence-against-test-function integration by parts under
   global `C¹` and `L¹` hypotheses without compact support.
2. **Smooth radial cutoffs and angular moment identities**: a `C^∞` radial cutoff
   `radialCutoff R` equal to `1` on `Metric.closedBall 0 R` and `0` outside
   `Metric.ball 0 (2 * R)`, uniform gradient decay estimates, dominated-convergence
   recovery of `L¹` integrals, and the exact radial-cutoff angular integration-by-parts
   identity whose radial gradient contributions cancel pointwise.
3. **Weakly singular 3D convolution kernel bounds**: exact unit-ball measure in `ℝ³`,
   local `L¹` and `L²` bounds for `w ↦ ‖v - w‖ ^ (-γ)` with `γ ∈ [0, 1]`, and the master
   `L¹ ∩ L²` convolution estimate splitting at unit relative velocity.
4. **3D Japanese-bracket integrals**: exact evaluation of `∫ (1 + ‖v‖ ^ 2) ^ (-2)` and
   `∫ (1 + ‖v‖ ^ 2) ^ (-6)` over `ℝ³`, together with a quartic-to-Japanese-weight
   comparison inequality.

## Main declarations

* `Papers.arxiv_2401_02877.integral_coord_grad_eq_zero`: the integral over `ℝ³` of an integrable
  coordinate partial derivative of an integrable `C¹` function vanishes.
* `Papers.arxiv_2401_02877.integral_mul_coord_grad_eq_neg`: global `L¹` coordinate integration by
  parts on `ℝ³`.
* `Papers.arxiv_2401_02877.integral_sum_fderiv_mul_eq_neg_inner_grad`: global `L¹` divergence
  integration by parts on `ℝ³`.
* `Papers.arxiv_2401_02877.radialCutoff`, `Papers.arxiv_2401_02877.radialCutoff_def`,
  `Papers.arxiv_2401_02877.radialCutoff_zero_left`: smooth radial cutoff on `ℝ³` transitioning
  between radii `R` and `2 * R`.
* `Papers.arxiv_2401_02877.contDiff_radialCutoff`,
  `Papers.arxiv_2401_02877.radialCutoff_nonneg`,
  `Papers.arxiv_2401_02877.radialCutoff_le_one`,
  `Papers.arxiv_2401_02877.radialCutoff_eq_one_of_norm_le`,
  `Papers.arxiv_2401_02877.radialCutoff_eq_zero_of_le_norm`,
  `Papers.arxiv_2401_02877.hasCompactSupport_radialCutoff`: smoothness, range, plateau, and
  compact-support properties of `radialCutoff`.
* `Papers.arxiv_2401_02877.exists_grad_radialCutoff_eq_smul`,
  `Papers.arxiv_2401_02877.exists_norm_grad_radialCutoff_le`: radial collinearity and uniform
  scale-invariant decay bounds for `∇ (radialCutoff R)`.
* `Papers.arxiv_2401_02877.integral_radialCutoff_angular_grad`: exact angular integration-by-parts
  identity against `radialCutoff R` without higher-moment hypotheses.
* `Papers.arxiv_2401_02877.tendsto_integral_radialCutoff_mul`: dominated-convergence recovery of
  `∫ v, h v` from `∫ v, radialCutoff R v * h v` as `R → ∞`.
* `Papers.arxiv_2401_02877.volume_real_unitBall_fin3`: exact real Lebesgue volume `4 / 3 * π` of
  the unit ball in `ℝ³`.
* `Papers.arxiv_2401_02877.integrableOn_norm_sub_rpow_neg_two_mul_unitBall`,
  `Papers.arxiv_2401_02877.setIntegral_norm_sub_rpow_neg_two_mul_unitBall_le`,
  `Papers.arxiv_2401_02877.integrableOn_norm_rpow_neg_unitBall`,
  `Papers.arxiv_2401_02877.setIntegral_norm_rpow_neg_unitBall_le`: unit-ball integrability and
  uniform `4 * π` and `2 * π` bounds for 3D Riesz kernels with `γ ∈ [0, 1]`.
* `Papers.arxiv_2401_02877.integrable_mul_norm_sub_rpow_neg`,
  `Papers.arxiv_2401_02877.integral_mul_norm_sub_rpow_neg_le`: global integrability and
  `(∫ g) + 2 * √π * ‖g‖_{L²}` bound for `w ↦ g w * ‖v - w‖ ^ (-γ)`.
* `Papers.arxiv_2401_02877.integrable_one_add_norm_sq_rpow_neg_two`,
  `Papers.arxiv_2401_02877.integral_one_add_norm_sq_rpow_neg_two`,
  `Papers.arxiv_2401_02877.integrable_one_add_norm_sq_rpow_neg_six`,
  `Papers.arxiv_2401_02877.integral_one_add_norm_sq_rpow_neg_six`,
  `Papers.arxiv_2401_02877.norm_pow_four_le_quarter_japanese_six`: exact 3D Japanese-bracket
  integrals and quartic weight comparison.

## Source correspondence

* Section 1 (Remark 1) and Sections 2 and 4 (`\label{aa2}`,
  and angular moment identities) of L. Desvillettes, `arXiv:2401.02877`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped Gradient InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2401_02877

/-! ### 1. Global `L¹` Integration by Parts on `ℝ³` -/

private abbrev coordCLM (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 3 ↦ ℝ) i

private lemma grad_coord_eq_fderiv_single {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    ∇ g v i = fderiv ℝ g v (EuclideanSpace.single i 1) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right]
  simp

private def coordSplitEquiv (i : Fin 3) :
    ℝ × (Fin 2 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) i).symm.trans
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))

private lemma measurePreserving_coordSplitEquiv (i : Fin 3) :
    MeasurePreserving (coordSplitEquiv i) (volume.prod volume) volume := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) i).symm
      (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) i).symm
  have h2 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 3)
  exact h2.comp h1

private lemma coordSplitEquiv_eq_add_smul (i : Fin 3) (t : ℝ) (y : Fin 2 → ℝ) :
    coordSplitEquiv i (t, y) =
      coordSplitEquiv i (0, y) + t • EuclideanSpace.single i (1 : ℝ) := by
  ext k
  simp only [coordSplitEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_toLp,
    MeasurableEquiv.piFinSuccAbove_symm_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply, PiLp.toLp_apply]
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
  · simp
  · have hne : i.succAbove j ≠ i := Fin.succAbove_ne i j
    simp [hne]

private lemma hasDerivAt_comp_coordSplitEquiv {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : ContDiff ℝ 1 g) (i : Fin 3) (y : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ g (coordSplitEquiv i (s, y)))
      (∇ g (coordSplitEquiv i (t, y)) i) t := by
  have hline : HasDerivAt
      (fun s : ℝ ↦ coordSplitEquiv i (0, y) + s • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) t := by
    simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add
      (coordSplitEquiv i (0, y))
  have hpt := coordSplitEquiv_eq_add_smul i t y
  have hdiff : HasFDerivAt g
      (fderiv ℝ g (coordSplitEquiv i (0, y) + t • EuclideanSpace.single i (1 : ℝ)))
      (coordSplitEquiv i (0, y) + t • EuclideanSpace.single i (1 : ℝ)) :=
    (hg.differentiable one_ne_zero _).hasFDerivAt
  have hcomp := hdiff.comp_hasDerivAt t hline
  rw [← hpt, ← grad_coord_eq_fderiv_single] at hcomp
  exact hcomp.congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ congrArg g (coordSplitEquiv_eq_add_smul i s y))

/-- If `g : ℝ³ → ℝ` is `C¹` and both `g` and its `i`-th coordinate partial derivative
`v ↦ ∇ g v i` are integrable over `ℝ³`, then `∫ v, ∇ g v i = 0`. -/
theorem integral_coord_grad_eq_zero {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : ContDiff ℝ 1 g)
    (hg_int : Integrable g volume) (i : Fin 3)
    (hdg : Integrable (fun v ↦ ∇ g v i) volume) :
    ∫ v, ∇ g v i = 0 := by
  have hmp := measurePreserving_coordSplitEquiv i
  have hemb := (coordSplitEquiv i).measurableEmbedding
  have hg_prod : Integrable (g ∘ coordSplitEquiv i) (volume.prod volume) :=
    (hmp.integrable_comp_emb hemb).mpr hg_int
  have hdg_prod : Integrable (fun x : ℝ × (Fin 2 → ℝ) ↦ ∇ g (coordSplitEquiv i x) i)
      (volume.prod volume) :=
    (hmp.integrable_comp_emb hemb).mpr hdg
  rw [← hmp.integral_comp hemb (fun v ↦ ∇ g v i),
    integral_prod_symm (fun x : ℝ × (Fin 2 → ℝ) ↦ ∇ g (coordSplitEquiv i x) i) hdg_prod]
  have hae : ∀ᵐ y : Fin 2 → ℝ ∂volume,
      ∫ t : ℝ, ∇ g (coordSplitEquiv i (t, y)) i = 0 := by
    filter_upwards [hg_prod.prod_left_ae, hdg_prod.prod_left_ae] with y hy hdy
    exact integral_eq_zero_of_hasDerivAt_of_integrable
      (hasDerivAt_comp_coordSplitEquiv hg i y) hdy hy
  rw [integral_congr_ae hae, integral_zero]

/-- Global `L¹` integration by parts for a single velocity coordinate on `ℝ³`: if `φ` and `g`
are `C¹` and `φ * g`, `(∇ φ · i) * g`, and `φ * (∇ g · i)` are all integrable, then
`∫ v, φ v * ∇ g v i = -∫ v, ∇ φ v i * g v`. -/
theorem integral_mul_coord_grad_eq_neg {φ g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hg : ContDiff ℝ 1 g) (i : Fin 3)
    (hφg : Integrable (fun v ↦ φ v * g v) volume)
    (hdφg : Integrable (fun v ↦ ∇ φ v i * g v) volume)
    (hφdg : Integrable (fun v ↦ φ v * ∇ g v i) volume) :
    ∫ v, φ v * ∇ g v i = -∫ v, ∇ φ v i * g v := by
  have hprod_grad : ∀ v : EuclideanSpace ℝ (Fin 3),
      ∇ (fun u ↦ φ u * g u) v i = φ v * ∇ g v i + ∇ φ v i * g v := by
    intro v
    rw [grad_coord_eq_fderiv_single, grad_coord_eq_fderiv_single, grad_coord_eq_fderiv_single]
    have hdφ := (hφ.differentiable one_ne_zero v).hasFDerivAt
    have hdg := (hg.differentiable one_ne_zero v).hasFDerivAt
    have hmul : HasFDerivAt (fun u ↦ φ u * g u)
        (φ v • fderiv ℝ g v + g v • fderiv ℝ φ v) v := hdφ.mul hdg
    rw [hmul.fderiv]
    simp [mul_comm (g v)]
  have hsum_int : Integrable (fun v ↦ ∇ (fun u ↦ φ u * g u) v i) volume := by
    simp_rw [hprod_grad]
    exact hφdg.add hdφg
  have hzero := integral_coord_grad_eq_zero (hφ.mul hg) hφg i hsum_int
  simp_rw [hprod_grad] at hzero
  rw [integral_add hφdg hdφg] at hzero
  linarith

/-- Global `L¹` integration by parts for the divergence of a `C¹` vector field `F : ℝ³ → ℝ³`
against a `C¹` scalar test function `φ : ℝ³ → ℝ`. -/
theorem integral_sum_fderiv_mul_eq_neg_inner_grad
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hF : ContDiff ℝ 1 F) (hφ : ContDiff ℝ 1 φ)
    (hFφ : ∀ i : Fin 3, Integrable (fun v ↦ F v i * φ v) volume)
    (hdFφ : ∀ i : Fin 3,
      Integrable (fun v ↦ fderiv ℝ (fun u ↦ F u i) v (EuclideanSpace.single i 1) * φ v) volume)
    (hFdφ : ∀ i : Fin 3, Integrable (fun v ↦ F v i * ∇ φ v i) volume) :
    ∫ v, (∑ i : Fin 3, fderiv ℝ (fun u ↦ F u i) v (EuclideanSpace.single i 1)) * φ v =
      -∫ v, ⟪F v, ∇ φ v⟫_ℝ := by
  have hFi_smooth : ∀ i : Fin 3, ContDiff ℝ 1 (fun u ↦ F u i) := fun i ↦
    (coordCLM i).contDiff.comp hF
  have hlhs : (fun v ↦
      (∑ i : Fin 3, fderiv ℝ (fun u ↦ F u i) v (EuclideanSpace.single i 1)) * φ v) =
      fun v ↦ ∑ i : Fin 3, φ v * ∇ (fun u ↦ F u i) v i := by
    ext v
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [grad_coord_eq_fderiv_single, mul_comm]
  have hrhs : (fun v ↦ ⟪F v, ∇ φ v⟫_ℝ) = fun v ↦ ∑ i : Fin 3, F v i * ∇ φ v i := by
    ext v
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  rw [hlhs, integral_finsetSum _ fun i _ ↦ ?_, hrhs, integral_finsetSum _ fun i _ ↦ hFdφ i,
    ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : Integrable (fun v ↦ φ v * F v i) volume := by
      simpa [mul_comm] using hFφ i
    have h2 : Integrable (fun v ↦ ∇ φ v i * F v i) volume := by
      simpa [mul_comm] using hFdφ i
    have h3 : Integrable (fun v ↦ φ v * ∇ (fun u ↦ F u i) v i) volume := by
      simpa [grad_coord_eq_fderiv_single, mul_comm] using hdFφ i
    rw [integral_mul_coord_grad_eq_neg hφ (hFi_smooth i) i h1 h2 h3]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    ring
  · simpa [grad_coord_eq_fderiv_single, mul_comm] using hdFφ i

/-! ### 2. Smooth Radial Cutoff `radialCutoff` and Angular Moment Integration by Parts -/

/-- Smooth radial cutoff on `EuclideanSpace ℝ (Fin 3)` equal to `1` on the closed ball of
radius `R` and `0` outside the open ball of radius `2 * R` for `0 < R`. -/
def radialCutoff (R : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.smoothTransition ((4 * R ^ 2 - ‖v‖ ^ 2) / (3 * R ^ 2))

/-- Unfolding identity for `radialCutoff`. -/
theorem radialCutoff_def (R : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    radialCutoff R v = Real.smoothTransition ((4 * R ^ 2 - ‖v‖ ^ 2) / (3 * R ^ 2)) := by
  rfl

/-- At zero cutoff radius `R = 0`, `radialCutoff 0` vanishes identically. -/
@[simp, grind =]
theorem radialCutoff_zero_left (v : EuclideanSpace ℝ (Fin 3)) :
    radialCutoff 0 v = 0 := by
  simp [radialCutoff]

/-- For every `R : ℝ` and smoothness order `n : ℕ∞`, `radialCutoff R` is `C^n` on `ℝ³`. -/
@[fun_prop]
theorem contDiff_radialCutoff {n : ℕ∞} (R : ℝ) : ContDiff ℝ n (radialCutoff R) := by
  unfold radialCutoff
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).mul contDiff_const)

/-- `radialCutoff R` is everywhere nonnegative. -/
theorem radialCutoff_nonneg (R : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ radialCutoff R v :=
  Real.smoothTransition.nonneg _

/-- `radialCutoff R` is everywhere bounded above by `1`. -/
theorem radialCutoff_le_one (R : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    radialCutoff R v ≤ 1 :=
  Real.smoothTransition.le_one _

/-- For `0 < R`, `radialCutoff R v = 1` whenever `‖v‖ ≤ R`. -/
theorem radialCutoff_eq_one_of_norm_le {R : ℝ} (hR : 0 < R)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ ≤ R) :
    radialCutoff R v = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hv2 : ‖v‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg v]) hv
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- For `0 < R`, `radialCutoff R v = 0` whenever `2 * R ≤ ‖v‖`. -/
theorem radialCutoff_eq_zero_of_le_norm {R : ℝ} (hR : 0 < R)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : 2 * R ≤ ‖v‖) :
    radialCutoff R v = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hv2 : (2 * R) ^ 2 ≤ ‖v‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg v]) hv
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

/-- For `0 < R`, `radialCutoff R` has compact support in `ℝ³`. -/
theorem hasCompactSupport_radialCutoff {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (radialCutoff R) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R)) ?_
  intro v hv
  rw [Function.mem_support] at hv
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  exact hv (radialCutoff_eq_zero_of_le_norm hR (le_of_not_ge hlt))

private lemma hasGradientAt_radialCutoff (R : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (radialCutoff R)
      ((-2 * deriv Real.smoothTransition ((4 * R ^ 2 - ‖v‖ ^ 2) / (3 * R ^ 2)) /
        (3 * R ^ 2)) • v) v := by
  rw [hasGradientAt_iff_hasFDerivAt,
    show radialCutoff R =
      (Real.smoothTransition ∘ fun s : ℝ ↦ (4 * R ^ 2 - s) / (3 * R ^ 2)) ∘
        fun u : EuclideanSpace ℝ (Fin 3) ↦ ‖u‖ ^ 2 from rfl]
  have hnsq : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ ‖u‖ ^ 2)
      (2 • innerSL ℝ v) v :=
    (hasStrictFDerivAt_norm_sq v).hasFDerivAt
  have hlin : HasDerivAt (fun s : ℝ ↦ (4 * R ^ 2 - s) / (3 * R ^ 2))
      (-1 / (3 * R ^ 2)) (‖v‖ ^ 2) :=
    ((hasDerivAt_id' (‖v‖ ^ 2)).const_sub (4 * R ^ 2)).div_const (3 * R ^ 2)
  have hst : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((4 * R ^ 2 - ‖v‖ ^ 2) / (3 * R ^ 2)))
      ((4 * R ^ 2 - ‖v‖ ^ 2) / (3 * R ^ 2)) :=
    (Real.smoothTransition.contDiff.differentiable one_ne_zero _).hasDerivAt
  have h1d := hst.comp (‖v‖ ^ 2) hlin
  have hcomp := h1d.comp_hasFDerivAt v hnsq
  refine hcomp.congr_fderiv ?_
  ext w
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply, inner_smul_left,
    innerSL_apply_apply, RCLike.conj_to_real, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  ring

private lemma grad_radialCutoff_eq (R : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ∇ (radialCutoff R) v =
      (-2 * deriv Real.smoothTransition ((4 * R ^ 2 - ‖v‖ ^ 2) / (3 * R ^ 2)) /
        (3 * R ^ 2)) • v :=
  (hasGradientAt_radialCutoff R v).gradient

/-- At every velocity `v`, the gradient `∇ (radialCutoff R) v` is a scalar multiple of `v`. -/
theorem exists_grad_radialCutoff_eq_smul (R : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ∃ c : ℝ, ∇ (radialCutoff R) v = c • v :=
  ⟨_, grad_radialCutoff_eq R v⟩

/-- Uniform scale-invariant gradient bounds for `radialCutoff`: there exists a universal
constant `C > 0` such that for all `R > 0` and `v ∈ ℝ³`, `‖∇ (radialCutoff R) v‖ ≤ C / R`
and `‖v‖ * ‖∇ (radialCutoff R) v‖ ≤ 2 * C`. -/
theorem exists_norm_grad_radialCutoff_le :
    ∃ C > 0, ∀ R > 0, ∀ v : EuclideanSpace ℝ (Fin 3),
      ‖∇ (radialCutoff R) v‖ ≤ C / R ∧ ‖v‖ * ‖∇ (radialCutoff R) v‖ ≤ 2 * C := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    Real.smoothTransition.contDiff.continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hcont.continuousOn
  let M₀ : ℝ := max M 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hderiv_le : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M₀ := by
    intro t
    rcases lt_or_ge t 0 with ht0 | ht0
    · have hzero : deriv Real.smoothTransition t = 0 := by
        have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
          filter_upwards [gt_mem_nhds ht0] with s hs
          exact Real.smoothTransition.zero_of_nonpos hs.le
        rw [hev.deriv_eq, deriv_const]
      rw [hzero, abs_zero]
      exact hM₀_pos.le
    · rcases le_or_gt t 1 with ht1 | ht1
      · have hm := hM t ⟨ht0, ht1⟩
        rw [Real.norm_eq_abs] at hm
        exact hm.trans (le_max_left M 1)
      · have hzero : deriv Real.smoothTransition t = 0 := by
          have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
            filter_upwards [lt_mem_nhds ht1] with s hs
            exact Real.smoothTransition.one_of_one_le hs.le
          rw [hev.deriv_eq, deriv_const]
        rw [hzero, abs_zero]
        exact hM₀_pos.le
  refine ⟨4 / 3 * M₀, by positivity, fun R hR v ↦ ?_⟩
  rcases le_or_gt ‖v‖ (2 * R) with hv | hv
  · have hnorm_grad : ‖∇ (radialCutoff R) v‖ ≤ (4 / 3 * M₀) / R := by
      rw [grad_radialCutoff_eq, norm_smul, Real.norm_eq_abs, abs_div, abs_mul,
        abs_of_pos (by positivity : 0 < 3 * R ^ 2)]
      have habs2 : |(-2 : ℝ)| = 2 := by norm_num
      rw [habs2]
      have hd := hderiv_le ((4 * R ^ 2 - ‖v‖ ^ 2) / (3 * R ^ 2))
      calc
        2 * |deriv Real.smoothTransition ((4 * R ^ 2 - ‖v‖ ^ 2) / (3 * R ^ 2))| /
            (3 * R ^ 2) * ‖v‖
          ≤ (2 * M₀ / (3 * R ^ 2)) * (2 * R) := by
            gcongr
        _ = (4 / 3 * M₀) / R := by
            field_simp
            ring
    refine ⟨hnorm_grad, ?_⟩
    calc
      ‖v‖ * ‖∇ (radialCutoff R) v‖ ≤ (2 * R) * ((4 / 3 * M₀) / R) := by
        gcongr
      _ = 2 * (4 / 3 * M₀) := by
        field_simp
  · have hgrad_zero : ∇ (radialCutoff R) v = 0 := by
      have hev : radialCutoff R =ᶠ[𝓝 v] fun _ ↦ (0 : ℝ) := by
        have hopen : IsOpen {u : EuclideanSpace ℝ (Fin 3) | 2 * R < ‖u‖} :=
          isOpen_lt continuous_const continuous_norm
        filter_upwards [hopen.mem_nhds hv] with u hu
        exact radialCutoff_eq_zero_of_le_norm hR (le_of_lt hu)
      rw [hev.gradient_eq, gradient_fun_const]
    rw [hgrad_zero, norm_zero, mul_zero]
    exact ⟨by positivity, by positivity⟩

private lemma grad_coord_poly {i j : Fin 3} (hij : i ≠ j) (v : EuclideanSpace ℝ (Fin 3)) :
    ∇ (fun u : EuclideanSpace ℝ (Fin 3) ↦ (u i) ^ 2 * u j) v j = (v i) ^ 2 := by
  rw [grad_coord_eq_fderiv_single,
    show (fun u : EuclideanSpace ℝ (Fin 3) ↦ (u i) ^ 2 * u j) =
      (((fun s : ℝ ↦ s ^ 2) ∘ coordCLM i) * coordCLM j) from rfl]
  have hpi := (coordCLM i).hasFDerivAt (x := v)
  have hpj := (coordCLM j).hasFDerivAt (x := v)
  have hsq := (hasDerivAt_pow 2 (v i)).comp_hasFDerivAt v hpi
  have hprod := hsq.mul hpj
  rw [hprod.fderiv]
  simp [coordCLM, hij]

/-- Exact angular integration-by-parts identity with a smooth radial cutoff: for `0 < R`,
`g` of class `C¹`, and distinct coordinates `i ≠ j`,
`∫ v, radialCutoff R v * ((v i) ^ 2 * v j * ∇ g v j - v i * (v j) ^ 2 * ∇ g v i) =
∫ v, radialCutoff R v * ((v j) ^ 2 - (v i) ^ 2) * g v`. Because `∇ (radialCutoff R) v` is
collinear with `v`, the cutoff-gradient commutator vanishes pointwise. -/
theorem integral_radialCutoff_angular_grad {R : ℝ} (hR : 0 < R)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : ContDiff ℝ 1 g) {i j : Fin 3} (hij : i ≠ j) :
    ∫ v, radialCutoff R v * ((v i) ^ 2 * v j * ∇ g v j - v i * (v j) ^ 2 * ∇ g v i) =
      ∫ v, radialCutoff R v * ((v j) ^ 2 - (v i) ^ 2) * g v := by
  let p₁ : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦ (v i) ^ 2 * v j
  let p₂ : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦ (v j) ^ 2 * v i
  let φ₁ : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦ radialCutoff R v * p₁ v
  let φ₂ : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦ radialCutoff R v * p₂ v
  have hp₁_cd : ContDiff ℝ 1 p₁ :=
    (((coordCLM i).contDiff.pow 2).mul (coordCLM j).contDiff)
  have hp₂_cd : ContDiff ℝ 1 p₂ :=
    (((coordCLM j).contDiff.pow 2).mul (coordCLM i).contDiff)
  have hφ₁_cd : ContDiff ℝ 1 φ₁ := (contDiff_radialCutoff R).mul hp₁_cd
  have hφ₂_cd : ContDiff ℝ 1 φ₂ := (contDiff_radialCutoff R).mul hp₂_cd
  have hsupp_χ : HasCompactSupport (radialCutoff R) := hasCompactSupport_radialCutoff hR
  have hsupp_φ₁ : HasCompactSupport φ₁ := hsupp_χ.mul_right
  have hsupp_φ₂ : HasCompactSupport φ₂ := hsupp_χ.mul_right
  have hg_cont : Continuous g := hg.continuous
  have hdg_cont : ∀ k : Fin 3, Continuous (fun v ↦ ∇ g v k) := fun k ↦ by
    simp_rw [grad_coord_eq_fderiv_single]
    exact (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdφ₁_cont : Continuous (fun v ↦ ∇ φ₁ v j) := by
    simp_rw [grad_coord_eq_fderiv_single]
    exact (hφ₁_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdφ₂_cont : Continuous (fun v ↦ ∇ φ₂ v i) := by
    simp_rw [grad_coord_eq_fderiv_single]
    exact (hφ₂_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdφ₁_supp : HasCompactSupport (fun v ↦ ∇ φ₁ v j) := by
    simp_rw [grad_coord_eq_fderiv_single]
    exact hsupp_φ₁.fderiv_apply ℝ (EuclideanSpace.single j 1)
  have hdφ₂_supp : HasCompactSupport (fun v ↦ ∇ φ₂ v i) := by
    simp_rw [grad_coord_eq_fderiv_single]
    exact hsupp_φ₂.fderiv_apply ℝ (EuclideanSpace.single i 1)
  have hint_φ₁dg : Integrable (fun v ↦ φ₁ v * ∇ g v j) volume :=
    (hφ₁_cd.continuous.mul (hdg_cont j)).integrable_of_hasCompactSupport hsupp_φ₁.mul_right
  have hint_φ₂dg : Integrable (fun v ↦ φ₂ v * ∇ g v i) volume :=
    (hφ₂_cd.continuous.mul (hdg_cont i)).integrable_of_hasCompactSupport hsupp_φ₂.mul_right
  have hint_dφ₁g : Integrable (fun v ↦ ∇ φ₁ v j * g v) volume :=
    (hdφ₁_cont.mul hg_cont).integrable_of_hasCompactSupport hdφ₁_supp.mul_right
  have hint_dφ₂g : Integrable (fun v ↦ ∇ φ₂ v i * g v) volume :=
    (hdφ₂_cont.mul hg_cont).integrable_of_hasCompactSupport hdφ₂_supp.mul_right
  have hint_φ₁g : Integrable (fun v ↦ φ₁ v * g v) volume :=
    (hφ₁_cd.continuous.mul hg_cont).integrable_of_hasCompactSupport hsupp_φ₁.mul_right
  have hint_φ₂g : Integrable (fun v ↦ φ₂ v * g v) volume :=
    (hφ₂_cd.continuous.mul hg_cont).integrable_of_hasCompactSupport hsupp_φ₂.mul_right
  have hsplit : (fun v ↦
      radialCutoff R v * ((v i) ^ 2 * v j * ∇ g v j - v i * (v j) ^ 2 * ∇ g v i)) =
      fun v ↦ φ₁ v * ∇ g v j - φ₂ v * ∇ g v i := by
    ext v
    dsimp [φ₁, φ₂, p₁, p₂]
    ring
  rw [hsplit, integral_sub hint_φ₁dg hint_φ₂dg,
    integral_mul_coord_grad_eq_neg hφ₁_cd hg j hint_φ₁g hint_dφ₁g hint_φ₁dg,
    integral_mul_coord_grad_eq_neg hφ₂_cd hg i hint_φ₂g hint_dφ₂g hint_φ₂dg,
    neg_sub_neg, ← integral_sub hint_dφ₂g hint_dφ₁g]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  have hdφ₁ : ∇ φ₁ v j = ∇ (radialCutoff R) v j * p₁ v + radialCutoff R v * (v i) ^ 2 := by
    rw [grad_coord_eq_fderiv_single]
    have h1 := ((contDiff_radialCutoff R).differentiable one_ne_zero v).hasFDerivAt
    have h2 := (hp₁_cd.differentiable one_ne_zero v).hasFDerivAt
    have hmul : HasFDerivAt φ₁
        (radialCutoff R v • fderiv ℝ p₁ v + p₁ v • fderiv ℝ (radialCutoff R) v) v := h1.mul h2
    rw [hmul.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [← grad_coord_eq_fderiv_single, ← grad_coord_eq_fderiv_single, grad_coord_poly hij v]
    ring
  have hdφ₂ : ∇ φ₂ v i = ∇ (radialCutoff R) v i * p₂ v + radialCutoff R v * (v j) ^ 2 := by
    rw [grad_coord_eq_fderiv_single]
    have h1 := ((contDiff_radialCutoff R).differentiable one_ne_zero v).hasFDerivAt
    have h2 := (hp₂_cd.differentiable one_ne_zero v).hasFDerivAt
    have hmul : HasFDerivAt φ₂
        (radialCutoff R v • fderiv ℝ p₂ v + p₂ v • fderiv ℝ (radialCutoff R) v) v := h1.mul h2
    rw [hmul.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [← grad_coord_eq_fderiv_single, ← grad_coord_eq_fderiv_single, grad_coord_poly hij.symm v]
    ring
  obtain ⟨c, hc⟩ := exists_grad_radialCutoff_eq_smul R v
  have hci : ∇ (radialCutoff R) v i = c * v i := by simp [hc]
  have hcj : ∇ (radialCutoff R) v j = c * v j := by simp [hc]
  dsimp only
  rw [hdφ₁, hdφ₂, hci, hcj]
  dsimp [p₁, p₂]
  ring

/-- For every integrable function `h : ℝ³ → ℝ`, the radial-cutoff integrals
`∫ v, radialCutoff R v * h v` converge to `∫ v, h v` as `R → ∞`. -/
theorem tendsto_integral_radialCutoff_mul {h : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hh : Integrable h volume) :
    Tendsto (fun R : ℝ ↦ ∫ v, radialCutoff R v * h v) atTop (𝓝 (∫ v, h v)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun v ↦ ‖h v‖) ?_ ?_ hh.norm ?_
  · exact Eventually.of_forall fun R ↦
      (((contDiff_radialCutoff (n := 1) R).continuous).aestronglyMeasurable.mul
        hh.aestronglyMeasurable)
  · refine Eventually.of_forall fun R ↦ ae_of_all _ fun v ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (radialCutoff_nonneg R v)]
    exact mul_le_of_le_one_left (norm_nonneg _) (radialCutoff_le_one R v)
  · refine ae_of_all _ fun v ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioi_mem_atTop (max ‖v‖ 0)] with R hR
    have hR_pos : 0 < R := lt_of_le_of_lt (le_max_right ‖v‖ 0) hR
    have hv_le : ‖v‖ ≤ R := le_of_lt (lt_of_le_of_lt (le_max_left ‖v‖ 0) hR)
    rw [radialCutoff_eq_one_of_norm_le hR_pos hv_le, one_mul]

/-! ### 3. 3D Weakly Singular Convolution Kernel Estimates -/

/-- The real Lebesgue volume of the open unit ball in `EuclideanSpace ℝ (Fin 3)` is
`4 / 3 * π`. -/
theorem volume_real_unitBall_fin3 :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (Metric.ball 0 1) = 4 / 3 * Real.pi := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
    one_mul, ENNReal.toReal_ofReal (by positivity)]
  ring

private lemma finrank_euclideanSpace_fin3 :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by
  simp

/-- For `γ ∈ [0, 1]` and `v ∈ ℝ³`, the squared weakly singular kernel `w ↦ ‖v - w‖ ^ (-2 * γ)`
is integrable on the unit ball `Metric.ball v 1`. -/
theorem integrableOn_norm_sub_rpow_neg_two_mul_unitBall {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (v : EuclideanSpace ℝ (Fin 3)) :
    IntegrableOn (fun w : EuclideanSpace ℝ (Fin 3) ↦ ‖v - w‖ ^ (-2 * γ)) (Metric.ball v 1)
      volume := by
  apply TauCeti.integrableOn_norm_sub_rpow_ball
  rw [finrank_euclideanSpace_fin3, Nat.cast_ofNat]
  linarith [hγ.2]

/-- For `γ ∈ [0, 1]` and `v ∈ ℝ³`, `∫ w in Metric.ball v 1, ‖v - w‖ ^ (-2 * γ) ≤ 4 * π`. -/
theorem setIntegral_norm_sub_rpow_neg_two_mul_unitBall_le {γ : ℝ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (v : EuclideanSpace ℝ (Fin 3)) :
    ∫ w in Metric.ball v 1, ‖v - w‖ ^ (-2 * γ) ≤ 4 * Real.pi := by
  have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) < -2 * γ := by
    rw [finrank_euclideanSpace_fin3, Nat.cast_ofNat]
    linarith [hγ.2]
  rw [TauCeti.integral_norm_sub_rpow_ball hs zero_le_one v, finrank_euclideanSpace_fin3,
    Nat.cast_ofNat, volume_real_unitBall_fin3, Real.one_rpow]
  have hden : (1 : ℝ) ≤ 3 + -2 * γ := by linarith [hγ.2]
  calc
    3 * (4 / 3 * Real.pi) * (1 / (3 + -2 * γ))
      = 4 * Real.pi / (3 + -2 * γ) := by ring
    _ ≤ 4 * Real.pi / 1 := by gcongr
    _ = 4 * Real.pi := div_one _

/-- For `γ ∈ [0, 1]`, the kernel `z ↦ ‖z‖ ^ (-γ)` is integrable on the unit ball in `ℝ³`. -/
theorem integrableOn_norm_rpow_neg_unitBall {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    IntegrableOn (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ (-γ))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) volume := by
  apply TauCeti.integrableOn_norm_rpow_ball
  rw [finrank_euclideanSpace_fin3, Nat.cast_ofNat]
  linarith [hγ.2]

/-- For `γ ∈ [0, 1]`, `∫ z in Metric.ball 0 1, ‖z‖ ^ (-γ) ≤ 2 * π` on `ℝ³`. -/
theorem setIntegral_norm_rpow_neg_unitBall_le {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, ‖z‖ ^ (-γ) ≤ 2 * Real.pi := by
  have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) < -γ := by
    rw [finrank_euclideanSpace_fin3, Nat.cast_ofNat]
    linarith [hγ.2]
  rw [TauCeti.integral_norm_rpow_ball hs zero_le_one, finrank_euclideanSpace_fin3,
    Nat.cast_ofNat, volume_real_unitBall_fin3, Real.one_rpow]
  have hden : (2 : ℝ) ≤ 3 + -γ := by linarith [hγ.2]
  calc
    3 * (4 / 3 * Real.pi) * (1 / (3 + -γ))
      = 4 * Real.pi / (3 + -γ) := by ring
    _ ≤ 4 * Real.pi / 2 := by gcongr
    _ = 2 * Real.pi := by ring

private lemma sq_norm_sub_rpow_neg (γ : ℝ) (v w : EuclideanSpace ℝ (Fin 3)) :
    (‖v - w‖ ^ (-γ)) ^ (2 : ℕ) = ‖v - w‖ ^ (-2 * γ) := by
  rw [← Real.rpow_natCast (‖v - w‖ ^ (-γ)) 2, ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  ring

private lemma measurable_norm_sub_rpow (γ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    Measurable fun w : EuclideanSpace ℝ (Fin 3) ↦ ‖v - w‖ ^ (-γ) := by
  fun_prop

private lemma memLp_two_norm_sub_rpow_neg_unitBall {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (v : EuclideanSpace ℝ (Fin 3)) :
    MemLp (fun w : EuclideanSpace ℝ (Fin 3) ↦ ‖v - w‖ ^ (-γ)) 2
      (volume.restrict (Metric.ball v 1)) := by
  rw [memLp_two_iff_integrable_sq (measurable_norm_sub_rpow γ v).aestronglyMeasurable]
  simp_rw [sq_norm_sub_rpow_neg]
  exact integrableOn_norm_sub_rpow_neg_two_mul_unitBall hγ v

/-- For `γ ∈ [0, 1]` and any `g ∈ L¹(ℝ³) ∩ L²(ℝ³)`, the product `w ↦ g w * ‖v - w‖ ^ (-γ)`
is globally integrable on `ℝ³` for every velocity `v`. -/
theorem integrable_mul_norm_sub_rpow_neg {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg_int : Integrable g volume)
    (hg_L2 : MemLp g 2 volume) (v : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun w ↦ g w * ‖v - w‖ ^ (-γ)) volume := by
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball v 1)]
  refine IntegrableOn.union ?_ ?_
  · exact (hg_L2.restrict (Metric.ball v 1)).integrable_mul
      (memLp_two_norm_sub_rpow_neg_unitBall hγ v)
  · refine Integrable.mono hg_int.integrableOn
      (hg_int.aestronglyMeasurable.restrict.mul
        (measurable_norm_sub_rpow γ v).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with w hw
    rw [Set.mem_compl_iff, Metric.mem_ball, dist_comm, dist_eq_norm_sub, not_lt] at hw
    have hpow_le : ‖v - w‖ ^ (-γ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hw (by linarith [hγ.1])
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact mul_le_of_le_one_right (norm_nonneg (g w)) hpow_le

/-- Master 3D weakly singular convolution estimate: for `γ ∈ [0, 1]` and nonnegative
`g ∈ L¹(ℝ³) ∩ L²(ℝ³)`,
`∫ w, g w * ‖v - w‖ ^ (-γ) ≤ (∫ w, g w) + 2 * √π * (eLpNorm g 2 volume).toReal`
uniformly in `v ∈ ℝ³`. -/
theorem integral_mul_norm_sub_rpow_neg_le {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg_nonneg : ∀ w, 0 ≤ g w)
    (hg_int : Integrable g volume) (hg_L2 : MemLp g 2 volume)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ∫ w, g w * ‖v - w‖ ^ (-γ) ≤ (∫ w, g w) + 2 * √Real.pi * (eLpNorm g 2 volume).toReal := by
  have hint := integrable_mul_norm_sub_rpow_neg hγ hg_int hg_L2 v
  rw [← integral_add_compl (s := Metric.ball v 1) measurableSet_ball hint, add_comm]
  refine add_le_add ?_ ?_
  · calc
      ∫ w in (Metric.ball v 1)ᶜ, g w * ‖v - w‖ ^ (-γ)
        ≤ ∫ w in (Metric.ball v 1)ᶜ, g w := by
          refine setIntegral_mono_on hint.integrableOn hg_int.integrableOn
            measurableSet_ball.compl fun w hw ↦ ?_
          rw [Set.mem_compl_iff, Metric.mem_ball, dist_comm, dist_eq_norm_sub, not_lt] at hw
          have hpow_le : ‖v - w‖ ^ (-γ) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hw (by linarith [hγ.1])
          exact mul_le_of_le_one_right (hg_nonneg w) hpow_le
      _ ≤ ∫ w, g w :=
          setIntegral_le_integral hg_int (ae_of_all _ hg_nonneg)
  · have hpq : (2 : ℝ).HolderConjugate 2 := by
      rw [Real.holderConjugate_iff]
      norm_num
    have hof2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (Metric.ball v 1)) hpq
      (ae_of_all _ hg_nonneg)
      (ae_of_all _ fun w ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (by rw [hof2]; exact hg_L2.restrict (Metric.ball v 1))
      (by rw [hof2]; exact memLp_two_norm_sub_rpow_neg_unitBall hγ v)
    have hg_sq_le : (∫ w in Metric.ball v 1, g w ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
        (eLpNorm g 2 volume).toReal := by
      rw [toReal_eLpNorm,
        lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
          hg_L2.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat, one_div]
      have hcongr : (fun x ↦ g x ^ (2 : ℝ)) = fun x ↦ ‖g x‖ ^ (2 : ℝ) := by
        ext x
        rw [Real.norm_of_nonneg (hg_nonneg x)]
      rw [hcongr]
      refine Real.rpow_le_rpow
        (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _) ?_ (by positivity)
      have hint_sq : Integrable (fun x ↦ ‖g x‖ ^ (2 : ℝ)) volume := by
        simpa [Real.rpow_two] using hg_L2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
      exact setIntegral_le_integral hint_sq
        (ae_of_all _ fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)
    have hk_sq_le : (∫ w in Metric.ball v 1, (‖v - w‖ ^ (-γ)) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
        2 * √Real.pi := by
      have hk_eq : (fun w : EuclideanSpace ℝ (Fin 3) ↦ (‖v - w‖ ^ (-γ)) ^ (2 : ℝ)) =
          fun w ↦ ‖v - w‖ ^ (-2 * γ) := by
        ext w
        rw [Real.rpow_two, sq_norm_sub_rpow_neg]
      rw [hk_eq, ← Real.sqrt_eq_rpow]
      have h4pi : 2 * √Real.pi = √(4 * Real.pi) := by
        rw [Real.sqrt_mul (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by positivity)]
      rw [h4pi]
      exact Real.sqrt_le_sqrt (setIntegral_norm_sub_rpow_neg_two_mul_unitBall_le hγ v)
    calc
      ∫ w in Metric.ball v 1, g w * ‖v - w‖ ^ (-γ)
        ≤ (∫ w in Metric.ball v 1, g w ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
            (∫ w in Metric.ball v 1, (‖v - w‖ ^ (-γ)) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := hcs
      _ ≤ (eLpNorm g 2 volume).toReal * (2 * √Real.pi) := by
          gcongr
      _ = 2 * √Real.pi * (eLpNorm g 2 volume).toReal := by ring

/-! ### 4. Exact 3D Japanese-Bracket Integrals and Young Weight Helper -/

/-- The Japanese-bracket power `v ↦ (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)` is integrable over `ℝ³`. -/
theorem integrable_one_add_norm_sq_rpow_neg_two :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) volume := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ (Fin 3)) (μ := volume)
    (r := 4) (by norm_num [finrank_euclideanSpace_fin3])
  simpa [show (-4 : ℝ) / 2 = -2 by norm_num] using h

private def japaneseTwoAntideriv (r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.arctan r - r / (2 * (1 + r ^ 2))

private lemma hasDerivAt_japaneseTwoAntideriv (r : ℝ) :
    HasDerivAt japaneseTwoAntideriv (r ^ 2 * (1 + r ^ 2) ^ (-2 : ℝ)) r := by
  have hpos : 0 < 1 + r ^ 2 := by positivity
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.arctan t)
      ((1 / 2 : ℝ) * (1 + r ^ 2)⁻¹) r :=
    (hasDerivAt_arctan' r).const_mul (1 / 2 : ℝ)
  have hden : HasDerivAt (fun t : ℝ ↦ 2 * (1 + t ^ 2)) (2 * (2 * r)) r := by
    have hsq : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).const_add 1
    exact hsq.const_mul 2
  have h2 : HasDerivAt (fun t : ℝ ↦ t / (2 * (1 + t ^ 2)))
      ((1 * (2 * (1 + r ^ 2)) - r * (2 * (2 * r))) / (2 * (1 + r ^ 2)) ^ 2) r :=
    (hasDerivAt_id r).div hden (by positivity)
  refine (h1.sub h2).congr_deriv ?_
  have hrpow : (1 + r ^ 2) ^ (-2 : ℝ) = ((1 + r ^ 2) ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast]
  rw [hrpow]
  field_simp [hpos.ne']
  ring

private lemma tendsto_japaneseTwoAntideriv_atTop :
    Tendsto japaneseTwoAntideriv atTop (𝓝 (Real.pi / 4)) := by
  have h1 : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.arctan t) atTop
      (𝓝 ((1 / 2 : ℝ) * (Real.pi / 2))) :=
    (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).const_mul (1 / 2 : ℝ)
  have h2 : Tendsto (fun t : ℝ ↦ t / (2 * (1 + t ^ 2))) atTop (𝓝 0) := by
    refine squeeze_zero' (f := fun t : ℝ ↦ t / (2 * (1 + t ^ 2))) (g := fun t : ℝ ↦ t⁻¹)
      ?_ ?_ tendsto_inv_atTop_zero
    · filter_upwards [Ici_mem_atTop (1 : ℝ)] with t ht
      have ht_nonneg : 0 ≤ t := le_trans zero_le_one ht
      positivity
    · filter_upwards [Ici_mem_atTop (1 : ℝ)] with t ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
      rw [← one_div, div_le_div_iff₀ (by positivity) ht_pos]
      nlinarith
  have hsub := h1.sub h2
  have hval : (1 / 2 : ℝ) * (Real.pi / 2) - 0 = Real.pi / 4 := by ring
  rwa [hval] at hsub

/-- Exact 3D Japanese-bracket integral: `∫ v : ℝ³, (1 + ‖v‖ ^ 2) ^ (-2) = π ^ 2`. -/
theorem integral_one_add_norm_sq_rpow_neg_two :
    ∫ v : EuclideanSpace ℝ (Fin 3), (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) = Real.pi ^ 2 := by
  have hrad_int : IntegrableOn
      (fun r : ℝ ↦ r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1) •
        (1 + r ^ 2) ^ (-2 : ℝ)) (Ioi 0) :=
    (integrable_fun_norm_addHaar volume).mp integrable_one_add_norm_sq_rpow_neg_two
  rw [finrank_euclideanSpace_fin3] at hrad_int
  have hrad_int' : IntegrableOn (fun r : ℝ ↦ r ^ 2 * (1 + r ^ 2) ^ (-2 : ℝ)) (Ioi 0) := by
    simpa [smul_eq_mul] using hrad_int
  have hrad := integral_fun_norm_addHaar
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) (fun r : ℝ ↦ (1 + r ^ 2) ^ (-2 : ℝ))
  rw [hrad, finrank_euclideanSpace_fin3, volume_real_unitBall_fin3]
  simp only [Nat.add_one_sub_one, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  have hIoi : ∫ y in Ioi (0 : ℝ), y ^ 2 * (1 + y ^ 2) ^ (-2 : ℝ) = Real.pi / 4 := by
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun r _ ↦ hasDerivAt_japaneseTwoAntideriv r) hrad_int' tendsto_japaneseTwoAntideriv_atTop
    have h0 : japaneseTwoAntideriv 0 = 0 := by simp [japaneseTwoAntideriv]
    rw [hftc, h0, sub_zero]
  rw [hIoi]
  ring

/-- The Japanese-bracket power `v ↦ (1 + ‖v‖ ^ 2) ^ (-6 : ℝ)` is integrable over `ℝ³`. -/
theorem integrable_one_add_norm_sq_rpow_neg_six :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ (1 + ‖v‖ ^ 2) ^ (-6 : ℝ)) volume := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ (Fin 3)) (μ := volume)
    (r := 12) (by norm_num [finrank_euclideanSpace_fin3])
  simpa [show (-12 : ℝ) / 2 = -6 by norm_num] using h

private def japaneseSixPoly (r : ℝ) : ℝ :=
  -7 / 256 * r + 79 / 384 * r ^ 3 + 7 / 30 * r ^ 5 + 49 / 384 * r ^ 7 + 7 / 256 * r ^ 9

private def japaneseSixAntideriv (r : ℝ) : ℝ :=
  (7 / 256 : ℝ) * Real.arctan r + japaneseSixPoly r / (1 + r ^ 2) ^ 5

private lemma hasDerivAt_japaneseSixAntideriv (r : ℝ) :
    HasDerivAt japaneseSixAntideriv (r ^ 2 * (1 + r ^ 2) ^ (-6 : ℝ)) r := by
  have hpos : 0 < 1 + r ^ 2 := by positivity
  have h1 : HasDerivAt (fun t : ℝ ↦ (7 / 256 : ℝ) * Real.arctan t)
      ((7 / 256 : ℝ) * (1 + r ^ 2)⁻¹) r :=
    (hasDerivAt_arctan' r).const_mul (7 / 256 : ℝ)
  have hP : HasDerivAt japaneseSixPoly
      (-7 / 256 * 1 + 79 / 384 * (3 * r ^ 2) + 7 / 30 * (5 * r ^ 4) +
        49 / 384 * (7 * r ^ 6) + 7 / 256 * (9 * r ^ 8)) r := by
    unfold japaneseSixPoly
    have hd1 := (hasDerivAt_id r).const_mul (-7 / 256 : ℝ)
    have hd3 := (hasDerivAt_pow 3 r).const_mul (79 / 384 : ℝ)
    have hd5 := (hasDerivAt_pow 5 r).const_mul (7 / 30 : ℝ)
    have hd7 := (hasDerivAt_pow 7 r).const_mul (49 / 384 : ℝ)
    have hd9 := (hasDerivAt_pow 9 r).const_mul (7 / 256 : ℝ)
    refine ((((hd1.add hd3).add hd5).add hd7).add hd9).congr_deriv ?_
    norm_num
  have hQ : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) ^ 5)
      (5 * (1 + r ^ 2) ^ 4 * (2 * r)) r := by
    have hsq : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).const_add 1
    refine ((hasDerivAt_pow 5 (1 + r ^ 2)).scomp r hsq).congr_deriv ?_
    simp only [smul_eq_mul]
    ring
  have h2 := hP.div hQ (by positivity)
  refine (h1.add h2).congr_deriv ?_
  have hrpow : (1 + r ^ 2) ^ (-6 : ℝ) = ((1 + r ^ 2) ^ 6)⁻¹ := by
    rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast]
  rw [hrpow]
  unfold japaneseSixPoly
  field_simp [hpos.ne']
  ring

private lemma tendsto_japaneseSixAntideriv_atTop :
    Tendsto japaneseSixAntideriv atTop (𝓝 (7 / 512 * Real.pi)) := by
  have h1 : Tendsto (fun t : ℝ ↦ (7 / 256 : ℝ) * Real.arctan t) atTop
      (𝓝 ((7 / 256 : ℝ) * (Real.pi / 2))) :=
    (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).const_mul (7 / 256 : ℝ)
  have h2 : Tendsto (fun t : ℝ ↦ japaneseSixPoly t / (1 + t ^ 2) ^ 5) atTop (𝓝 0) := by
    refine squeeze_zero' (f := fun t : ℝ ↦ japaneseSixPoly t / (1 + t ^ 2) ^ 5)
      (g := fun t : ℝ ↦ t⁻¹) ?_ ?_ tendsto_inv_atTop_zero
    · filter_upwards [Ici_mem_atTop (1 : ℝ)] with t ht
      have ht_nonneg : 0 ≤ t := le_trans zero_le_one ht
      have hP_nonneg : 0 ≤ japaneseSixPoly t := by
        unfold japaneseSixPoly
        have ht3 : t ≤ t ^ 3 := by
          simpa using pow_le_pow_right₀ ht (by omega : 1 ≤ 3)
        have ht5 : 0 ≤ t ^ 5 := pow_nonneg ht_nonneg 5
        have ht7 : 0 ≤ t ^ 7 := pow_nonneg ht_nonneg 7
        have ht9 : 0 ≤ t ^ 9 := pow_nonneg ht_nonneg 9
        linarith
      exact div_nonneg hP_nonneg (by positivity)
    · filter_upwards [Ici_mem_atTop (1 : ℝ)] with t ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
      have hP_le : japaneseSixPoly t ≤ t ^ 9 := by
        unfold japaneseSixPoly
        have ht_nonneg : 0 ≤ t := ht_pos.le
        have h90 : 0 ≤ t ^ 9 := pow_nonneg ht_pos.le 9
        have h39 : t ^ 3 ≤ t ^ 9 := pow_le_pow_right₀ ht (by omega)
        have h59 : t ^ 5 ≤ t ^ 9 := pow_le_pow_right₀ ht (by omega)
        have h79 : t ^ 7 ≤ t ^ 9 := pow_le_pow_right₀ ht (by omega)
        linarith
      have hQ_ge : t ^ 10 ≤ (1 + t ^ 2) ^ 5 := by
        have hsq : t ^ 2 ≤ 1 + t ^ 2 := by linarith
        calc
          t ^ 10 = (t ^ 2) ^ 5 := by ring
          _ ≤ (1 + t ^ 2) ^ 5 := pow_le_pow_left₀ (sq_nonneg t) hsq 5
      rw [← one_div, div_le_div_iff₀ (by positivity) ht_pos]
      calc
        japaneseSixPoly t * t ≤ t ^ 9 * t := by gcongr
        _ = 1 * t ^ 10 := by ring
        _ ≤ 1 * (1 + t ^ 2) ^ 5 := by gcongr
  have hadd := h1.add h2
  have hval : (7 / 256 : ℝ) * (Real.pi / 2) + 0 = 7 / 512 * Real.pi := by ring
  rwa [hval] at hadd

/-- Exact 3D Japanese-bracket integral: `∫ v : ℝ³, (1 + ‖v‖ ^ 2) ^ (-6) = 7 / 128 * π ^ 2`. -/
theorem integral_one_add_norm_sq_rpow_neg_six :
    ∫ v : EuclideanSpace ℝ (Fin 3), (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) = 7 / 128 * Real.pi ^ 2 := by
  have hrad_int : IntegrableOn
      (fun r : ℝ ↦ r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1) •
        (1 + r ^ 2) ^ (-6 : ℝ)) (Ioi 0) :=
    (integrable_fun_norm_addHaar volume).mp integrable_one_add_norm_sq_rpow_neg_six
  rw [finrank_euclideanSpace_fin3] at hrad_int
  have hrad_int' : IntegrableOn (fun r : ℝ ↦ r ^ 2 * (1 + r ^ 2) ^ (-6 : ℝ)) (Ioi 0) := by
    simpa [smul_eq_mul] using hrad_int
  have hrad := integral_fun_norm_addHaar
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) (fun r : ℝ ↦ (1 + r ^ 2) ^ (-6 : ℝ))
  rw [hrad, finrank_euclideanSpace_fin3, volume_real_unitBall_fin3]
  simp only [Nat.add_one_sub_one, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  have hIoi : ∫ y in Ioi (0 : ℝ), y ^ 2 * (1 + y ^ 2) ^ (-6 : ℝ) = 7 / 512 * Real.pi := by
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun r _ ↦ hasDerivAt_japaneseSixAntideriv r) hrad_int' tendsto_japaneseSixAntideriv_atTop
    have h0 : japaneseSixAntideriv 0 = 0 := by simp [japaneseSixAntideriv, japaneseSixPoly]
    rw [hftc, h0, sub_zero]
  rw [hIoi]
  ring

/-- Quartic-to-Japanese-bracket comparison on `ℝ³`: for all `v, w ∈ ℝ³`,
`‖v‖ ^ 4 ≤ (1 / 4) * (1 + ‖v‖ ^ 2) ^ 3 * (1 + ‖w‖ ^ 2) ^ 3`. -/
theorem norm_pow_four_le_quarter_japanese_six (v w : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 4 ≤ (1 / 4) * (1 + ‖v‖ ^ 2) ^ 3 * (1 + ‖w‖ ^ 2) ^ 3 := by
  let u : ℝ := ‖v‖ ^ 2
  have hu : 0 ≤ u := sq_nonneg ‖v‖
  have hv_le : ‖v‖ ^ 4 ≤ (1 / 4) * (1 + u) ^ 3 := by
    have hsq : 0 ≤ (u - 1 / 2) ^ 2 := sq_nonneg (u - 1 / 2)
    have hpow4 : ‖v‖ ^ 4 = u ^ 2 := by dsimp [u]; ring
    rw [hpow4]
    nlinarith
  have hw_ge : 1 ≤ (1 + ‖w‖ ^ 2) ^ 3 :=
    one_le_pow₀ (by linarith [sq_nonneg ‖w‖])
  calc
    ‖v‖ ^ 4 ≤ (1 / 4) * (1 + u) ^ 3 * 1 := by linarith
    _ ≤ (1 / 4) * (1 + u) ^ 3 * (1 + ‖w‖ ^ 2) ^ 3 :=
        mul_le_mul_of_nonneg_left hw_ge (by positivity)

end Papers.arxiv_2401_02877
