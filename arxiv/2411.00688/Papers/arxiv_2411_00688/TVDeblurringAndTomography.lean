module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evangelos Papoutsellis, Zeljko Kereta, and
   Kostas Papafitsoros, "Why do we regularise in every iteration for imaging inverse problems?",
   arXiv:2411.00688 (staged 2024-11-01), https://arxiv.org/abs/2411.00688. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
   algorithms, and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00688.DualROF
public import Papers.arxiv_2411_00688.PDHGSkip

import PaperLib.Analysis.Convex.FenchelRockafellar
import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# TV Deblurring, Nonnegative TV Tomography, and Unified FBS/PDHG Equivalence

Formalization of the linear total-variation inverse problem (`\label{mainTV}`, Eq. 5), Section 3.1
(`\label{sec:ProxSkip_TV_deblurring}`, 2D discrete convolution deblurring and inexact inner
AProjGD/ProjGD TV proximal subproblems), and Section 3.3 (`\label{sec:ProxSkip_TV_tomography}`,
nonnegative discrete Radon / ray-sum tomography and unified FBS/PDHG formulations) from Evangelos
Papoutsellis, Zeljko Kereta, and Kostas Papafitsoros, *Why do we regularise in every iteration for
imaging inverse problems?* (`arXiv:2411.00688`).

## Main declarations

- **Linear TV Inverse Problem (`\label{mainTV}`, Eq. 5)**:
  `ImagingInverse.tvInverseObj`, `ImagingInverse.tvDataFidelity`, `ImagingInverse.tvDataGrad`,
  `ImagingInverse.hasFDerivAt_tvDataFidelity`, `ImagingInverse.convexOn_tvDataFidelity`,
  `ImagingInverse.hasLipschitzGrad_tvDataFidelity`,
  `ImagingInverse.strongConvexOn_tvDataFidelity_of_boundedBelow`,
  `ImagingInverse.exists_pos_coercive_tvInverseObj`, `ImagingInverse.exists_isMinOn_tvInverseObj`,
  `ImagingInverse.exists_isMinOn_tvInverseObj_nonneg`,
  `ImagingInverse.tvInverseObj_pgdIter_sub_le`, `ImagingInverse.tvInverseObj_fistaIter_sub_le`,
  `ImagingInverse.tvInverseObj_proxSkip_linear_rate`.
- **Discrete 2D Convolution Deblurring**:
  `ImagingInverse.clampIdx`, `ImagingInverse.conv2DOp`, `ImagingInverse.conv2DOp_apply`,
  `ImagingInverse.conv2DOp_constImage`, `ImagingInverse.conv2DOp_constImage_ne_zero`,
  `ImagingInverse.norm_conv2DOp_le`, `ImagingInverse.exists_isMinOn_tvInverseObj_conv2DOp`.
- **Discrete Radon / Ray-Sum Tomography**:
  `ImagingInverse.raySumOp`, `ImagingInverse.raySumOp_apply`,
  `ImagingInverse.raySumOp_adjoint_apply`, `ImagingInverse.raySumOp_constImage_ne_zero`,
  `ImagingInverse.norm_raySumOp_sq_le`,
  `ImagingInverse.exists_isMinOn_tvInverseObj_nonneg_raySumOp`.
- **Inexact TV Proximal Subproblems (Section 3.1, lines 439–446)**:
  `ImagingInverse.proximalMap_isoTV_eq_add_divNeumann`,
  `ImagingInverse.proximalMap_mul_isoTV_eq_one`, `ImagingInverse.inexact_tvProx_error_bound`,
  `ImagingInverse.inexact_tvProx_inner_projGD_bound`,
  `ImagingInverse.inexact_tvProx_inner_fista_bound`.
- **Unified FBS & PDHG Equivalence and `3 × 3` Benchmarks (line 581)**:
  `ImagingInverse.isMinOn_tvInverseObj_iff_composite_and_pdhg`,
  `ImagingInverse.isMinOn_tvInverseObj_iff_composite_and_pdhg_univ`,
  `ImagingInverse.isMinOn_tvInverseObj_iff_composite_and_pdhg_nonneg`,
  `ImagingInverse.exists_isLinearPrimalDualSaddle_explicit_of_isMinOn`,
  `ImagingInverse.exists_isLinearPrimalDualSaddle_implicit_of_isMinOn`,
  `ImagingInverse.tendsto_pdhgIter_tvInverse_explicit`,
  `ImagingInverse.fivePointBlurSupp`, `ImagingInverse.fivePointBlurKernel`,
  `ImagingInverse.benchmarkImage3x3`, `ImagingInverse.deblur3x3_tv_witness`,
  `ImagingInverse.tomo2AngleWeights`, `ImagingInverse.tomo3x3_tv_nonneg_witness`.

## Source correspondence

Read against `arxiv_version.tex` (`arXiv:2411.00688`):

- `\label{mainTV}` (Eq. 5, lines 267–270): `ImagingInverse.tvInverseObj`,
  `ImagingInverse.tvDataFidelity`, `ImagingInverse.tvDataGrad`,
  `ImagingInverse.hasFDerivAt_tvDataFidelity`, `ImagingInverse.convexOn_tvDataFidelity`,
  `ImagingInverse.hasLipschitzGrad_tvDataFidelity`,
  `ImagingInverse.strongConvexOn_tvDataFidelity_of_boundedBelow`,
  `ImagingInverse.exists_isMinOn_tvInverseObj`.
- `\label{sec:ProxSkip_TV_deblurring}` (lines 403–502): `ImagingInverse.clampIdx`,
  `ImagingInverse.conv2DOp`, `ImagingInverse.conv2DOp_constImage`,
  `ImagingInverse.norm_conv2DOp_le`, `ImagingInverse.exists_isMinOn_tvInverseObj_conv2DOp`,
  `ImagingInverse.proximalMap_isoTV_eq_add_divNeumann`, `ImagingInverse.inexact_tvProx_error_bound`,
  `ImagingInverse.inexact_tvProx_inner_projGD_bound`,
  `ImagingInverse.inexact_tvProx_inner_fista_bound`, `ImagingInverse.deblur3x3_tv_witness`.
- `\label{sec:ProxSkip_TV_tomography}` (lines 578–670, line 581 `\cite{Anthoine2012}`):
  `ImagingInverse.raySumOp`, `ImagingInverse.raySumOp_adjoint_apply`,
  `ImagingInverse.norm_raySumOp_sq_le`, `ImagingInverse.exists_isMinOn_tvInverseObj_nonneg`,
  `ImagingInverse.exists_isMinOn_tvInverseObj_nonneg_raySumOp`,
  `ImagingInverse.isMinOn_tvInverseObj_iff_composite_and_pdhg`,
  `ImagingInverse.tendsto_pdhgIter_tvInverse_explicit`, `ImagingInverse.tomo3x3_tv_nonneg_witness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ImagingInverse

/-! ### 1. Linear TV inverse problem, data fidelity regularity, coercivity, and attainment -/

section TVInverseDefs

variable {m n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Linear isotropic total-variation inverse problem objective
`u ↦ 1 / 2 * ‖A u - b‖ ^ 2 + α * isoTV m n u`. -/
def tvInverseObj (A : ImageSpace m n →L[ℝ] Y) (b : Y) (α : ℝ) (u : ImageSpace m n) : ℝ :=
  1 / 2 * ‖A u - b‖ ^ 2 + α * isoTV m n u

/-- Defining formula for `ImagingInverse.tvInverseObj`. -/
theorem tvInverseObj_def (A : ImageSpace m n →L[ℝ] Y) (b : Y) (α : ℝ) (u : ImageSpace m n) :
    tvInverseObj A b α u = 1 / 2 * ‖A u - b‖ ^ 2 + α * isoTV m n u := rfl

/-- Nonnegativity of `tvInverseObj A b α u` for `0 ≤ α`. -/
theorem tvInverseObj_nonneg (A : ImageSpace m n →L[ℝ] Y) (b : Y) {α : ℝ} (hα : 0 ≤ α)
    (u : ImageSpace m n) : 0 ≤ tvInverseObj A b α u :=
  (tvInverseObj_def A b α u).symm ▸ add_nonneg (by positivity) (mul_nonneg hα (isoTV_nonneg u))

/-- Quadratic least-squares data-fidelity term `u ↦ 1 / 2 * ‖A u - b‖ ^ 2`. -/
def tvDataFidelity (A : ImageSpace m n →L[ℝ] Y) (b : Y) (u : ImageSpace m n) : ℝ :=
  1 / 2 * ‖A u - b‖ ^ 2

/-- Defining formula for `ImagingInverse.tvDataFidelity`. -/
theorem tvDataFidelity_def (A : ImageSpace m n →L[ℝ] Y) (b : Y) (u : ImageSpace m n) :
    tvDataFidelity A b u = 1 / 2 * ‖A u - b‖ ^ 2 := rfl

/-- Nonnegativity of `tvDataFidelity A b u`. -/
theorem tvDataFidelity_nonneg (A : ImageSpace m n →L[ℝ] Y) (b : Y) (u : ImageSpace m n) :
    0 ≤ tvDataFidelity A b u := by rw [tvDataFidelity_def]; positivity

/-- Decomposition `tvInverseObj A b α u = tvDataFidelity A b u + α * isoTV m n u`. -/
theorem tvInverseObj_eq_tvDataFidelity_add (A : ImageSpace m n →L[ℝ] Y) (b : Y) (α : ℝ)
    (u : ImageSpace m n) :
    tvInverseObj A b α u = tvDataFidelity A b u + α * isoTV m n u := rfl

/-- Continuity of `tvInverseObj A b α`. -/
@[continuity, fun_prop]
theorem continuous_tvInverseObj (A : ImageSpace m n →L[ℝ] Y) (b : Y) (α : ℝ) :
    Continuous (tvInverseObj A b α) := by
  rw [show tvInverseObj A b α = fun u ↦ 1 / 2 * ‖A u - b‖ ^ 2 + α * isoTV m n u from
    funext (tvInverseObj_def A b α)]
  exact (continuous_const.mul ((A.continuous.sub continuous_const).norm.pow 2)).add
    (continuous_const.mul (continuous_isoTV m n))

/-- Global convexity of `tvDataFidelity A b`. -/
theorem convexOn_tvDataFidelity (A : ImageSpace m n →L[ℝ] Y) (b : Y) :
    ConvexOn ℝ Set.univ (tvDataFidelity A b) := by
  refine ⟨convex_univ, fun u _ v _ a c ha hc hac ↦ ?_⟩
  have hbase := (TauCeti.strongConvexOn_half_mul_norm_sq (E := Y) 1).2
    (Set.mem_univ (A u - b)) (Set.mem_univ (A v - b)) ha hc hac
  have hshift : A (a • u + c • v) - b = a • (A u - b) + c • (A v - b) := by
    rw [map_add, map_smul, map_smul]
    calc a • A u + c • A v - b = a • A u + c • A v - (a + c) • b := by rw [hac, one_smul]
      _ = a • (A u - b) + c • (A v - b) := by module
  simp only [tvDataFidelity_def, smul_eq_mul, one_div] at hbase ⊢
  rw [hshift]; linarith [show 0 ≤ (2 : ℝ)⁻¹ * a * c * ‖(A u - b) - (A v - b)‖ ^ 2 by positivity]

/-- Strong convexity of `tvDataFidelity A b` with modulus `μ` whenever
`∀ u, μ * ‖u‖ ^ 2 ≤ ‖A u‖ ^ 2`. -/
theorem strongConvexOn_tvDataFidelity_of_boundedBelow (A : ImageSpace m n →L[ℝ] Y) (b : Y)
    {μ : ℝ} (hbound : ∀ u : ImageSpace m n, μ * ‖u‖ ^ 2 ≤ ‖A u‖ ^ 2) :
    StrongConvexOn Set.univ μ (tvDataFidelity A b) := by
  refine ⟨convex_univ, fun u _ v _ a c ha hc hac ↦ ?_⟩
  have hid : ‖a • (A u - b) + c • (A v - b)‖ ^ 2 =
      a * ‖A u - b‖ ^ 2 + c * ‖A v - b‖ ^ 2 - a * c * ‖(A u - b) - (A v - b)‖ ^ 2 := by
    have h1 : ‖a • (A u - b) + c • (A v - b)‖ ^ 2 =
        a ^ 2 * ‖A u - b‖ ^ 2 + 2 * a * c * ⟪A u - b, A v - b⟫ + c ^ 2 * ‖A v - b‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hc, real_inner_smul_left, real_inner_smul_right]; ring
    have h2 : ‖(A u - b) - (A v - b)‖ ^ 2 =
        ‖A u - b‖ ^ 2 - 2 * ⟪A u - b, A v - b⟫ + ‖A v - b‖ ^ 2 := norm_sub_sq_real _ _
    have hpar : ‖a • (A u - b) + c • (A v - b)‖ ^ 2 + a * c * ‖(A u - b) - (A v - b)‖ ^ 2 =
        a * ‖A u - b‖ ^ 2 + c * ‖A v - b‖ ^ 2 := by
      rw [h1, h2]
      calc (a ^ 2 * ‖A u - b‖ ^ 2 + 2 * a * c * ⟪A u - b, A v - b⟫ + c ^ 2 * ‖A v - b‖ ^ 2) +
            a * c * (‖A u - b‖ ^ 2 - 2 * ⟪A u - b, A v - b⟫ + ‖A v - b‖ ^ 2)
          = (a + c) * (a * ‖A u - b‖ ^ 2 + c * ‖A v - b‖ ^ 2) := by ring
        _ = a * ‖A u - b‖ ^ 2 + c * ‖A v - b‖ ^ 2 := by rw [hac, one_mul]
    linarith
  have hshift : A (a • u + c • v) - b = a • (A u - b) + c • (A v - b) := by
    rw [map_add, map_smul, map_smul]
    calc a • A u + c • A v - b = a • A u + c • A v - (a + c) • b := by rw [hac, one_smul]
      _ = a • (A u - b) + c • (A v - b) := by module
  have hdiff : (A u - b) - (A v - b) = A (u - v) := by rw [map_sub]; abel
  have hlow := mul_le_mul_of_nonneg_left (hbound (u - v)) (mul_nonneg ha hc)
  simp only [tvDataFidelity_def, smul_eq_mul]; rw [hshift, hid, hdiff]; linarith

variable [CompleteSpace Y]

/-- Hilbert gradient of `tvDataFidelity A b`: `u ↦ A.adjoint (A u - b)`. -/
def tvDataGrad (A : ImageSpace m n →L[ℝ] Y) (b : Y) (u : ImageSpace m n) : ImageSpace m n :=
  A.adjoint (A u - b)

/-- Defining formula for `ImagingInverse.tvDataGrad`. -/
theorem tvDataGrad_def (A : ImageSpace m n →L[ℝ] Y) (b : Y) (u : ImageSpace m n) :
    tvDataGrad A b u = A.adjoint (A u - b) := rfl

/-- Fréchet differentiability of `tvDataFidelity A b` with Hilbert gradient `tvDataGrad A b`. -/
theorem hasFDerivAt_tvDataFidelity (A : ImageSpace m n →L[ℝ] Y) (b : Y) (u : ImageSpace m n) :
    HasFDerivAt (tvDataFidelity A b) (innerSL ℝ (tvDataGrad A b u)) u := by
  have hcomp := ((hasStrictFDerivAt_norm_sq (A u - b)).hasFDerivAt.comp u
    (A.hasFDerivAt.sub_const b)).const_mul (1 / 2 : ℝ)
  rw [show (fun x ↦ 1 / 2 * ((fun y : Y ↦ ‖y‖ ^ 2) ∘ fun v ↦ A v - b) x) = tvDataFidelity A b from
    funext fun v ↦ (tvDataFidelity_def A b v).symm] at hcomp
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, nsmul_eq_mul,
    smul_eq_mul, tvDataGrad_def, Nat.cast_ofNat]
  rw [ContinuousLinearMap.adjoint_inner_left]; ring

/-- Global `L`-smoothness of `tvDataFidelity A b` with Lipschitz gradient constant `L = ‖A‖ ^ 2`.
-/
theorem hasLipschitzGrad_tvDataFidelity (A : ImageSpace m n →L[ℝ] Y) (b : Y) :
    TauCeti.HasLipschitzGrad (‖A‖ ^ 2) (tvDataFidelity A b) (tvDataGrad A b) := by
  refine (TauCeti.hasLipschitzGrad_iff).2
    ⟨sq_nonneg _, hasFDerivAt_tvDataFidelity A b, fun u v ↦ ?_⟩
  have hdiff : tvDataGrad A b u - tvDataGrad A b v = A.adjoint (A (u - v)) := by
    rw [tvDataGrad_def, tvDataGrad_def, ← map_sub]; congr 1; rw [map_sub]; abel
  have hadj_norm : ‖A.adjoint‖ = ‖A‖ :=
    LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint A
  rw [hdiff]
  calc ‖A.adjoint (A (u - v))‖
      ≤ ‖A.adjoint‖ * ‖A (u - v)‖ := A.adjoint.le_opNorm _
    _ ≤ ‖A.adjoint‖ * (‖A‖ * ‖u - v‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
    _ = ‖A‖ ^ 2 * ‖u - v‖ := by rw [hadj_norm]; ring

end TVInverseDefs

section CoercivityAndAttainment

private lemma smul_constImage_one {m n : ℕ} (c : ℝ) :
    c • constImage m n 1 = constImage m n c := by ext p; simp

/-- **Coercivity on nonempty grids**: if `0 < m`, `0 < n`, `0 < α`, and `A (constImage m n 1) ≠ 0`,
then there exists `c > 0` such that `c * ‖u‖ ≤ ‖A u‖ + α * isoTV m n u` for every
`u : ImageSpace m n`. -/
theorem exists_pos_coercive_tvInverseObj {m n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] (hm : 0 < m) (hn : 0 < n) (A : ImageSpace m n →L[ℝ] Y)
    {α : ℝ} (hα : 0 < α) (hconst : A (constImage m n 1) ≠ 0) :
    ∃ c > 0, ∀ u : ImageSpace m n, c * ‖u‖ ≤ ‖A u‖ + α * isoTV m n u := by
  let S : Set (ImageSpace m n) := Metric.sphere 0 1
  let φ : ImageSpace m n → ℝ := fun u ↦ ‖A u‖ + α * isoTV m n u
  have hconst_ne : constImage m n 1 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun w : ImageSpace m n ↦ w (⟨0, hm⟩, ⟨0, hn⟩)) h; norm_num at h0
  have hnorm_pos : 0 < ‖constImage m n 1‖ := norm_pos_iff.2 hconst_ne
  let u₀ : ImageSpace m n := (‖constImage m n 1‖)⁻¹ • constImage m n 1
  have hu₀_mem : u₀ ∈ S := by
    simp only [S, Metric.mem_sphere, dist_zero_right, u₀, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
  have hφ_cont : Continuous φ :=
    (A.continuous.norm).add (continuous_const.mul (continuous_isoTV m n))
  obtain ⟨uStar, huStar_mem, huStar_min⟩ :=
    (isCompact_sphere (0 : ImageSpace m n) 1).exists_isMinOn ⟨u₀, hu₀_mem⟩ hφ_cont.continuousOn
  have hc_pos : 0 < φ uStar := by
    refine lt_of_le_of_ne (add_nonneg (norm_nonneg _) (mul_nonneg hα.le (isoTV_nonneg _))) ?_
    intro h0
    have hnnA : 0 ≤ ‖A uStar‖ := norm_nonneg _
    have hnnTV : 0 ≤ α * isoTV m n uStar := mul_nonneg hα.le (isoTV_nonneg _)
    have hA0 : A uStar = 0 := norm_eq_zero.1 (by dsimp only [φ] at h0; linarith)
    have hTV0 : isoTV m n uStar = 0 :=
      (mul_eq_zero.1 (by dsimp only [φ] at h0; linarith : α * isoTV m n uStar = 0)).resolve_left
        hα.ne'
    obtain ⟨k, rfl⟩ := (isoTV_eq_zero_iff_const hm hn uStar).1 hTV0
    rw [← smul_constImage_one k, map_smul, smul_eq_zero] at hA0
    rcases hA0 with rfl | hbad
    · have hnorm1 : ‖constImage m n 0‖ = 1 := by
        simpa [S, Metric.mem_sphere, dist_zero_right] using huStar_mem
      rw [show constImage m n 0 = (0 : ImageSpace m n) by ext p; simp, norm_zero] at hnorm1
      norm_num at hnorm1
    · exact hconst hbad
  refine ⟨φ uStar, hc_pos, fun u ↦ ?_⟩
  by_cases hu : u = 0
  · subst hu; simp [isoTV_zero]
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
    let w : ImageSpace m n := (‖u‖)⁻¹ • u
    have hw_mem : w ∈ S := by
      simp only [S, Metric.mem_sphere, dist_zero_right, w, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    have hmin : φ uStar ≤ φ w := isMinOn_iff.1 huStar_min w hw_mem
    have hφw : φ w = (‖u‖)⁻¹ * φ u := by
      simp only [φ, w, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hu_pos.le),
        isoTV_smul, abs_of_nonneg (inv_nonneg.2 hu_pos.le)]; ring
    rw [hφw] at hmin
    have hmul := mul_le_mul_of_nonneg_left hmin hu_pos.le
    rwa [mul_comm ‖u‖ (φ uStar), ← mul_assoc, mul_inv_cancel₀ hu_pos.ne', one_mul] at hmul

private lemma exists_isMinOn_tvInverseObj_of_isClosed {m n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (hm : 0 < m) (hn : 0 < n)
    (A : ImageSpace m n →L[ℝ] Y) (b : Y) {α : ℝ} (hα : 0 < α)
    (hconst : A (constImage m n 1) ≠ 0) {C : Set (ImageSpace m n)} (hC_closed : IsClosed C)
    (hC_ne : C.Nonempty) : ∃ uStar ∈ C, IsMinOn (tvInverseObj A b α) C uStar := by
  obtain ⟨c, hc_pos, hcoerc⟩ := exists_pos_coercive_tvInverseObj hm hn A hα hconst
  obtain ⟨u₀, hu₀⟩ := hC_ne
  let M : ℝ := tvInverseObj A b α u₀
  let R : ℝ := (M + 1 / 2 + ‖b‖) / c
  let K : Set (ImageSpace m n) := C ∩ Metric.closedBall 0 R
  have hK_cpt : IsCompact K := (isCompact_closedBall 0 R).of_isClosed_subset
    (hC_closed.inter Metric.isClosed_closedBall) Set.inter_subset_right
  have hbound : ∀ u : ImageSpace m n, c * ‖u‖ ≤ tvInverseObj A b α u + (1 / 2 + ‖b‖) := fun u ↦ by
    have htri : ‖A u‖ ≤ ‖A u - b‖ + ‖b‖ := by
      have h := norm_add_le (A u - b) b; rwa [sub_add_cancel] at h
    rw [tvInverseObj_def]; nlinarith [hcoerc u, sq_nonneg (‖A u - b‖ - 1)]
  have hu₀_R : ‖u₀‖ ≤ R := (le_div_iff₀ hc_pos).2
    (by rw [mul_comm]; exact (hbound u₀).trans (by dsimp only [M]; linarith))
  have hu₀_K : u₀ ∈ K := ⟨hu₀, Metric.mem_closedBall.2 (by simpa [dist_zero_right] using hu₀_R)⟩
  obtain ⟨uStar, huStar_K, huStar_min⟩ :=
    hK_cpt.exists_isMinOn ⟨u₀, hu₀_K⟩ (continuous_tvInverseObj A b α).continuousOn
  refine ⟨uStar, huStar_K.1, fun v hv ↦ ?_⟩
  by_cases hv_R : v ∈ Metric.closedBall (0 : ImageSpace m n) R
  · exact huStar_min ⟨hv, hv_R⟩
  · have hlt : R < ‖v‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hv_R
    have h1 : M + 1 / 2 + ‖b‖ < c * ‖v‖ := by
      have hmul := mul_lt_mul_of_pos_left hlt hc_pos
      dsimp only [R] at hmul; rwa [mul_div_cancel₀ _ hc_pos.ne'] at hmul
    exact (isMinOn_iff.1 huStar_min u₀ hu₀_K).trans (by linarith [hbound v])

/-- **Existence of an unconstrained global minimizer of `tvInverseObj A b α`:** whenever `0 < m`,
`0 < n`, `0 < α`, and `A (constImage m n 1) ≠ 0`, `tvInverseObj A b α` attains its global
minimum on `Set.univ`. -/
theorem exists_isMinOn_tvInverseObj {m n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] (hm : 0 < m) (hn : 0 < n) (A : ImageSpace m n →L[ℝ] Y) (b : Y)
    {α : ℝ} (hα : 0 < α) (hconst : A (constImage m n 1) ≠ 0) :
    ∃ uStar : ImageSpace m n, IsMinOn (tvInverseObj A b α) Set.univ uStar := by
  obtain ⟨uStar, _, hmin⟩ := exists_isMinOn_tvInverseObj_of_isClosed hm hn A b hα hconst
    isClosed_univ ⟨0, Set.mem_univ _⟩
  exact ⟨uStar, hmin⟩

/-- **Existence of a nonnegative global minimizer of `tvInverseObj A b α`:**
whenever `0 < m`, `0 < n`, `0 < α`, and `A (constImage m n 1) ≠ 0`, `tvInverseObj A b α` attains
a minimum on `nonnegOrthant m n`. -/
theorem exists_isMinOn_tvInverseObj_nonneg {m n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] (hm : 0 < m) (hn : 0 < n) (A : ImageSpace m n →L[ℝ] Y) (b : Y)
    {α : ℝ} (hα : 0 < α) (hconst : A (constImage m n 1) ≠ 0) :
    ∃ uStar ∈ nonnegOrthant m n, IsMinOn (tvInverseObj A b α) (nonnegOrthant m n) uStar :=
  exists_isMinOn_tvInverseObj_of_isClosed hm hn A b hα hconst (isClosed_nonnegOrthant m n)
    ⟨0, fun _ ↦ le_rfl⟩

end CoercivityAndAttainment

/-! ### 2. First-order PGD, FISTA, and ProxSkip convergence rates on `\eqref{mainTV}` -/

section TVInverseFirstOrder

private lemma isProper_mul_isoTV_ereal (m n : ℕ) (ω : ℝ) :
    TauCeti.IsProper (fun u : ImageSpace m n ↦ ((ω * isoTV m n u : ℝ) : EReal)) :=
  TauCeti.isProper_coe _

private lemma lowerSemicontinuous_mul_isoTV_ereal (m n : ℕ) (ω : ℝ) :
    LowerSemicontinuous (fun u : ImageSpace m n ↦ ((ω * isoTV m n u : ℝ) : EReal)) :=
  (continuous_coe_real_ereal.comp (continuous_const.mul (continuous_isoTV m n))).lowerSemicontinuous

private lemma convex_epigraph_coe_of_convexOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    Convex ℝ {p : E × ℝ | (φ p.1 : EReal) ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
    EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  have hconv := hφ.2 (Set.mem_univ p₁.1) (Set.mem_univ p₂.1) ha hb hab
  simp only [smul_eq_mul] at hconv; nlinarith

private lemma convex_epigraph_mul_isoTV_ereal {m n : ℕ} {ω : ℝ} (hω : 0 ≤ ω) :
    Convex ℝ {p : ImageSpace m n × ℝ | ((ω * isoTV m n p.1 : ℝ) : EReal) ≤ p.2} :=
  convex_epigraph_coe_of_convexOn ((convexOn_isoTV m n).smul hω)

private lemma erealCompositeObj_tvDataFidelity_eq {m n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (A : ImageSpace m n →L[ℝ] Y) (b : Y) (α : ℝ)
    (u : ImageSpace m n) :
    TauCeti.erealCompositeObj (tvDataFidelity A b)
        (fun v ↦ ((α * isoTV m n v : ℝ) : EReal)) u = ((tvInverseObj A b α u : ℝ) : EReal) := by
  rw [TauCeti.erealCompositeObj_coe, tvInverseObj_eq_tvDataFidelity_add]

private lemma compositeObj_tvDataFidelity_eq {m n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (A : ImageSpace m n →L[ℝ] Y) (b : Y) (α : ℝ)
    (u : ImageSpace m n) :
    TauCeti.compositeObj (tvDataFidelity A b)
        (fun v ↦ ((α * isoTV m n v : ℝ) : EReal)) u = tvInverseObj A b α u := by
  rw [TauCeti.compositeObj_coe, tvInverseObj_eq_tvDataFidelity_add]

/-- Sublinear `O(1 / k)` objective convergence of PGD (`pgdIter`) on `tvInverseObj A b α` for
`0 ≤ α` and `0 < γ` with `γ * ‖A‖ ^ 2 ≤ 1`. -/
theorem tvInverseObj_pgdIter_sub_le {m n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] (A : ImageSpace m n →L[ℝ] Y) (b : Y) {α γ : ℝ}
    (hα : 0 ≤ α) (hγ : 0 < γ) (hγL : γ * ‖A‖ ^ 2 ≤ 1) (u₀ uStar : ImageSpace m n) {k : ℕ}
    (hk : 1 ≤ k) :
    let ψ : ImageSpace m n → EReal := fun u ↦ ((α * isoTV m n u : ℝ) : EReal)
    tvInverseObj A b α (pgdIter (tvDataGrad A b) ψ γ u₀ k) - tvInverseObj A b α uStar ≤
      ‖u₀ - uStar‖ ^ 2 / (2 * γ * k) := by
  intro ψ
  have hrate := compositeObj_pgdIter_sub_le (isProper_mul_isoTV_ereal m n α)
    (lowerSemicontinuous_mul_isoTV_ereal m n α) (convex_epigraph_mul_isoTV_ereal hα)
    (convexOn_tvDataFidelity A b) (hasLipschitzGrad_tvDataFidelity A b) hγ hγL u₀
    (z := uStar) (EReal.coe_ne_top _) hk
  rwa [compositeObj_tvDataFidelity_eq, compositeObj_tvDataFidelity_eq] at hrate

/-- Sublinear `O(1 / k ^ 2)` objective convergence of FISTA (`fistaIterX`) on `tvInverseObj`
for `0 ≤ α`, `0 < γ` with `γ * ‖A‖ ^ 2 ≤ 1`, and global minimizer `uStar`. -/
theorem tvInverseObj_fistaIter_sub_le {m n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] (A : ImageSpace m n →L[ℝ] Y) (b : Y) {α γ : ℝ}
    (hα : 0 ≤ α) (hγ : 0 < γ) (hγL : γ * ‖A‖ ^ 2 ≤ 1) {uStar : ImageSpace m n}
    (huStar : IsMinOn (tvInverseObj A b α) Set.univ uStar) (u₀ : ImageSpace m n) {k : ℕ}
    (hk : 1 ≤ k) :
    let ψ : ImageSpace m n → EReal := fun u ↦ ((α * isoTV m n u : ℝ) : EReal)
    tvInverseObj A b α (fistaIterX (tvDataGrad A b) ψ γ u₀ k) - tvInverseObj A b α uStar ≤
      2 * ‖u₀ - uStar‖ ^ 2 / (γ * ((k : ℝ) + 1) ^ 2) := by
  intro ψ
  have hmin : IsCompositeMinimizer (tvDataFidelity A b) ψ uStar := isCompositeMinimizer_iff.2
    fun v ↦ by
      rw [erealCompositeObj_tvDataFidelity_eq, erealCompositeObj_tvDataFidelity_eq,
        EReal.coe_le_coe_iff]
      exact isMinOn_univ_iff.1 huStar v
  have hrate := fistaIter_sub_le_div_sq (isProper_mul_isoTV_ereal m n α)
    (lowerSemicontinuous_mul_isoTV_ereal m n α) (convex_epigraph_mul_isoTV_ereal hα)
    (convexOn_tvDataFidelity A b) (hasLipschitzGrad_tvDataFidelity A b) hγ hγL hmin u₀ hk
  rwa [compositeObj_tvDataFidelity_eq, compositeObj_tvDataFidelity_eq] at hrate

/-- Linear ProxSkip Lyapunov convergence on `tvInverseObj A b α` when `A` is bounded below
(`∀ u, μ * ‖u‖ ^ 2 ≤ ‖A u‖ ^ 2` with `0 < μ`). -/
theorem tvInverseObj_proxSkip_linear_rate {m n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] (A : ImageSpace m n →L[ℝ] Y) (b : Y)
    {α μ γ p : ℝ} (hα : 0 ≤ α) (hμ : 0 < μ)
    (hbound : ∀ u : ImageSpace m n, μ * ‖u‖ ^ 2 ≤ ‖A u‖ ^ 2)
    {Ω₀ : Type*} [mΩ₀ : MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    (R : ProxSkipTrajectory (tvDataGrad A b) (fun u ↦ ((α * isoTV m n u : ℝ) : EReal)) γ p μ₀)
    {uStar : ImageSpace m n} (huStar : IsMinOn (tvInverseObj A b α) Set.univ uStar)
    (hγ : γ ≤ 2 / (μ + ‖A‖ ^ 2)) (k : ℕ) :
    ∫ ω, proxSkipLyapunov γ p uStar (tvDataGrad A b uStar) (R.x k ω) (R.h k ω) ∂μ₀ ≤
      (max ((1 - γ * μ) ^ 2) (1 - p ^ 2)) ^ k *
        proxSkipLyapunov γ p uStar (tvDataGrad A b uStar) R.x₀ R.h₀ := by
  by_cases hsub : Subsingleton (ImageSpace m n)
  · have hzero : ∀ ω, proxSkipLyapunov γ p uStar (tvDataGrad A b uStar) (R.x k ω) (R.h k ω) = 0 :=
      fun ω ↦ by
        rw [Subsingleton.elim (R.x k ω) uStar, Subsingleton.elim (R.h k ω) (tvDataGrad A b uStar),
          proxSkipLyapunov_def, sub_self, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
          add_zero]
    simp_rw [hzero, integral_zero]
    exact mul_nonneg (pow_nonneg (le_max_of_le_left (sq_nonneg _)) _)
      (proxSkipLyapunov_nonneg _ _ _ _ _ _)
  · have hnt : Nontrivial (ImageSpace m n) := not_subsingleton_iff_nontrivial.1 hsub
    have hsc := strongConvexOn_tvDataFidelity_of_boundedBelow A b hbound
    have hsm := hasLipschitzGrad_tvDataFidelity A b
    have hL : 0 < ‖A‖ ^ 2 := hμ.trans_le (hsc.le_of_hasLipschitzGrad hsm)
    have hmin : IsMinOn (TauCeti.erealCompositeObj (tvDataFidelity A b)
        (fun u ↦ ((α * isoTV m n u : ℝ) : EReal))) Set.univ uStar :=
      isMinOn_univ_iff.2 fun v ↦ by
        rw [erealCompositeObj_tvDataFidelity_eq, erealCompositeObj_tvDataFidelity_eq,
          EReal.coe_le_coe_iff]
        exact isMinOn_univ_iff.1 huStar v
    exact R.integral_proxSkipLyapunov_le hμ hL hsc hsm (isProper_mul_isoTV_ereal m n α)
      (convex_epigraph_mul_isoTV_ereal hα) (lowerSemicontinuous_mul_isoTV_ereal m n α) hmin hγ k

end TVInverseFirstOrder

/-! ### 3. Discrete 2D convolution operator for TV deblurring (Section 3.1) -/

section ConvolutionOperator

/-- Clamped integer-to-`Fin N` indexing for homogeneous Neumann boundary conditions on a
nonempty axis (`0 < N`): maps `z : ℤ` to `min (max z 0) (N - 1)`. -/
def clampIdx (N : ℕ) (hN : 0 < N) (z : ℤ) : Fin N :=
  ⟨Int.toNat (min (max z 0) ((N : ℤ) - 1)), by
    have h1 : (0 : ℤ) ≤ min (max z 0) ((N : ℤ) - 1) := le_min (le_max_right z 0) (by omega)
    have h2 : min (max z 0) ((N : ℤ) - 1) < N := (min_le_right _ _).trans_lt (by omega)
    omega⟩

/-- Defining formula for `ImagingInverse.clampIdx`. -/
theorem clampIdx_def (N : ℕ) (hN : 0 < N) (z : ℤ) :
    clampIdx N hN z = ⟨Int.toNat (min (max z 0) ((N : ℤ) - 1)), by
      have h1 : (0 : ℤ) ≤ min (max z 0) ((N : ℤ) - 1) := le_min (le_max_right z 0) (by omega)
      have h2 : min (max z 0) ((N : ℤ) - 1) < N := (min_le_right _ _).trans_lt (by omega)
      omega⟩ := rfl

/-- Integer value of `clampIdx N hN z`. -/
theorem clampIdx_coe_val (N : ℕ) (hN : 0 < N) (z : ℤ) :
    ((clampIdx N hN z).1 : ℤ) = min (max z 0) ((N : ℤ) - 1) :=
  Int.toNat_of_nonneg (le_min (le_max_right z 0) (by omega))

/-- Inside `{0, ..., N - 1}`, `clampIdx` acts as the identity on `Fin N`. -/
@[simp, grind =]
theorem clampIdx_natCast {N : ℕ} (hN : 0 < N) (i : Fin N) :
    clampIdx N hN (i.1 : ℤ) = i :=
  Fin.ext (by have hv := clampIdx_coe_val N hN (i.1 : ℤ); have hi := i.isLt; omega)

private def shiftClampOp (m n : ℕ) (s : ℤ × ℤ) : ImageSpace m n →L[ℝ] ImageSpace m n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 fun p : Fin m × Fin n ↦
        u (clampIdx m (Nat.zero_lt_of_lt p.1.isLt) ((p.1.1 : ℤ) - s.1),
           clampIdx n (Nat.zero_lt_of_lt p.2.isLt) ((p.2.1 : ℤ) - s.2))
      map_add' := fun u v ↦ by ext p; simp
      map_smul' := fun c u ↦ by ext p; simp }

private lemma shiftClampOp_apply {m n : ℕ} (s : ℤ × ℤ) (u : ImageSpace m n) (p : Fin m × Fin n) :
    shiftClampOp m n s u p =
      u (clampIdx m (Nat.zero_lt_of_lt p.1.isLt) ((p.1.1 : ℤ) - s.1),
         clampIdx n (Nat.zero_lt_of_lt p.2.isLt) ((p.2.1 : ℤ) - s.2)) := rfl

private lemma card_filter_clampIdx_le {N : ℕ} (hN : 0 < N) (z : ℤ) (i₀ : Fin N) :
    (Finset.univ.filter fun i : Fin N ↦ clampIdx N hN ((i.1 : ℤ) - z) = i₀).card ≤
      z.natAbs + 1 := by
  let S := Finset.univ.filter fun i : Fin N ↦ clampIdx N hN ((i.1 : ℤ) - z) = i₀
  have hval : ∀ i ∈ S, ((clampIdx N hN ((i.1 : ℤ) - z)).1 : ℤ) = i₀.1 := fun i hi ↦ by
    rw [(Finset.mem_filter.1 hi).2]
  by_cases hi0 : i₀.1 = 0
  · have hcard : S.card ≤ (Finset.range (z.natAbs + 1)).card :=
      Finset.card_le_card_of_injOn (fun i : Fin N ↦ i.1) (fun i hi ↦ by
        have hv := hval i hi; rw [clampIdx_coe_val, hi0, Nat.cast_zero] at hv
        simp only [Finset.mem_coe, Finset.mem_range]
        by_cases hN1 : N = 1
        · have := i.isLt; omega
        · have : max ((i.1 : ℤ) - z) 0 ≤ 0 := by omega
          omega) (fun _ _ _ _ h ↦ Fin.ext h)
    simpa only [Finset.card_range] using hcard
  · by_cases hiN : i₀.1 + 1 = N
    · have hcard : S.card ≤ (Finset.range (z.natAbs + 1)).card :=
        Finset.card_le_card_of_injOn (fun i : Fin N ↦ N - 1 - i.1) (fun i hi ↦ by
          have hv := hval i hi; rw [clampIdx_coe_val, show (i₀.1 : ℤ) = (N : ℤ) - 1 by omega] at hv
          have : (N : ℤ) - 1 ≤ max ((i.1 : ℤ) - z) 0 := by omega
          simp only [Finset.mem_coe, Finset.mem_range]; omega)
          (fun i₁ _ i₂ _ h ↦ Fin.ext (by
            dsimp only at h; have := i₁.isLt; have := i₂.isLt; omega))
      simpa only [Finset.card_range] using hcard
    · refine (Finset.card_le_one.2 fun i₁ hi₁ i₂ hi₂ ↦ ?_).trans (Nat.le_add_left 1 z.natAbs)
      have hv1 := hval i₁ hi₁; have hv2 := hval i₂ hi₂
      rw [clampIdx_coe_val] at hv1 hv2; exact Fin.ext (by omega)

private lemma norm_shiftClampOp_sq_le (m n : ℕ) (s : ℤ × ℤ) (u : ImageSpace m n) :
    ‖shiftClampOp m n s u‖ ^ 2 ≤ (((s.1.natAbs + 1) * (s.2.natAbs + 1) : ℕ) : ℝ) * ‖u‖ ^ 2 := by
  let f : Fin m × Fin n → Fin m × Fin n := fun p ↦
    (clampIdx m (Nat.zero_lt_of_lt p.1.isLt) ((p.1.1 : ℤ) - s.1),
     clampIdx n (Nat.zero_lt_of_lt p.2.isLt) ((p.2.1 : ℤ) - s.2))
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  have hfib := Fintype.sum_fiberwise f (fun p ↦ u (f p) ^ 2)
  rw [Finset.sum_congr rfl fun p (_ : p ∈ Finset.univ) ↦ by rw [shiftClampOp_apply], ← hfib]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  have hinner : ∑ p : {x : Fin m × Fin n // f x = q}, u (f p.1) ^ 2 =
      ((Finset.univ.filter fun p : Fin m × Fin n ↦ f p = q).card : ℝ) * u q ^ 2 := by
    rw [Finset.sum_congr rfl fun (p : {x : Fin m × Fin n // f x = q}) _ ↦ by rw [p.2],
      Finset.sum_const, Finset.card_univ, Fintype.card_subtype, nsmul_eq_mul]
  rw [hinner]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _); norm_cast
  let S₁ := Finset.univ.filter fun i : Fin m ↦
    clampIdx m (Nat.zero_lt_of_lt q.1.isLt) ((i.1 : ℤ) - s.1) = q.1
  let S₂ := Finset.univ.filter fun j : Fin n ↦
    clampIdx n (Nat.zero_lt_of_lt q.2.isLt) ((j.1 : ℤ) - s.2) = q.2
  have hprod_sub : Finset.univ.filter (fun p : Fin m × Fin n ↦ f p = q) ⊆ S₁ ×ˢ S₂ := fun p hp ↦ by
    have hfq := (Finset.mem_filter.1 hp).2
    exact Finset.mem_product.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [f] using congrArg Prod.fst hfq⟩,
       Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [f] using congrArg Prod.snd hfq⟩⟩
  exact (Finset.card_le_card hprod_sub).trans
    ((Finset.card_product S₁ S₂).trans_le
      (Nat.mul_le_mul (card_filter_clampIdx_le _ s.1 q.1) (card_filter_clampIdx_le _ s.2 q.2)))

/-- Discrete 2D spatial convolution linear operator `conv2DOp k supp : ImageSpace m n →L[ℝ]
ImageSpace m n` with kernel `k : ℤ × ℤ → ℝ`, finite stencil support `supp`, and homogeneous
Neumann (clamped) boundary indexing. -/
def conv2DOp {m n : ℕ} (k : ℤ × ℤ → ℝ) (supp : Finset (ℤ × ℤ)) :
    ImageSpace m n →L[ℝ] ImageSpace m n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 fun p : Fin m × Fin n ↦ ∑ s ∈ supp,
        k s * u (clampIdx m (Nat.zero_lt_of_lt p.1.isLt) ((p.1.1 : ℤ) - s.1),
                 clampIdx n (Nat.zero_lt_of_lt p.2.isLt) ((p.2.1 : ℤ) - s.2))
      map_add' := fun u v ↦ by ext p; simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        ext p; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }

/-- Defining formula for `ImagingInverse.conv2DOp`. -/
theorem conv2DOp_def {m n : ℕ} (k : ℤ × ℤ → ℝ) (supp : Finset (ℤ × ℤ)) (u : ImageSpace m n) :
    conv2DOp k supp u = WithLp.toLp 2 fun p : Fin m × Fin n ↦ ∑ s ∈ supp,
      k s * u (clampIdx m (Nat.zero_lt_of_lt p.1.isLt) ((p.1.1 : ℤ) - s.1),
               clampIdx n (Nat.zero_lt_of_lt p.2.isLt) ((p.2.1 : ℤ) - s.2)) := rfl

/-- Pixel evaluation of `conv2DOp`. -/
@[simp, grind =]
theorem conv2DOp_apply {m n : ℕ} (k : ℤ × ℤ → ℝ) (supp : Finset (ℤ × ℤ)) (u : ImageSpace m n)
    (p : Fin m × Fin n) :
    conv2DOp k supp u p = ∑ s ∈ supp,
      k s * u (clampIdx m (Nat.zero_lt_of_lt p.1.isLt) ((p.1.1 : ℤ) - s.1),
               clampIdx n (Nat.zero_lt_of_lt p.2.isLt) ((p.2.1 : ℤ) - s.2)) := rfl

/-- Action of `conv2DOp k supp` on a constant image `constImage m n c`: scales the constant by
the kernel sum `∑ s ∈ supp, k s`. -/
theorem conv2DOp_constImage {m n : ℕ} (k : ℤ × ℤ → ℝ) (supp : Finset (ℤ × ℤ)) (c : ℝ) :
    conv2DOp k supp (constImage m n c) = constImage m n ((∑ s ∈ supp, k s) * c) := by
  ext p; simp only [conv2DOp_apply, constImage_apply, Finset.sum_mul]

/-- Nonvanishing of `conv2DOp k supp (constImage m n c)` on nonempty grids whenever
`∑ s ∈ supp, k s ≠ 0` and `c ≠ 0`. -/
theorem conv2DOp_constImage_ne_zero {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (k : ℤ × ℤ → ℝ)
    (supp : Finset (ℤ × ℤ)) (hk : ∑ s ∈ supp, k s ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    conv2DOp k supp (constImage m n c) ≠ 0 := by
  rw [conv2DOp_constImage]; intro h0
  have hp := congrArg (fun w : ImageSpace m n ↦ w (⟨0, hm⟩, ⟨0, hn⟩)) h0
  simp only [constImage_apply, PiLp.zero_apply, mul_eq_zero] at hp; exact hp.elim hk hc

/-- Dimension-independent operator-norm bound for `conv2DOp k supp`:
`‖conv2DOp k supp‖ ≤ ∑ s ∈ supp, |k s| * √((s.1.natAbs + 1) * (s.2.natAbs + 1))`. -/
theorem norm_conv2DOp_le {m n : ℕ} (k : ℤ × ℤ → ℝ) (supp : Finset (ℤ × ℤ)) :
    ‖conv2DOp (m := m) (n := n) k supp‖ ≤
      ∑ s ∈ supp, |k s| * Real.sqrt (((s.1.natAbs + 1) * (s.2.natAbs + 1) : ℕ) : ℝ) := by
  have hsum_op : conv2DOp (m := m) (n := n) k supp = ∑ s ∈ supp, k s • shiftClampOp m n s := by
    ext u p
    rw [conv2DOp_apply, FunLike.coe_sum, Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun s _ ↦ by simp [shiftClampOp_apply]
  rw [hsum_op]
  refine (norm_sum_le supp _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    fun u ↦ ?_) (abs_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    (by rw [mul_pow, Real.sq_sqrt (by positivity)]; exact norm_shiftClampOp_sq_le m n s u)

/-- Global minimizer existence for TV deblurring with
`conv2DOp k supp` whenever `0 < m`, `0 < n`, `0 < α`, and `∑ s ∈ supp, k s ≠ 0`. -/
theorem exists_isMinOn_tvInverseObj_conv2DOp {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (k : ℤ × ℤ → ℝ) (supp : Finset (ℤ × ℤ)) (hk : ∑ s ∈ supp, k s ≠ 0)
    (b : ImageSpace m n) {α : ℝ} (hα : 0 < α) :
    ∃ uStar : ImageSpace m n, IsMinOn (tvInverseObj (conv2DOp k supp) b α) Set.univ uStar :=
  exists_isMinOn_tvInverseObj hm hn (conv2DOp k supp) b hα
    (conv2DOp_constImage_ne_zero hm hn k supp hk one_ne_zero)

end ConvolutionOperator

/-! ### 4. Discrete Radon / ray-sum forward operator for TV tomography (Section 3.3) -/

section RaySumOperator

/-- Discrete Radon / ray-sum tomographic forward operator
`raySumOp W u r = ∑ p, W r p * u p`. -/
def raySumOp {m n M : ℕ} (W : Fin M → Fin m × Fin n → ℝ) :
    ImageSpace m n →L[ℝ] EuclideanSpace ℝ (Fin M) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 (fun r : Fin M ↦ ∑ p : Fin m × Fin n, W r p * u p)
      map_add' := fun u v ↦ by ext r; simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        ext r; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }

/-- Defining formula for `ImagingInverse.raySumOp`. -/
theorem raySumOp_def {m n M : ℕ} (W : Fin M → Fin m × Fin n → ℝ) (u : ImageSpace m n) :
    raySumOp W u = WithLp.toLp 2 (fun r : Fin M ↦ ∑ p : Fin m × Fin n, W r p * u p) := rfl

/-- Ray evaluation of `raySumOp W`. -/
@[simp, grind =]
theorem raySumOp_apply {m n M : ℕ} (W : Fin M → Fin m × Fin n → ℝ) (u : ImageSpace m n)
    (r : Fin M) : raySumOp W u r = ∑ p : Fin m × Fin n, W r p * u p := rfl

/-- Explicit backprojection formula for `(raySumOp W).adjoint`. -/
@[simp, grind =]
theorem raySumOp_adjoint_apply {m n M : ℕ} (W : Fin M → Fin m × Fin n → ℝ)
    (v : EuclideanSpace ℝ (Fin M)) (p : Fin m × Fin n) :
    (raySumOp W).adjoint v p = ∑ r : Fin M, W r p * v r := by
  have hadj : (raySumOp W).adjoint v =
      WithLp.toLp 2 (fun q : Fin m × Fin n ↦ ∑ r : Fin M, W r q * v r) :=
    ext_inner_left ℝ fun u ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
      simp only [raySumOp_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hadj]

/-- Nonvanishing of `raySumOp W (constImage m n 1)` when the ray-sum weights `W` are
everywhere nonnegative and strictly positive at some `(r, p)`. -/
theorem raySumOp_constImage_ne_zero {m n M : ℕ} (W : Fin M → Fin m × Fin n → ℝ)
    (hW_nonneg : ∀ r p, 0 ≤ W r p) (hW_pos : ∃ r p, 0 < W r p) :
    raySumOp W (constImage m n 1) ≠ 0 := by
  obtain ⟨r₀, p₀, hrp⟩ := hW_pos; intro h0
  have hval : raySumOp W (constImage m n 1) r₀ = 0 := by rw [h0]; rfl
  rw [raySumOp_apply] at hval; simp only [constImage_apply, mul_one] at hval
  linarith [Finset.single_le_sum (fun p _ ↦ hW_nonneg r₀ p) (Finset.mem_univ p₀)]

/-- Frobenius squared operator-norm bound `‖raySumOp W‖ ^ 2 ≤ ∑ r, ∑ p, W r p ^ 2`. -/
theorem norm_raySumOp_sq_le {m n M : ℕ} (W : Fin M → Fin m × Fin n → ℝ) :
    ‖raySumOp W‖ ^ 2 ≤ ∑ r : Fin M, ∑ p : Fin m × Fin n, W r p ^ 2 := by
  have hnn : 0 ≤ ∑ r : Fin M, ∑ p : Fin m × Fin n, W r p ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hop := ContinuousLinearMap.opNorm_le_bound (raySumOp W) (Real.sqrt_nonneg _) fun u ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp <| by
      rw [mul_pow, Real.sq_sqrt hnn, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
      exact Finset.sum_le_sum fun r _ ↦ by
        simpa only [raySumOp_apply] using
          Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m × Fin n)) (W r) u
  simpa only [Real.sq_sqrt hnn] using pow_le_pow_left₀ (norm_nonneg _) hop 2

/-- Global minimizer existence for nonnegative TV tomography
with `raySumOp W` whenever `W` is nonnegative and has at least one strictly positive weight. -/
theorem exists_isMinOn_tvInverseObj_nonneg_raySumOp {m n M : ℕ} (W : Fin M → Fin m × Fin n → ℝ)
    (hW_nonneg : ∀ r p, 0 ≤ W r p) (hW_pos : ∃ r p, 0 < W r p)
    (b : EuclideanSpace ℝ (Fin M)) {α : ℝ} (hα : 0 < α) :
    ∃ uStar ∈ nonnegOrthant m n,
      IsMinOn (tvInverseObj (raySumOp W) b α) (nonnegOrthant m n) uStar := by
  rcases hW_pos with ⟨r₀, p₀, hrp⟩
  exact exists_isMinOn_tvInverseObj_nonneg (Nat.zero_lt_of_lt p₀.1.isLt)
    (Nat.zero_lt_of_lt p₀.2.isLt) (raySumOp W) b hα
    (raySumOp_constImage_ne_zero W hW_nonneg ⟨r₀, p₀, hrp⟩)

end RaySumOperator

/-! ### 5. Inexact TV proximal subproblem and duality-gap error bounds (Section 3.1) -/

section InexactTVProximal

/-- Primal ROF optimality equivalence for the scaled TV proximal operator at step `1`: for `0 ≤ ω`,
`uStar = TauCeti.proximalMap (fun u ↦ (ω * isoTV m n u : EReal)) 1 v` iff `uStar` minimizes
`primalROF v ω` on `Set.univ`. -/
theorem eq_proximalMap_isoTV_iff_isMinOn_primalROF {m n : ℕ} {v : ImageSpace m n} {ω : ℝ}
    (hω : 0 ≤ ω) (uStar : ImageSpace m n) :
    uStar = TauCeti.proximalMap (fun u ↦ (ω * isoTV m n u : EReal)) 1 v ↔
      IsMinOn (primalROF v ω) Set.univ uStar := by
  rw [show (fun u : ImageSpace m n ↦ (ω * isoTV m n u : EReal)) =
    fun u ↦ ((ω * isoTV m n u : ℝ) : EReal) from funext fun _ ↦ (EReal.coe_mul ω _).symm]
  have hiff := @isProxMinimizer_iff_eq_proximalMap (ImageSpace m n) _ _ _
    (fun u ↦ ((ω * isoTV m n u : ℝ) : EReal)) (isProper_mul_isoTV_ereal m n ω)
    (convex_epigraph_mul_isoTV_ereal hω) (lowerSemicontinuous_mul_isoTV_ereal m n ω) 1
    zero_lt_one v uStar
  rw [Real.toNNReal_one] at hiff
  rw [← hiff, isProxMinimizer_iff, isMinOn_univ_iff]
  refine forall_congr' fun w ↦ ?_
  have h1 (z : ImageSpace m n) :
      (((1 / 2 : ℝ) * ‖z - v‖ ^ 2 : ℝ) : EReal) +
          ((1 : ℝ) : EReal) * ((ω * isoTV m n z : ℝ) : EReal) =
        ((primalROF v ω z : ℝ) : EReal) := by
    rw [EReal.coe_one, one_mul, ← EReal.coe_add, primalROF_def]
  rw [h1 uStar, h1 w, EReal.coe_le_coe_iff]

/-- Scaling equivalence for the isotropic TV proximal operator: for `0 < γ` and `0 ≤ α`,
`prox_{γ (α TV)}(v) = prox_{(γ α) TV}(v)`. -/
theorem proximalMap_mul_isoTV_eq_one {m n : ℕ} {γ α : ℝ} (hγ : 0 < γ) (hα : 0 ≤ α)
    (v : ImageSpace m n) :
    TauCeti.proximalMap (fun u ↦ (α * isoTV m n u : EReal)) (Real.toNNReal γ) v =
      TauCeti.proximalMap (fun u ↦ ((γ * α) * isoTV m n u : EReal)) 1 v := by
  let uStar := TauCeti.proximalMap (fun u ↦ ((γ * α) * isoTV m n u : EReal)) 1 v
  have hmin := (eq_proximalMap_isoTV_iff_isMinOn_primalROF (mul_nonneg hγ.le hα) uStar).1 rfl
  rw [show (fun u : ImageSpace m n ↦ (α * isoTV m n u : EReal)) =
    fun u ↦ ((α * isoTV m n u : ℝ) : EReal) from funext fun _ ↦ (EReal.coe_mul α _).symm]
  refine ((isProxMinimizer_iff_eq_proximalMap (isProper_mul_isoTV_ereal m n α)
    (convex_epigraph_mul_isoTV_ereal hα) (lowerSemicontinuous_mul_isoTV_ereal m n α) hγ v
    uStar).1 (isProxMinimizer_iff.2 fun w ↦ ?_)).symm
  have h1 (z : ImageSpace m n) :
      (((1 / 2 : ℝ) * ‖z - v‖ ^ 2 : ℝ) : EReal) + (γ : EReal) * ((α * isoTV m n z : ℝ) : EReal) =
        ((primalROF v (γ * α) z : ℝ) : EReal) := by
    rw [← EReal.coe_mul, ← EReal.coe_add, primalROF_def, mul_assoc]
  rw [h1 uStar, h1 w, EReal.coe_le_coe_iff]; exact isMinOn_univ_iff.1 hmin w

/-- **Exact TV proximal operator via Dual-ROF:** for `0 ≤ ω`,
the exact proximal map `TauCeti.proximalMap (fun u ↦ (ω * isoTV m n u : EReal)) 1 v` equals
`v + divNeumann m n qStar` for any constrained minimizer `qStar ∈ dualBall m n ω` of
`dualROFObj v`. -/
theorem proximalMap_isoTV_eq_add_divNeumann {m n : ℕ} {v : ImageSpace m n} {ω : ℝ}
    (hω : 0 ≤ ω) {qStar : DualFieldSpace m n} (hqStar_mem : qStar ∈ dualBall m n ω)
    (hqStar : IsMinOn (dualROFObj v) (dualBall m n ω) qStar) :
    TauCeti.proximalMap (fun u ↦ (ω * isoTV m n u : EReal)) 1 v = v + divNeumann m n qStar :=
  (dualROF_strong_duality hω ((eq_proximalMap_isoTV_iff_isMinOn_primalROF hω _).1 rfl)
    hqStar_mem hqStar).1

/-- **Inexact TV proximal duality-gap and dual-suboptimality error bounds:** for `0 ≤ ω`,
input `v`, exact proximal point `uStar`, dual minimizer
`qStar ∈ dualBall m n ω` of `dualROFObj v`, and any dual-feasible iterate
`qApprox ∈ dualBall m n ω`, the primal candidate `uApprox = v + divNeumann m n qApprox` satisfies
both the computable primal–dual gap bound and the dual objective suboptimality bound. -/
theorem inexact_tvProx_error_bound {m n : ℕ} {v : ImageSpace m n} {ω : ℝ} (hω : 0 ≤ ω)
    {qStar : DualFieldSpace m n} (hqStar_mem : qStar ∈ dualBall m n ω)
    (hqStar : IsMinOn (dualROFObj v) (dualBall m n ω) qStar)
    {qApprox : DualFieldSpace m n} (hqApprox : qApprox ∈ dualBall m n ω) :
    let uStar := TauCeti.proximalMap (fun u ↦ (ω * isoTV m n u : EReal)) 1 v
    let uApprox := v + divNeumann m n qApprox
    1 / 2 * ‖uApprox - uStar‖ ^ 2 ≤ primalROF v ω uApprox + dualROFObj v qApprox - ‖v‖ ^ 2 ∧
      1 / 2 * ‖uApprox - uStar‖ ^ 2 ≤ dualROFObj v qApprox - dualROFObj v qStar := by
  intro uStar uApprox
  have hu := (eq_proximalMap_isoTV_iff_isMinOn_primalROF hω uStar).1 rfl
  exact ⟨primalROF_duality_gap_bound hω hu uApprox hqApprox,
    half_norm_add_div_sub_le_dualROFObj_sub hω hu hqStar_mem hqStar hqApprox⟩

/-- **`O(1 / k)` inner ProjGD error bound for the TV proximal operator:**
running `k ≥ 1` steps of Dual-ROF Projected Gradient Descent with `0 < γ_in ≤ 1 / 8` from any
warm-start `q₀` yields `qApprox ∈ dualBall m n ω` with
`1 / 2 * ‖(v + divNeumann m n qApprox) - uStar‖ ^ 2 ≤ ‖q₀ - qStar‖ ^ 2 / (2 * γ_in * k)`. -/
theorem inexact_tvProx_inner_projGD_bound {m n : ℕ} {v : ImageSpace m n} {ω γ_in : ℝ}
    (hω : 0 ≤ ω) (hγ_pos : 0 < γ_in) (hγ_le : γ_in ≤ 1 / 8)
    {qStar : DualFieldSpace m n} (hqStar_mem : qStar ∈ dualBall m n ω)
    (hqStar : IsMinOn (dualROFObj v) (dualBall m n ω) qStar)
    (q₀ : DualFieldSpace m n) {k : ℕ} (hk : 1 ≤ k) :
    let uStar := TauCeti.proximalMap (fun u ↦ (ω * isoTV m n u : EReal)) 1 v
    let qApprox := pgdIter (dualROFGrad v) (TauCeti.erealIndicator (dualBall m n ω)) γ_in q₀ k
    qApprox ∈ dualBall m n ω ∧
      1 / 2 * ‖(v + divNeumann m n qApprox) - uStar‖ ^ 2 ≤
        ‖q₀ - qStar‖ ^ 2 / (2 * γ_in * k) := by
  intro uStar qApprox
  obtain ⟨hmem, hrate, herr⟩ := dualROFObj_projGD_sub_le hω hγ_pos hγ_le
    ((eq_proximalMap_isoTV_iff_isMinOn_primalROF hω uStar).1 rfl) hqStar_mem hqStar q₀ hk
  exact ⟨hmem, herr.trans hrate⟩

/-- **`O(1 / (k + 1) ^ 2)` inner AProjGD / FISTA error bound for the TV proximal operator:**
running `k ≥ 1` steps of accelerated projected gradient descent
(`fistaIterX`) on Dual-ROF with `0 < γ_in ≤ 1 / 8` from warm-start `q₀` yields
`qApprox ∈ dualBall m n ω` with
`1 / 2 * ‖(v + divNeumann m n qApprox) - uStar‖ ^ 2 ≤
  2 * ‖q₀ - qStar‖ ^ 2 / (γ_in * (k + 1) ^ 2)`. -/
theorem inexact_tvProx_inner_fista_bound {m n : ℕ} {v : ImageSpace m n} {ω γ_in : ℝ}
    (hω : 0 ≤ ω) (hγ_pos : 0 < γ_in) (hγ_le : γ_in ≤ 1 / 8)
    {qStar : DualFieldSpace m n} (hqStar_mem : qStar ∈ dualBall m n ω)
    (hqStar : IsMinOn (dualROFObj v) (dualBall m n ω) qStar)
    (q₀ : DualFieldSpace m n) {k : ℕ} (hk : 1 ≤ k) :
    let uStar := TauCeti.proximalMap (fun u ↦ (ω * isoTV m n u : EReal)) 1 v
    let qApprox := fistaIterX (dualROFGrad v) (TauCeti.erealIndicator (dualBall m n ω)) γ_in q₀ k
    qApprox ∈ dualBall m n ω ∧
      1 / 2 * ‖(v + divNeumann m n qApprox) - uStar‖ ^ 2 ≤
        2 * ‖q₀ - qStar‖ ^ 2 / (γ_in * ((k : ℝ) + 1) ^ 2) := by
  intro uStar qApprox
  have hu := (eq_proximalMap_isoTV_iff_isMinOn_primalROF hω uStar).1 rfl
  have hmem : qApprox ∈ dualBall m n ω := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk; dsimp only [qApprox]
    rw [fistaIterX_succ _ _ hγ_pos.le, pgdStep_def,
      proximalMap_erealIndicator_dualBall_eq_projL2InfBall hω (Real.toNNReal_pos.2 hγ_pos)]
    exact mem_dualBall_projL2InfBall hω _
  have hcomp_min : IsCompositeMinimizer (dualROFObj v)
      (TauCeti.erealIndicator (dualBall m n ω)) qStar := isCompositeMinimizer_iff.2 fun q ↦ by
    by_cases hq : q ∈ dualBall m n ω
    · rw [TauCeti.erealCompositeObj_def, TauCeti.erealCompositeObj_def,
        TauCeti.erealIndicator_of_mem hqStar_mem, TauCeti.erealIndicator_of_mem hq,
        add_zero, add_zero, EReal.coe_le_coe_iff]; exact hqStar hq
    · rw [TauCeti.erealCompositeObj_def (dualROFObj v) _ q,
        TauCeti.erealIndicator_of_notMem hq, EReal.coe_add_top]; exact le_top
  have hrate := fistaIter_sub_le_div_sq (isProper_erealIndicator_dualBall hω)
    (lowerSemicontinuous_erealIndicator_dualBall m n ω)
    (convex_epigraph_erealIndicator_dualBall m n ω) (convexOn_dualROFObj v)
    (hasLipschitzGrad_dualROFObj_eight v) hγ_pos (by linarith : γ_in * 8 ≤ 1) hcomp_min q₀ hk
  have hce (q : DualFieldSpace m n) (hq : q ∈ dualBall m n ω) :
      TauCeti.compositeObj (dualROFObj v) (TauCeti.erealIndicator (dualBall m n ω)) q =
        dualROFObj v q := by
    rw [TauCeti.compositeObj_def, TauCeti.erealIndicator_of_mem hq, EReal.toReal_zero, add_zero]
  rw [hce qApprox hmem, hce qStar hqStar_mem] at hrate
  exact ⟨hmem, (half_norm_add_div_sub_le_dualROFObj_sub hω hu hqStar_mem hqStar hmem).trans hrate⟩

end InexactTVProximal

/-! ### 6. Unified FBS & PDHG equivalence (line 581) and saddle-point existence -/

section UnifiedFBSPDHG

private lemma ereal_tv_constraint_eq_of_mem {m n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] (A : ImageSpace m n →L[ℝ] Y) (b : Y) (α : ℝ)
    {S : Set (ImageSpace m n)} {u : ImageSpace m n} (hu : u ∈ S) :
    TauCeti.erealCompositeObj (tvDataFidelity A b)
        (fun v ↦ ((α * isoTV m n v : ℝ) : EReal) + TauCeti.erealIndicator S v) u =
      ((tvInverseObj A b α u : ℝ) : EReal) := by
  rw [TauCeti.erealCompositeObj_def, TauCeti.erealIndicator_of_mem hu, add_zero,
    ← EReal.coe_add, tvInverseObj_eq_tvDataFidelity_add]

private lemma ereal_tv_constraint_eq_of_notMem {m n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] (A : ImageSpace m n →L[ℝ] Y) (b : Y) (α : ℝ)
    {S : Set (ImageSpace m n)} {u : ImageSpace m n} (hu : u ∉ S) :
    TauCeti.erealCompositeObj (tvDataFidelity A b)
        (fun v ↦ ((α * isoTV m n v : ℝ) : EReal) + TauCeti.erealIndicator S v) u = ⊤ := by
  rw [TauCeti.erealCompositeObj_def, TauCeti.erealIndicator_of_notMem hu,
    EReal.coe_add_top, EReal.coe_add_top]

private lemma pdObj_implicit_tv_eq {m n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] (A : ImageSpace m n →L[ℝ] Y) (b : Y) (α : ℝ)
    (S : Set (ImageSpace m n)) (u : ImageSpace m n) :
    pdObj A (fun z ↦ (halfNormSqSub b z : EReal))
        (fun v ↦ ((α * isoTV m n v : ℝ) : EReal) + TauCeti.erealIndicator S v) u =
      TauCeti.erealCompositeObj (tvDataFidelity A b)
        (fun v ↦ ((α * isoTV m n v : ℝ) : EReal) + TauCeti.erealIndicator S v) u := by
  rw [pdObj_def, TauCeti.erealCompositeObj_def, halfNormSqSub_def, tvDataFidelity_def]

/-- **Unified optimality equivalence across constrained `tvInverseObj`, FBS composite,
implicit PDHG, and explicit PDHG formulations:** for any nonempty constraint set
`S ⊆ ImageSpace m n` (such as `Set.univ` or `nonnegOrthant m n`), all four formulations share
identical global minimizers. -/
theorem isMinOn_tvInverseObj_iff_composite_and_pdhg {m n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (A : ImageSpace m n →L[ℝ] Y) (b : Y) (α : ℝ)
    {S : Set (ImageSpace m n)} (hS : S.Nonempty) (uStar : ImageSpace m n) :
    let ψ := fun v : ImageSpace m n ↦ ((α * isoTV m n v : ℝ) : EReal) + TauCeti.erealIndicator S v
    let h1 := uStar ∈ S ∧ IsMinOn (tvInverseObj A b α) S uStar
    let h2 := IsCompositeMinimizer (tvDataFidelity A b) ψ uStar
    let h3 := IsMinOn (pdObj A (fun z ↦ (halfNormSqSub b z : EReal)) ψ) Set.univ uStar
    let h4 := IsMinOn (pdObj (explicitBlockOp A) (explicitDataTV b α)
      (TauCeti.erealIndicator S)) Set.univ uStar
    (h1 ↔ h2) ∧ (h2 ↔ h3) ∧ (h3 ↔ h4) := by
  intro ψ h1 h2 h3 h4
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [h1, h2]; rw [isCompositeMinimizer_iff]; constructor
    · rintro ⟨huS, hmin⟩ v; rw [ereal_tv_constraint_eq_of_mem A b α huS]
      by_cases hv : v ∈ S
      · rw [ereal_tv_constraint_eq_of_mem A b α hv, EReal.coe_le_coe_iff]; exact hmin hv
      · rw [ereal_tv_constraint_eq_of_notMem A b α hv]; exact le_top
    · intro hmin; obtain ⟨w₀, hw₀⟩ := hS
      have huS : uStar ∈ S := by
        by_contra hnot; have hle := hmin w₀
        rw [ereal_tv_constraint_eq_of_notMem A b α hnot,
          ereal_tv_constraint_eq_of_mem A b α hw₀, top_le_iff] at hle
        exact EReal.coe_ne_top _ hle
      refine ⟨huS, fun v hv ↦ ?_⟩; have hle := hmin v
      rwa [ereal_tv_constraint_eq_of_mem A b α huS, ereal_tv_constraint_eq_of_mem A b α hv,
        EReal.coe_le_coe_iff] at hle
  · dsimp only [h2, h3]; rw [isCompositeMinimizer_iff, isMinOn_univ_iff]
    exact forall_congr' fun _ ↦ by rw [pdObj_implicit_tv_eq, pdObj_implicit_tv_eq]
  · dsimp only [h3, h4]; rw [isMinOn_univ_iff, isMinOn_univ_iff]
    exact forall_congr' fun _ ↦ by
      rw [pdObj_implicit_eq_explicit A b α (TauCeti.erealIndicator S),
        pdObj_implicit_eq_explicit A b α (TauCeti.erealIndicator S)]

/-- Unconstrained (`S = Set.univ`) specialization of
`isMinOn_tvInverseObj_iff_composite_and_pdhg`. -/
theorem isMinOn_tvInverseObj_iff_composite_and_pdhg_univ {m n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (A : ImageSpace m n →L[ℝ] Y) (b : Y) (α : ℝ)
    (uStar : ImageSpace m n) :
    let ψ := fun v : ImageSpace m n ↦ ((α * isoTV m n v : ℝ) : EReal)
    (IsMinOn (tvInverseObj A b α) Set.univ uStar ↔
        IsCompositeMinimizer (tvDataFidelity A b) ψ uStar) ∧
      (IsCompositeMinimizer (tvDataFidelity A b) ψ uStar ↔
        IsMinOn (pdObj A (fun z ↦ (halfNormSqSub b z : EReal)) ψ) Set.univ uStar) ∧
      (IsMinOn (pdObj A (fun z ↦ (halfNormSqSub b z : EReal)) ψ) Set.univ uStar ↔
        IsMinOn (pdObj (explicitBlockOp A) (explicitDataTV b α) 0) Set.univ uStar) := by
  have heq := isMinOn_tvInverseObj_iff_composite_and_pdhg A b α ⟨0, Set.mem_univ _⟩ uStar
  dsimp only at heq
  have hψ : (fun v : ImageSpace m n ↦ ((α * isoTV m n v : ℝ) : EReal) +
      TauCeti.erealIndicator Set.univ v) = fun v ↦ ((α * isoTV m n v : ℝ) : EReal) := by
    ext v; rw [TauCeti.erealIndicator_univ, Pi.zero_apply, add_zero]
  rw [hψ, TauCeti.erealIndicator_univ] at heq
  simpa only [Set.mem_univ, true_and] using heq

/-- Nonnegative-orthant (`S = nonnegOrthant m n`) specialization of
`isMinOn_tvInverseObj_iff_composite_and_pdhg` on the nonnegative orthant. -/
theorem isMinOn_tvInverseObj_iff_composite_and_pdhg_nonneg {m n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (A : ImageSpace m n →L[ℝ] Y) (b : Y) (α : ℝ)
    (uStar : ImageSpace m n) :
    let gNN := TauCeti.erealIndicator (nonnegOrthant m n)
    let ψ := fun v : ImageSpace m n ↦ ((α * isoTV m n v : ℝ) : EReal) + gNN v
    ((uStar ∈ nonnegOrthant m n ∧ IsMinOn (tvInverseObj A b α) (nonnegOrthant m n) uStar) ↔
        IsCompositeMinimizer (tvDataFidelity A b) ψ uStar) ∧
      (IsCompositeMinimizer (tvDataFidelity A b) ψ uStar ↔
        IsMinOn (pdObj A (fun z ↦ (halfNormSqSub b z : EReal)) ψ) Set.univ uStar) ∧
      (IsMinOn (pdObj A (fun z ↦ (halfNormSqSub b z : EReal)) ψ) Set.univ uStar ↔
        IsMinOn (pdObj (explicitBlockOp A) (explicitDataTV b α) gNN) Set.univ uStar) :=
  isMinOn_tvInverseObj_iff_composite_and_pdhg A b α ⟨0, fun _ ↦ le_rfl⟩ uStar

private lemma exists_subdiff_adjoint_of_isMinOn_pdObj {X W : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (K : X →L[ℝ] W) {φ : W → ℝ} (hφ_cont : Continuous φ)
    (hf_conv : Convex ℝ {q : W × ℝ | (φ q.1 : EReal) ≤ q.2})
    (hf_lsc : LowerSemicontinuous (fun w ↦ (φ w : EReal)))
    {g : X → EReal} (hg_bot : ∀ z, g z ≠ ⊥) (hg_conv : Convex ℝ {p : X × ℝ | g p.1 ≤ p.2})
    {uStar : X} (hg_uStar : g uStar ≠ ⊤)
    (hmin_pd : IsMinOn (pdObj K (fun w ↦ (φ w : EReal)) g) Set.univ uStar) :
    ∃ yStar : W, IsLinearPrimalDualSaddle K (fun w ↦ (φ w : EReal)) g uStar yStar := by
  let f : W → EReal := fun w ↦ (φ w : EReal)
  have hf_prop : TauCeti.IsProper f := TauCeti.isProper_coe φ
  have hsum_prop : TauCeti.IsProper (fun z ↦ g z + f (K z)) :=
    TauCeti.isProper_iff.2 ⟨fun z ↦ EReal.add_ne_bot_iff.2 ⟨hg_bot z, hf_prop.ne_bot _⟩,
      uStar, EReal.add_ne_top hg_uStar (EReal.coe_ne_top _)⟩
  have hmin_swap : IsMinOn (fun z ↦ g z + f (K z)) Set.univ uStar :=
    isMinOn_univ_iff.2 fun z ↦ by
      simpa only [pdObj_def, add_comm] using isMinOn_univ_iff.1 hmin_pd z
  have hzero_sub : (0 : X) ∈ TauCeti.subdifferential (innerₗ X) (fun z ↦ g z + f (K z)) uStar :=
    (TauCeti.zero_mem_subdifferential_iff_isMinOn (innerₗ _) hsum_prop uStar).2 hmin_swap
  have hqual : ∃ x₀ : X, g x₀ ≠ ⊤ ∧ f (K x₀) ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 (K x₀), f w ≤ M := by
    have hev := (hφ_cont.tendsto (K uStar)).eventually (gt_mem_nhds (lt_add_one (φ (K uStar))))
    refine ⟨uStar, hg_uStar, EReal.coe_ne_top _, φ (K uStar) + 1, ?_⟩
    filter_upwards [hev] with w hw; exact EReal.coe_le_coe_iff.2 hw.le
  rw [TauCeti.subdifferential_innerₗ_add_comp_eq K hg_conv hf_conv hg_bot hf_prop.ne_bot
    hqual uStar] at hzero_sub
  rcases Set.mem_add.1 hzero_sub with ⟨uSub, huSub, _, ⟨yStar, hyStar, rfl⟩, hsum0⟩
  rw [eq_neg_of_add_eq_zero_left hsum0] at huSub
  exact ⟨yStar, (isLinearPrimalDualSaddle_iff_mem_subdifferential hf_prop hf_conv hf_lsc).2
    ⟨huSub, hyStar⟩⟩

/-- **Primal–dual saddle-point attainment for the explicit PDHG formulation**: for any nonempty
convex constraint set `S ⊆ ImageSpace m n` and `0 ≤ α`, every constrained minimizer `uStar ∈ S` of
`tvInverseObj A b α` admits a dual multiplier `yStar` forming a linear primal–dual saddle point
`(uStar, yStar)` of `(explicitBlockOp A, explicitDataTV b α, erealIndicator S)`. -/
theorem exists_isLinearPrimalDualSaddle_explicit_of_isMinOn {m n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (A : ImageSpace m n →L[ℝ] Y) (b : Y) {α : ℝ} (hα : 0 ≤ α)
    {S : Set (ImageSpace m n)} (hS_conv : Convex ℝ S)
    {uStar : ImageSpace m n} (huS : uStar ∈ S)
    (huMin : IsMinOn (tvInverseObj A b α) S uStar) :
    ∃ yStar : WithLp 2 (Y × DualFieldSpace m n),
      IsLinearPrimalDualSaddle (explicitBlockOp A) (explicitDataTV b α)
        (TauCeti.erealIndicator S) uStar yStar := by
  have hf_cont : Continuous (fun w : WithLp 2 (Y × DualFieldSpace m n) ↦
      halfNormSqSub b w.fst + Optimization.weightedGroupL21 α w.snd) := by
    have h1 : Continuous fun w : WithLp 2 (Y × DualFieldSpace m n) ↦ halfNormSqSub b w.fst := by
      rw [show (fun w : WithLp 2 (Y × DualFieldSpace m n) ↦ halfNormSqSub b w.fst) =
          fun w ↦ (1 / 2 : ℝ) * ‖w.fst - b‖ ^ 2 from funext fun w ↦ halfNormSqSub_def b w.fst]
      exact continuous_const.mul
        ((((WithLp.prod_continuous_ofLp 2 Y (DualFieldSpace m n)).fst).sub
          continuous_const).norm.pow 2)
    exact h1.add ((Optimization.continuous_weightedGroupL21 α).comp
      (WithLp.prod_continuous_ofLp 2 Y (DualFieldSpace m n)).snd)
  obtain ⟨h12, h23, h34⟩ := isMinOn_tvInverseObj_iff_composite_and_pdhg A b α ⟨uStar, huS⟩ uStar
  exact exists_subdiff_adjoint_of_isMinOn_pdObj (explicitBlockOp A) hf_cont
    (convex_epigraph_explicitDataTV b hα) (lowerSemicontinuous_explicitDataTV b α)
    (TauCeti.erealIndicator_ne_bot S) (TauCeti.convex_epigraph_erealIndicator_iff.2 hS_conv)
    (by rw [TauCeti.erealIndicator_of_mem huS]; exact EReal.zero_ne_top)
    (h34.1 (h23.1 (h12.1 ⟨huS, huMin⟩)))

/-- **Primal–dual saddle-point attainment for the implicit PDHG formulation**: for any nonempty
convex constraint set `S ⊆ ImageSpace m n` and `0 ≤ α`, every constrained minimizer `uStar ∈ S` of
`tvInverseObj A b α` admits `y₁Star : Y` forming a linear primal–dual saddle point of
`(A, halfNormSqSub b, α * isoTV + erealIndicator S)`. -/
theorem exists_isLinearPrimalDualSaddle_implicit_of_isMinOn {m n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (A : ImageSpace m n →L[ℝ] Y) (b : Y) {α : ℝ} (hα : 0 ≤ α)
    {S : Set (ImageSpace m n)} (hS_conv : Convex ℝ S)
    {uStar : ImageSpace m n} (huS : uStar ∈ S)
    (huMin : IsMinOn (tvInverseObj A b α) S uStar) :
    ∃ y₁Star : Y, IsLinearPrimalDualSaddle A (fun z ↦ (halfNormSqSub b z : EReal))
      (fun v ↦ ((α * isoTV m n v : ℝ) : EReal) + TauCeti.erealIndicator S v) uStar y₁Star := by
  let ψ : ImageSpace m n → EReal :=
    fun v ↦ ((α * isoTV m n v : ℝ) : EReal) + TauCeti.erealIndicator S v
  have hψ_conv : Convex ℝ {p : ImageSpace m n × ℝ | ψ p.1 ≤ p.2} := by
    intro p₁ hp₁ p₂ hp₂ a c ha hc hac; simp only [mem_ofPred_eq, ψ] at hp₁ hp₂ ⊢
    have hx₁ : p₁.1 ∈ S := by
      by_contra hnot
      rw [TauCeti.erealIndicator_of_notMem hnot, EReal.coe_add_top, top_le_iff] at hp₁
      exact EReal.coe_ne_top _ hp₁
    have hx₂ : p₂.1 ∈ S := by
      by_contra hnot
      rw [TauCeti.erealIndicator_of_notMem hnot, EReal.coe_add_top, top_le_iff] at hp₂
      exact EReal.coe_ne_top _ hp₂
    rw [TauCeti.erealIndicator_of_mem hx₁, add_zero, EReal.coe_le_coe_iff] at hp₁
    rw [TauCeti.erealIndicator_of_mem hx₂, add_zero, EReal.coe_le_coe_iff] at hp₂
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [TauCeti.erealIndicator_of_mem (hS_conv hx₁ hx₂ ha hc hac), add_zero, EReal.coe_le_coe_iff]
    have htv := ((convexOn_isoTV m n).smul hα).2 (Set.mem_univ p₁.1) (Set.mem_univ p₂.1) ha hc hac
    simp only [smul_eq_mul] at htv ⊢; nlinarith
  have hf_cont : Continuous (halfNormSqSub b) := by
    rw [show halfNormSqSub b = fun z : Y ↦ (1 / 2 : ℝ) * ‖z - b‖ ^ 2 from
      funext (halfNormSqSub_def b)]
    exact continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)
  obtain ⟨h12, h23, _⟩ := isMinOn_tvInverseObj_iff_composite_and_pdhg A b α ⟨uStar, huS⟩ uStar
  exact exists_subdiff_adjoint_of_isMinOn_pdObj A hf_cont (convex_epigraph_halfNormSqSub b)
    (lowerSemicontinuous_halfNormSqSub b)
    (fun v ↦ EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, TauCeti.erealIndicator_ne_bot S v⟩)
    hψ_conv (by rw [TauCeti.erealIndicator_of_mem huS, add_zero]; exact EReal.coe_ne_top _)
    (h23.1 (h12.1 ⟨huS, huMin⟩))

/-- **Global PDHG convergence on constrained `tvInverseObj A b α`:**
in finite-dimensional measurement space `Y`, whenever `0 < m`, `0 < n`, `0 < α`,
`A (constImage m n 1) ≠ 0`, `S` is nonempty closed convex, and
`σ * τ * ‖explicitBlockOp A‖ ^ 2 < 1`, `pdhgIter` from any `(x₀, y₀)` converges to a saddle point
`(xHat, yHat)` whose primal component `xHat ∈ S` globally minimizes `tvInverseObj A b α` on `S`. -/
theorem tendsto_pdhgIter_tvInverse_explicit {m n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (hm : 0 < m) (hn : 0 < n) (A : ImageSpace m n →L[ℝ] Y) (b : Y) {α : ℝ} (hα : 0 < α)
    (hconst : A (constImage m n 1) ≠ 0) {S : Set (ImageSpace m n)} (hS_ne : S.Nonempty)
    (hS_conv : Convex ℝ S) (hS_closed : IsClosed S) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hstep : σ * τ * ‖explicitBlockOp A‖ ^ 2 < 1)
    (x₀ : ImageSpace m n) (y₀ : WithLp 2 (Y × DualFieldSpace m n)) :
    let K := explicitBlockOp A
    let f := explicitDataTV (m := m) (n := n) b α
    let g := TauCeti.erealIndicator S
    ∃ xHat : ImageSpace m n, ∃ yHat : WithLp 2 (Y × DualFieldSpace m n),
      IsLinearPrimalDualSaddle K f g xHat yHat ∧
      xHat ∈ S ∧ IsMinOn (tvInverseObj A b α) S xHat ∧
      Tendsto (pdhgIter K f g σ τ x₀ y₀) atTop (𝓝 (xHat, yHat)) := by
  intro K f g
  obtain ⟨uStar, huS, huMin⟩ :=
    exists_isMinOn_tvInverseObj_of_isClosed hm hn A b hα hconst hS_closed hS_ne
  obtain ⟨yStar, hsad⟩ :=
    exists_isLinearPrimalDualSaddle_explicit_of_isMinOn A b hα.le hS_conv huS huMin
  have hf_prop : TauCeti.IsProper f := isProper_explicitDataTV b α
  have hf_conv : Convex ℝ {q : WithLp 2 (Y × DualFieldSpace m n) × ℝ | f q.1 ≤ q.2} :=
    convex_epigraph_explicitDataTV b hα.le
  have hf_lsc : LowerSemicontinuous f := lowerSemicontinuous_explicitDataTV b α
  have hg_prop : TauCeti.IsProper g := TauCeti.isProper_erealIndicator_iff.2 hS_ne
  obtain ⟨xHat, yHat, hsadHat, hlim⟩ := tendsto_pdhgIter hf_prop hf_conv hf_lsc hg_prop
    (TauCeti.convex_epigraph_erealIndicator_iff.2 hS_conv)
    (TauCeti.lowerSemicontinuous_erealIndicator_iff.2 hS_closed) hσ hτ hstep ⟨uStar, yStar, hsad⟩
    x₀ y₀
  have hmin_pd := hsadHat.isMinOn_primal hf_prop hf_conv hf_lsc hg_prop
  obtain ⟨h12, h23, h34⟩ := isMinOn_tvInverseObj_iff_composite_and_pdhg A b α hS_ne xHat
  obtain ⟨hxHatS, hxHatMin⟩ := h12.2 (h23.2 (h34.2 hmin_pd))
  exact ⟨xHat, yHat, hsadHat, hxHatS, hxHatMin, hlim⟩

end UnifiedFBSPDHG

/-! ### 7. Concrete `3 × 3` TV deblurring and nonnegative TV tomography benchmarks -/

section ConcreteBenchmarks3x3

/-- 5-point discrete cross blur stencil `{(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)}`. -/
def fivePointBlurSupp : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)}

/-- Defining formula for `ImagingInverse.fivePointBlurSupp`. -/
theorem fivePointBlurSupp_def :
    fivePointBlurSupp = {(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)} := rfl

/-- Normalized nonnegative 5-point blur kernel (`1 / 2` at center, `1 / 8` at the 4 neighbors). -/
def fivePointBlurKernel (s : ℤ × ℤ) : ℝ :=
  if s = (0, 0) then 1 / 2
  else if s = (1, 0) ∨ s = (-1, 0) ∨ s = (0, 1) ∨ s = (0, -1) then 1 / 8 else 0

/-- Defining formula for `ImagingInverse.fivePointBlurKernel`. -/
theorem fivePointBlurKernel_def (s : ℤ × ℤ) :
    fivePointBlurKernel s = if s = (0, 0) then 1 / 2
      else if s = (1, 0) ∨ s = (-1, 0) ∨ s = (0, 1) ∨ s = (0, -1) then 1 / 8 else 0 := rfl

private lemma sum_fivePointBlurSupp {f : ℤ × ℤ → ℝ} :
    ∑ s ∈ fivePointBlurSupp, f s =
      f (0, 0) + (f (1, 0) + (f (-1, 0) + (f (0, 1) + f (0, -1)))) := by
  have h0 : ((0, 0) : ℤ × ℤ) ∉ ({(1, 0), (-1, 0), (0, 1), (0, -1)} : Finset (ℤ × ℤ)) := by decide
  have h1 : ((1, 0) : ℤ × ℤ) ∉ ({(-1, 0), (0, 1), (0, -1)} : Finset (ℤ × ℤ)) := by decide
  have h2 : ((-1, 0) : ℤ × ℤ) ∉ ({(0, 1), (0, -1)} : Finset (ℤ × ℤ)) := by decide
  have h3 : ((0, 1) : ℤ × ℤ) ∉ ({(0, -1)} : Finset (ℤ × ℤ)) := by decide
  rw [fivePointBlurSupp_def, Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2,
    Finset.sum_insert h3, Finset.sum_singleton]

/-- Exact unit mass `∑ s ∈ fivePointBlurSupp, fivePointBlurKernel s = 1`. -/
theorem sum_fivePointBlurKernel : ∑ s ∈ fivePointBlurSupp, fivePointBlurKernel s = 1 := by
  rw [sum_fivePointBlurSupp]; norm_num [fivePointBlurKernel_def]

/-- Operator-norm bound `‖conv2DOp fivePointBlurKernel fivePointBlurSupp‖ ≤ 1 / 2 + √2 / 2`
on every `m × n` grid. -/
theorem norm_conv2DOp_fivePointBlur_le (m n : ℕ) :
    ‖conv2DOp (m := m) (n := n) fivePointBlurKernel fivePointBlurSupp‖ ≤
      1 / 2 + Real.sqrt 2 / 2 := by
  refine (norm_conv2DOp_le fivePointBlurKernel fivePointBlurSupp).trans ?_
  rw [sum_fivePointBlurSupp]; simp only [fivePointBlurKernel_def]; norm_num; linarith

/-- Non-constant `3 × 3` step-edge benchmark image (`4` on row `0`, `0` on rows `1, 2`). -/
def benchmarkImage3x3 : ImageSpace 3 3 :=
  WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦ if p.1 = 0 then 4 else 0)

/-- Defining formula for `ImagingInverse.benchmarkImage3x3`. -/
theorem benchmarkImage3x3_def :
    benchmarkImage3x3 = WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦ if p.1 = 0 then 4 else 0) := rfl

/-- Pixel evaluation of `benchmarkImage3x3`. -/
@[simp, grind =]
theorem benchmarkImage3x3_apply (p : Fin 3 × Fin 3) :
    benchmarkImage3x3 p = if p.1 = 0 then 4 else 0 := rfl

/-- **Concrete `3 × 3` TV deblurring benchmark:** with the normalized 5-point blur stencil
`conv2DOp fivePointBlurKernel fivePointBlurSupp`, non-constant observation `benchmarkImage3x3`,
`α = 0.025`, and `(σ, τ) = (1 / 4, 1 / 4)`, coercivity, global attainment, FBS/PDHG equivalence,
`σ * τ * ‖K‖ ^ 2 < 1`, global PDHG convergence, and nontrivial blurring all hold simultaneously. -/
theorem deblur3x3_tv_witness :
    let A := conv2DOp (m := 3) (n := 3) fivePointBlurKernel fivePointBlurSupp
    let b := benchmarkImage3x3
    let α : ℝ := 0.025
    let K := explicitBlockOp A
    let f := explicitDataTV (m := 3) (n := 3) b α
    let g := TauCeti.erealIndicator (Set.univ : Set (ImageSpace 3 3))
    let σ : ℝ := 1 / 4; let τ : ℝ := 1 / 4
    A (constImage 3 3 1) = constImage 3 3 1 ∧ A b ≠ b ∧ ‖A‖ ^ 2 ≤ 2 ∧ σ * τ * ‖K‖ ^ 2 < 1 ∧
      (∃ c > 0, ∀ u : ImageSpace 3 3, c * ‖u‖ ≤ ‖A u‖ + α * isoTV 3 3 u) ∧
      (∃ xHat : ImageSpace 3 3, ∃ yHat : WithLp 2 (ImageSpace 3 3 × DualFieldSpace 3 3),
        IsLinearPrimalDualSaddle K f g xHat yHat ∧
        IsMinOn (tvInverseObj A b α) Set.univ xHat ∧
        IsCompositeMinimizer (tvDataFidelity A b)
          (fun v ↦ ((α * isoTV 3 3 v : ℝ) : EReal)) xHat ∧
        IsMinOn (pdObj A (fun z ↦ (halfNormSqSub b z : EReal))
          (fun v ↦ ((α * isoTV 3 3 v : ℝ) : EReal))) Set.univ xHat ∧
        IsMinOn (pdObj K f 0) Set.univ xHat ∧
        Tendsto (pdhgIter K f g σ τ 0 0) atTop (𝓝 (xHat, yHat))) := by
  dsimp only
  let A := conv2DOp (m := 3) (n := 3) fivePointBlurKernel fivePointBlurSupp
  let b := benchmarkImage3x3; let α : ℝ := 0.025; let K := explicitBlockOp A
  let f := explicitDataTV (m := 3) (n := 3) b α
  let g := TauCeti.erealIndicator (Set.univ : Set (ImageSpace 3 3))
  let σ : ℝ := 1 / 4; let τ : ℝ := 1 / 4
  have hconst : A (constImage 3 3 1) = constImage 3 3 1 := by
    dsimp only [A]; rw [conv2DOp_constImage, sum_fivePointBlurKernel, one_mul]
  have hconst_ne : A (constImage 3 3 1) ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun w : ImageSpace 3 3 ↦ w (0, 0)) (hconst.symm.trans h0)
    norm_num at hval
  have hAb_ne : A b ≠ b := fun heq ↦ by
    have hval := congrArg (fun w : ImageSpace 3 3 ↦ w (0, 0)) heq; dsimp only [A, b] at hval
    rw [conv2DOp_apply, sum_fivePointBlurSupp] at hval
    have hc0 : clampIdx 3 (by decide) ((0 : ℤ) - 0) = 0 := by decide
    have hc1 : clampIdx 3 (by decide) ((0 : ℤ) - 1) = 0 := by decide
    have hcm1 : clampIdx 3 (by decide) ((0 : ℤ) - (-1)) = 1 := by decide
    simp only [Fin.val_zero, CharP.cast_eq_zero, hc0, hc1, hcm1, benchmarkImage3x3_apply,
      fivePointBlurKernel_def] at hval
    norm_num at hval
  have hAnorm : ‖A‖ ^ 2 ≤ 2 := by
    have hle_tot : ‖A‖ ≤ 5 / 4 := by
      linarith [norm_conv2DOp_fivePointBlur_le 3 3,
        show Real.sqrt 2 ≤ 3 / 2 by rw [Real.sqrt_le_iff]; norm_num]
    linarith [pow_le_pow_left₀ (norm_nonneg A) hle_tot 2, show (5 / 4 : ℝ) ^ 2 ≤ 2 by norm_num]
  have hstep : σ * τ * ‖K‖ ^ 2 < 1 := by
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith [norm_explicitBlockOp_sq_le A] : ‖K‖ ^ 2 ≤ 10)
      (by norm_num : (0 : ℝ) ≤ σ * τ)
    dsimp only [σ, τ] at hmul ⊢; linarith
  have hα : 0 < α := by norm_num [α]
  obtain ⟨xHat, yHat, hsad, _, hxMin, hlim⟩ := tendsto_pdhgIter_tvInverse_explicit
    (by decide) (by decide) A b hα hconst_ne ⟨0, Set.mem_univ _⟩ convex_univ isClosed_univ
    (by norm_num) (by norm_num) hstep 0 0
  obtain ⟨h12, h23, h34⟩ := isMinOn_tvInverseObj_iff_composite_and_pdhg_univ A b α xHat
  exact ⟨hconst, hAb_ne, hAnorm, hstep,
    exists_pos_coercive_tvInverseObj (by decide) (by decide) A hα hconst_ne,
    xHat, yHat, hsad, hxMin, h12.1 hxMin, h23.1 (h12.1 hxMin), h34.1 (h23.1 (h12.1 hxMin)), hlim⟩

/-- Two-angle discrete Radon ray-sum weight matrix (`6` rays over `3 × 3`: 3 horizontal row sums
and 3 vertical column sums). -/
def tomo2AngleWeights (r : Fin 6) (p : Fin 3 × Fin 3) : ℝ :=
  if r.1 < 3 then (if p.1.1 = r.1 then 1 else 0) else (if p.2.1 = r.1 - 3 then 1 else 0)

/-- Defining formula for `ImagingInverse.tomo2AngleWeights`. -/
theorem tomo2AngleWeights_def (r : Fin 6) (p : Fin 3 × Fin 3) :
    tomo2AngleWeights r p =
      if r.1 < 3 then (if p.1.1 = r.1 then 1 else 0) else (if p.2.1 = r.1 - 3 then 1 else 0) := rfl

/-- Nonnegativity of `tomo2AngleWeights`. -/
theorem tomo2AngleWeights_nonneg (r : Fin 6) (p : Fin 3 × Fin 3) :
    0 ≤ tomo2AngleWeights r p := by rw [tomo2AngleWeights_def]; split_ifs <;> norm_num

/-- **Concrete `3 × 3` nonnegative TV tomography benchmark:** for the 2-angle discrete Radon
operator
`raySumOp tomo2AngleWeights : ImageSpace 3 3 →L[ℝ] EuclideanSpace ℝ (Fin 6)`, `α = 0.1`,
and `(σ, τ) = (1 / 6, 1 / 6)`, coercivity, nonnegative attainment, unified FBS/PDHG equivalence,
`σ * τ * ‖K‖ ^ 2 < 1`, and global PDHG convergence all hold simultaneously. -/
theorem tomo3x3_tv_nonneg_witness :
    let A := raySumOp tomo2AngleWeights
    let b : EuclideanSpace ℝ (Fin 6) := A benchmarkImage3x3
    let α : ℝ := 0.1
    let K := explicitBlockOp A
    let f := explicitDataTV (m := 3) (n := 3) b α
    let g := TauCeti.erealIndicator (nonnegOrthant 3 3)
    let ψ := fun v : ImageSpace 3 3 ↦ ((α * isoTV 3 3 v : ℝ) : EReal) + g v
    let σ : ℝ := 1 / 6; let τ : ℝ := 1 / 6
    A (constImage 3 3 1) ≠ 0 ∧ b ≠ 0 ∧ ‖A‖ ^ 2 ≤ 18 ∧ σ * τ * ‖K‖ ^ 2 < 1 ∧
      (∃ c > 0, ∀ u : ImageSpace 3 3, c * ‖u‖ ≤ ‖A u‖ + α * isoTV 3 3 u) ∧
      (∃ xHat : ImageSpace 3 3,
        ∃ yHat : WithLp 2 (EuclideanSpace ℝ (Fin 6) × DualFieldSpace 3 3),
        IsLinearPrimalDualSaddle K f g xHat yHat ∧ xHat ∈ nonnegOrthant 3 3 ∧
        IsMinOn (tvInverseObj A b α) (nonnegOrthant 3 3) xHat ∧
        IsCompositeMinimizer (tvDataFidelity A b) ψ xHat ∧
        IsMinOn (pdObj A (fun z ↦ (halfNormSqSub b z : EReal)) ψ) Set.univ xHat ∧
        IsMinOn (pdObj K f g) Set.univ xHat ∧
        Tendsto (pdhgIter K f g σ τ 0 0) atTop (𝓝 (xHat, yHat))) := by
  dsimp only
  let A := raySumOp tomo2AngleWeights; let b : EuclideanSpace ℝ (Fin 6) := A benchmarkImage3x3
  let α : ℝ := 0.1; let K := explicitBlockOp A; let f := explicitDataTV (m := 3) (n := 3) b α
  let g := TauCeti.erealIndicator (nonnegOrthant 3 3)
  let σ : ℝ := 1 / 6; let τ : ℝ := 1 / 6
  have hconst_ne : A (constImage 3 3 1) ≠ 0 := raySumOp_constImage_ne_zero tomo2AngleWeights
    tomo2AngleWeights_nonneg ⟨0, (0, 0), by norm_num [tomo2AngleWeights_def]⟩
  have hb_ne : b ≠ 0 := fun hb0 ↦ by
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 6) ↦ w 0) hb0; dsimp only [b, A] at h0
    rw [raySumOp_apply, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_three,
      Fin.sum_univ_three, Fin.sum_univ_three] at h0
    norm_num [tomo2AngleWeights_def, benchmarkImage3x3_apply] at h0
  have hAnorm : ‖A‖ ^ 2 ≤ 18 := (norm_raySumOp_sq_le tomo2AngleWeights).trans_eq <| by
    have hray : ∀ r : Fin 6, ∑ p : Fin 3 × Fin 3, tomo2AngleWeights r p ^ 2 = 3 := fun r ↦ by
      rw [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
        Fin.sum_univ_three]; fin_cases r <;> norm_num [tomo2AngleWeights_def]
    simp_rw [hray, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have hstep : σ * τ * ‖K‖ ^ 2 < 1 := by
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith [norm_explicitBlockOp_sq_le A] : ‖K‖ ^ 2 ≤ 26)
      (by norm_num : (0 : ℝ) ≤ σ * τ)
    dsimp only [σ, τ] at hmul ⊢; linarith
  have hα : 0 < α := by norm_num [α]
  obtain ⟨xHat, yHat, hsad, hxNN, hxMin, hlim⟩ := tendsto_pdhgIter_tvInverse_explicit
    (by decide) (by decide) A b hα hconst_ne ⟨0, fun _ ↦ le_rfl⟩ (convex_nonnegOrthant 3 3)
    (isClosed_nonnegOrthant 3 3) (by norm_num) (by norm_num) hstep 0 0
  obtain ⟨h12, h23, h34⟩ := isMinOn_tvInverseObj_iff_composite_and_pdhg_nonneg A b α xHat
  have hcomp := h12.1 ⟨hxNN, hxMin⟩
  exact ⟨hconst_ne, hb_ne, hAnorm, hstep,
    exists_pos_coercive_tvInverseObj (by decide) (by decide) A hα hconst_ne,
    xHat, yHat, hsad, hxNN, hxMin, hcomp, h23.1 hcomp, h34.1 (h23.1 hcomp), hlim⟩

end ConcreteBenchmarks3x3

end ImagingInverse

end
