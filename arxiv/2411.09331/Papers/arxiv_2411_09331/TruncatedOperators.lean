module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Ponomarev, "A Method to Extrapolate
   the Data for the Inverse Magnetisation Problem with a Planar Sample", arXiv:2411.09331,
   https://arxiv.org/abs/2411.09331. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
public import Papers.arxiv_2411_09331.PoissonKernel
public import TauCeti.Analysis.InnerProductSpace.Spectrum

import PaperLib.Analysis.IntegralEquation.Compact
import PaperLib.Analysis.UpperHalfSpaceCarleson.PoissonSemigroup
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Truncated Poisson Convolution Operators and Auxiliary Spectral Operator `S_J`

Formalizes `K_{12} ⋆_Q` and `K_3 ⋆_Q` on `L²(Q)`, their compactness and self-adjointness,
negativity and dense range of `K_{12} ⋆_Q` via Plancherel's theorem, the orthonormal eigenbasis
`(φ_j, μ_j)`, `S_J` (`\label{eq:S_def}`), the kernel identity with uniformly vanishing remainder
`r_J`, and self-adjointness of `S_J (K_3 ⋆_Q)`.

## Main declarations

* `Papers.«arxiv-2411.09331».L2Q`, `Papers.«arxiv-2411.09331».kernelK12`,
  `Papers.«arxiv-2411.09331».kernelK3`, `Papers.«arxiv-2411.09331».opK12`,
  `Papers.«arxiv-2411.09331».opK3`: truncated Poisson convolution operators on `L²(Q)`.
* `Papers.«arxiv-2411.09331».isCompactOperator_opK12`,
  `Papers.«arxiv-2411.09331».isSelfAdjoint_opK12`,
  `Papers.«arxiv-2411.09331».inner_opK12_self_nonpos`, `Papers.«arxiv-2411.09331».denseRange_opK12`,
  `Papers.«arxiv-2411.09331».exists_orthonormal_eigenbasis_opK12`: spectral properties of
  `K_{12} ⋆_Q`.
* `Papers.«arxiv-2411.09331».auxKernelS`, `Papers.«arxiv-2411.09331».auxOpS`,
  `Papers.«arxiv-2411.09331».remainderKernelR`,
  `Papers.«arxiv-2411.09331».tendsto_uniform_remainderKernelR`,
  `Papers.«arxiv-2411.09331».isSelfAdjoint_auxOpS_comp_opK3`: auxiliary operator `S_J` and uniform
  kernel approximation.

## Source correspondence

In `ponomarev_paper_preprint.tex` (`arXiv:2411.09331v1`):
* Section 2, Algorithm steps `(ii)`–`(iii)` and Eq. `(2.2)` (`\label{eq:S_def}`, lines 115–132).
* Section 2, "Towards justification of the method" (lines 175–187).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Convolution ENNReal FourierTransform RealInnerProductSpace

namespace Papers.arxiv_2411_09331

/-! ### 1. Kernels and `L²(Q)` truncated convolution operators -/

/-- The real Hilbert space `L²(Q)` with respect to `volume.restrict Q`. -/
abbrev L2Q (Q : Set Plane) := Lp ℝ 2 (volume.restrict Q)

/-- The scaled Poisson kernel `K_{12}(x) = -(1 / 2) p_h(x)`. -/
@[expose] def kernelK12 (h : ℝ) (x : Plane) : ℝ := -(1 / 2) * poissonKernel h x

/-- The scaled vertical-derivative Poisson kernel `K_3(x) = -(1 / 2) ∂_h p_h(x)`. -/
@[expose] def kernelK3 (h : ℝ) (x : Plane) : ℝ := -(1 / 2) * poissonKernelDh h x

theorem kernelK12_def (h : ℝ) (x : Plane) : kernelK12 h x = -(1 / 2) * poissonKernel h x := rfl
theorem kernelK3_def (h : ℝ) (x : Plane) : kernelK3 h x = -(1 / 2) * poissonKernelDh h x := rfl
@[simp] theorem kernelK12_neg (h : ℝ) (x : Plane) : kernelK12 h (-x) = kernelK12 h x := by
  simp [kernelK12_def]
@[simp] theorem kernelK3_neg (h : ℝ) (x : Plane) : kernelK3 h (-x) = kernelK3 h x := by
  simp [kernelK3_def]
theorem kernelK12_comm (h : ℝ) (x y : Plane) : kernelK12 h (x - y) = kernelK12 h (y - x) := by
  simp [kernelK12_def, poissonKernel_comm]
theorem kernelK3_comm (h : ℝ) (x y : Plane) : kernelK3 h (x - y) = kernelK3 h (y - x) := by
  simp [kernelK3_def, poissonKernelDh_comm]
theorem continuous_kernelK12 {h : ℝ} (hh : 0 < h) : Continuous (kernelK12 h) :=
  continuous_const.mul (contDiff_poissonKernel hh).continuous
theorem continuous_kernelK3 {h : ℝ} (hh : 0 < h) : Continuous (kernelK3 h) :=
  continuous_const.mul (contDiff_poissonKernelDh hh).continuous

private lemma fact_volume_lt_top_of_isBounded {Q : Set Plane} (hQb : Bornology.IsBounded Q) :
    Fact ((volume : Measure Plane) Q < ⊤) :=
  ⟨(measure_mono subset_closure).trans_lt hQb.isCompact_closure.measure_lt_top⟩

private lemma ae_mem_closure_restrict {Q : Set Plane} :
    ∀ᵐ x ∂(volume.restrict Q), x ∈ closure Q :=
  ae_mono (Measure.restrict_mono subset_closure le_rfl)
    (ae_restrict_mem isClosed_closure.measurableSet)

private lemma memLp_truncConvKernel (K : Plane → ℝ) (hK : Continuous K) (Q : Set Plane)
    (hQb : Bornology.IsBounded Q) :
    MemLp (fun p : Plane × Plane ↦ K (p.1 - p.2)) 2
      ((volume.restrict Q).prod (volume.restrict Q)) := by
  have : Fact ((volume : Measure Plane) Q < ⊤) := fact_volume_lt_top_of_isBounded hQb
  have hcont : Continuous (fun p : Plane × Plane ↦ K (p.1 - p.2)) :=
    hK.comp (continuous_fst.sub continuous_snd)
  obtain ⟨C, hC⟩ := (hQb.isCompact_closure.prod hQb.isCompact_closure).exists_bound_of_continuousOn
    hcont.continuousOn
  refine MemLp.of_bound hcont.aestronglyMeasurable C ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := volume.restrict Q)
    (ν := volume.restrict Q)).tendsto_ae.eventually ae_mem_closure_restrict,
    (Measure.quasiMeasurePreserving_snd (μ := volume.restrict Q)
      (ν := volume.restrict Q)).tendsto_ae.eventually ae_mem_closure_restrict] with p hp1 hp2
  exact hC p ⟨hp1, hp2⟩

/-- The `L²(Q × Q)` convolution kernel `(x, t) ↦ K(x - t)` on a bounded patch `Q ⊆ ℝ²`. -/
def truncConvKernelL2 (K : Plane → ℝ) (hK : Continuous K) (Q : Set Plane)
    (hQb : Bornology.IsBounded Q) : Lp ℝ 2 ((volume.restrict Q).prod (volume.restrict Q)) :=
  (memLp_truncConvKernel K hK Q hQb).toLp (fun p : Plane × Plane ↦ K (p.1 - p.2))

theorem coeFn_truncConvKernelL2 (K : Plane → ℝ) (hK : Continuous K) (Q : Set Plane)
    (hQb : Bornology.IsBounded Q) :
    (truncConvKernelL2 K hK Q hQb : Plane × Plane → ℝ) =ᵐ[(volume.restrict Q).prod
      (volume.restrict Q)] fun p : Plane × Plane ↦ K (p.1 - p.2) := MemLp.coeFn_toLp _

/-- The truncated convolution operator `(K_{12} ⋆_Q u)(x) = ∫_Q K_{12}(x - t) u(t) d²t`. -/
def opK12 {h : ℝ} (hh : 0 < h) (Q : Set Plane) (hQb : Bornology.IsBounded Q) :
    L2Q Q →L[ℝ] L2Q Q :=
  MeasureTheory.hilbertSchmidtIntegralCLM
    (truncConvKernelL2 (kernelK12 h) (continuous_kernelK12 hh) Q hQb)

/-- The truncated convolution operator `(K_3 ⋆_Q u)(x) = ∫_Q K_3(x - t) u(t) d²t`. -/
def opK3 {h : ℝ} (hh : 0 < h) (Q : Set Plane) (hQb : Bornology.IsBounded Q) :
    L2Q Q →L[ℝ] L2Q Q :=
  MeasureTheory.hilbertSchmidtIntegralCLM
    (truncConvKernelL2 (kernelK3 h) (continuous_kernelK3 hh) Q hQb)

private lemma coeFn_hilbertSchmidt_eq {Q : Set Plane} (hQb : Bornology.IsBounded Q)
    (KL2 : Lp ℝ 2 ((volume.restrict Q).prod (volume.restrict Q))) (K : Plane → Plane → ℝ)
    (hKae : (KL2 : Plane × Plane → ℝ) =ᵐ[(volume.restrict Q).prod (volume.restrict Q)]
      fun p : Plane × Plane ↦ K p.1 p.2) (u : L2Q Q) :
    (MeasureTheory.hilbertSchmidtIntegralCLM KL2 u : Plane → ℝ) =ᵐ[volume.restrict Q]
      fun x ↦ ∫ t in Q, K x t * u t := by
  have : Fact ((volume : Measure Plane) Q < ⊤) := fact_volume_lt_top_of_isBounded hQb
  filter_upwards [MeasureTheory.coeFn_hilbertSchmidtIntegralCLM KL2 u,
    Measure.ae_ae_of_ae_prod hKae] with x hx hK
  rw [hx]; exact integral_congr_ae (hK.mono fun t ht ↦ by dsimp only; rw [ht])

/-- Almost-everywhere integral action of `opK12` on `Q`. -/
theorem coeFn_opK12 {h : ℝ} (hh : 0 < h) (Q : Set Plane) (hQb : Bornology.IsBounded Q)
    (u : L2Q Q) :
    (opK12 hh Q hQb u : Plane → ℝ) =ᵐ[volume.restrict Q]
      fun x ↦ ∫ t in Q, kernelK12 h (x - t) * u t :=
  coeFn_hilbertSchmidt_eq hQb _ (fun x t ↦ kernelK12 h (x - t))
    (coeFn_truncConvKernelL2 (kernelK12 h) (continuous_kernelK12 hh) Q hQb) u

/-- Almost-everywhere integral action of `opK3` on `Q`. -/
theorem coeFn_opK3 {h : ℝ} (hh : 0 < h) (Q : Set Plane) (hQb : Bornology.IsBounded Q)
    (u : L2Q Q) :
    (opK3 hh Q hQb u : Plane → ℝ) =ᵐ[volume.restrict Q]
      fun x ↦ ∫ t in Q, kernelK3 h (x - t) * u t :=
  coeFn_hilbertSchmidt_eq hQb _ (fun x t ↦ kernelK3 h (x - t))
    (coeFn_truncConvKernelL2 (kernelK3 h) (continuous_kernelK3 hh) Q hQb) u

/-! ### 2. Compactness, self-adjointness, strict negativity, and dense range of `opK12` -/

/-- `opK12` is a compact operator on `L²(Q)`. -/
theorem isCompactOperator_opK12 {h : ℝ} (hh : 0 < h) (Q : Set Plane)
    (hQb : Bornology.IsBounded Q) : IsCompactOperator (opK12 hh Q hQb) := by
  have : Fact ((volume : Measure Plane) Q < ⊤) := fact_volume_lt_top_of_isBounded hQb
  exact MeasureTheory.isCompactOperator_hilbertSchmidtIntegralCLM _

/-- `opK3` is a compact operator on `L²(Q)`. -/
theorem isCompactOperator_opK3 {h : ℝ} (hh : 0 < h) (Q : Set Plane)
    (hQb : Bornology.IsBounded Q) : IsCompactOperator (opK3 hh Q hQb) := by
  have : Fact ((volume : Measure Plane) Q < ⊤) := fact_volume_lt_top_of_isBounded hQb
  exact MeasureTheory.isCompactOperator_hilbertSchmidtIntegralCLM _

private lemma isSelfAdjoint_hilbertSchmidt_truncConvKernel (K : Plane → ℝ) (hK : Continuous K)
    (hK_comm : ∀ x y : Plane, K (x - y) = K (y - x)) (Q : Set Plane)
    (hQb : Bornology.IsBounded Q) :
    IsSelfAdjoint (MeasureTheory.hilbertSchmidtIntegralCLM (truncConvKernelL2 K hK Q hQb)) := by
  have : Fact ((volume : Measure Plane) Q < ⊤) := fact_volume_lt_top_of_isBounded hQb
  refine MeasureTheory.isSelfAdjoint_hilbertSchmidtIntegralCLM_of_adjointKernelL2_eq
    (MeasureTheory.adjointKernelL2_eq_iff.2 ?_)
  have hswap := (Measure.measurePreserving_swap (μ := volume.restrict Q)
    (ν := volume.restrict Q)).quasiMeasurePreserving.ae_eq_comp
    (coeFn_truncConvKernelL2 K hK Q hQb)
  filter_upwards [hswap, coeFn_truncConvKernelL2 K hK Q hQb] with q hq_swap hq
  have hq' : truncConvKernelL2 K hK Q hQb q.swap = K (q.2 - q.1) := hq_swap
  simp only [starRingEnd_apply, star_trivial, hq', hq, hK_comm]

/-- `opK12` is self-adjoint on `L²(Q)`. -/
theorem isSelfAdjoint_opK12 {h : ℝ} (hh : 0 < h) (Q : Set Plane)
    (hQb : Bornology.IsBounded Q) : IsSelfAdjoint (opK12 hh Q hQb) :=
  isSelfAdjoint_hilbertSchmidt_truncConvKernel _ (continuous_kernelK12 hh) (kernelK12_comm h) Q hQb

/-- `opK3` is self-adjoint on `L²(Q)`. -/
theorem isSelfAdjoint_opK3 {h : ℝ} (hh : 0 < h) (Q : Set Plane)
    (hQb : Bornology.IsBounded Q) : IsSelfAdjoint (opK3 hh Q hQb) :=
  isSelfAdjoint_hilbertSchmidt_truncConvKernel _ (continuous_kernelK3 hh) (kernelK3_comm h) Q hQb

private lemma poissonKernel_eq_measureTheory {h : ℝ} (hh : 0 < h) (x : Plane) :
    poissonKernel h x = MeasureTheory.poissonKernel h x := by
  rw [MeasureTheory.poissonKernel_eq_cauchyPoissonHeatKernel hh x,
    ProbabilityTheory.cauchyPoissonHeatKernel_of_pos hh, show Module.finrank ℝ Plane = 2 by simp,
    ProbabilityTheory.cauchyPoissonConst_two, poissonKernel_def, add_comm (h ^ 2)]
  norm_num; ring

private def extendToPlaneFun {Q : Set Plane} (u : L2Q Q) : Plane → ℂ :=
  (toMeasurable volume Q).indicator (fun t : Plane ↦ ((u t : ℝ) : ℂ))

private lemma memLp_extendToPlaneFun {Q : Set Plane} (u : L2Q Q) :
    MemLp (extendToPlaneFun u) 2 (volume : Measure Plane) := by
  rw [extendToPlaneFun, memLp_indicator_iff_restrict
    (measurableSet_toMeasurable volume Q).nullMeasurableSet,
    Measure.restrict_toMeasurable_of_sfinite Q]
  exact (Lp.memLp u).ofReal

private lemma integrable_extendToPlaneFun {Q : Set Plane} (hQb : Bornology.IsBounded Q)
    (u : L2Q Q) : Integrable (extendToPlaneFun u) (volume : Measure Plane) := by
  have : Fact ((volume : Measure Plane) Q < ⊤) := fact_volume_lt_top_of_isBounded hQb
  rw [extendToPlaneFun, integrable_indicator_iff (measurableSet_toMeasurable volume Q),
    IntegrableOn, Measure.restrict_toMeasurable_of_sfinite Q]
  exact ((Lp.memLp u).ofReal).integrable one_le_two

private def extendToPlaneLp {Q : Set Plane} (u : L2Q Q) : Lp ℂ 2 (volume : Measure Plane) :=
  (memLp_extendToPlaneFun u).toLp (extendToPlaneFun u)

private lemma poissonKernel_le_bound {h : ℝ} (hh : 0 < h) (x : Plane) :
    poissonKernel h x ≤ h / (2 * Real.pi * h ^ 3) := by
  rw [poissonKernel_def]
  have hpow : h ^ 3 ≤ (‖x‖ ^ 2 + h ^ 2) ^ ((3 : ℝ) / 2) := by
    calc h ^ 3 = (h ^ 2) ^ ((3 : ℝ) / 2) := by
          rw [← Real.rpow_natCast h 2, ← Real.rpow_mul hh.le, ← Real.rpow_natCast h 3]
          congr 1; norm_num
      _ ≤ (‖x‖ ^ 2 + h ^ 2) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow (sq_nonneg h) (by linarith [sq_nonneg ‖x‖]) (by positivity)
  exact div_le_div_of_nonneg_left hh.le (by positivity) (by have := Real.pi_pos; gcongr)

private lemma conv_poissonKernel_apply {h : ℝ} {Q : Set Plane} (u : L2Q Q) (x : Plane) :
    ((fun y ↦ ((poissonKernel h y : ℝ) : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
        extendToPlaneFun u) x =
      ∫ t : Plane, ((poissonKernel h (x - t) : ℝ) : ℂ) * extendToPlaneFun u t := by
  rw [convolution_def]
  refine (integral_congr_ae (.of_forall fun t ↦ ?_)).trans
    (integral_sub_left_eq_self
      (fun y : Plane ↦ ((poissonKernel h (x - y) : ℝ) : ℂ) * extendToPlaneFun u y) volume x)
  simp only [ContinuousLinearMap.mul_apply', sub_sub_cancel]

private lemma memLp_poissonKernel_conv_extend {h : ℝ} (hh : 0 < h) {Q : Set Plane}
    (hQb : Bornology.IsBounded Q) (u : L2Q Q) :
    MemLp ((fun x ↦ ((poissonKernel h x : ℝ) : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
      extendToPlaneFun u) 2 volume := by
  let pC : Plane → ℂ := fun x ↦ ((poissonKernel h x : ℝ) : ℂ)
  have hpC_int : Integrable pC volume :=
    Complex.ofRealCLM.integrable_comp (integrable_poissonKernel hh)
  have huE_int : Integrable (extendToPlaneFun u) volume := integrable_extendToPlaneFun hQb u
  have hconv_int := hpC_int.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) huE_int
  let C : ℝ := h / (2 * Real.pi * h ^ 3)
  let M : ℝ := C * ∫ t : Plane, ‖extendToPlaneFun u t‖
  have hbound : ∀ x : Plane,
      ‖(pC ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] extendToPlaneFun u) x‖ ≤ M := fun x ↦ by
    rw [conv_poissonKernel_apply u x]
    have hpt : ∀ t : Plane, ‖pC (x - t) * extendToPlaneFun u t‖ ≤ C * ‖extendToPlaneFun u t‖ := by
      intro t; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (poissonKernel_pos hh _).le]
      exact mul_le_mul_of_nonneg_right (poissonKernel_le_bound hh _) (norm_nonneg _)
    have hint : Integrable (fun t : Plane ↦ ‖pC (x - t) * extendToPlaneFun u t‖) volume :=
      (huE_int.norm.const_mul C).mono'
        ((((Complex.continuous_ofReal.comp (contDiff_poissonKernel hh).continuous).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          huE_int.aestronglyMeasurable).norm) (.of_forall fun t ↦ by simpa [norm_norm] using hpt t)
    calc ‖∫ t : Plane, pC (x - t) * extendToPlaneFun u t‖
        ≤ ∫ t : Plane, ‖pC (x - t) * extendToPlaneFun u t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t : Plane, C * ‖extendToPlaneFun u t‖ :=
          integral_mono hint (huE_int.norm.const_mul C) hpt
      _ = M := integral_const_mul C _
  rw [memLp_two_iff_integrable_sq_norm hconv_int.aestronglyMeasurable]
  refine (hconv_int.norm.const_mul M).mono' (hconv_int.aestronglyMeasurable.norm.pow 2)
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)

private lemma inner_opK12_self_eq_fourier {h : ℝ} (hh : 0 < h) (Q : Set Plane)
    (hQb : Bornology.IsBounded Q) (u : L2Q Q) :
    ⟪u, opK12 hh Q hQb u⟫ =
      -(1 / 2) * ∫ ξ : Plane, Real.exp (-(2 * Real.pi * h * ‖ξ‖)) *
        ‖((𝓕 (extendToPlaneLp u) : Lp ℂ 2 volume) : Plane → ℂ) ξ‖ ^ 2 := by
  let pC : Plane → ℂ := fun x ↦ ((poissonKernel h x : ℝ) : ℂ)
  let uE : Plane → ℂ := extendToPlaneFun u
  let conv : Plane → ℂ := pC ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] uE
  have hpC_int : Integrable pC volume :=
    Complex.ofRealCLM.integrable_comp (integrable_poissonKernel hh)
  have huE_int : Integrable uE volume := integrable_extendToPlaneFun hQb u
  have hconv_int := hpC_int.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) huE_int
  have hconv_memLp : MemLp conv 2 volume := memLp_poissonKernel_conv_extend hh hQb u
  let uLp : Lp ℂ 2 volume := extendToPlaneLp u
  let convLp : Lp ℂ 2 volume := hconv_memLp.toLp conv
  have hQ' : MeasurableSet (toMeasurable volume Q) := measurableSet_toMeasurable volume Q
  have hinner_lhs : ⟪u, opK12 hh Q hQb u⟫ = -(1 / 2) * (inner ℂ uLp convLp).re := by
    have hconv_real : ∀ x : Plane,
        conv x = ((∫ t in toMeasurable volume Q, poissonKernel h (x - t) * u t : ℝ) : ℂ) := by
      intro x; rw [show conv x = ∫ t : Plane, pC (x - t) * uE t from conv_poissonKernel_apply u x]
      have h_ind : (fun t : Plane ↦ pC (x - t) * uE t) = (toMeasurable volume Q).indicator
          (fun t : Plane ↦ ((poissonKernel h (x - t) * u t : ℝ) : ℂ)) := by
        ext t; by_cases ht : t ∈ toMeasurable volume Q <;> simp [pC, uE, extendToPlaneFun, ht]
      rw [h_ind, integral_indicator hQ', integral_complex_ofReal]
    have hinner_re : (inner ℂ uLp convLp).re = ∫ x in toMeasurable volume Q,
        u x * (∫ t in toMeasurable volume Q, poissonKernel h (x - t) * u t) := by
      rw [L2.inner_def]
      have hae : (fun x : Plane ↦ inner ℂ (uLp x) (convLp x)) =ᵐ[volume]
          (toMeasurable volume Q).indicator (fun x : Plane ↦
            ((u x * (∫ t in toMeasurable volume Q, poissonKernel h (x - t) * u t) : ℝ) : ℂ)) := by
        filter_upwards [(memLp_extendToPlaneFun u).coeFn_toLp, hconv_memLp.coeFn_toLp]
          with x hxu hxc
        dsimp only [uLp, extendToPlaneLp, convLp]; rw [RCLike.inner_apply, hxu, hxc, hconv_real x]
        by_cases hx : x ∈ toMeasurable volume Q <;>
          simp [extendToPlaneFun, hx, Complex.conj_ofReal, mul_comm]
      rw [integral_congr_ae hae, integral_indicator hQ', integral_complex_ofReal, Complex.ofReal_re]
    rw [L2.inner_def, hinner_re, ← integral_const_mul]
    simp_rw [Measure.restrict_toMeasurable_of_sfinite Q]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_opK12 hh Q hQb u] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm (u x)]
    simp_rw [kernelK12_def, mul_assoc, integral_const_mul]; ring
  let fuLp : Lp ℂ 2 volume := 𝓕 uLp
  have hplanch : (inner ℂ uLp convLp).re =
      ∫ ξ : Plane, Real.exp (-(2 * Real.pi * h * ‖ξ‖)) * ‖(fuLp : Plane → ℂ) ξ‖ ^ 2 := by
    rw [← MeasureTheory.Lp.inner_fourier_eq uLp convLp, L2.inner_def]
    have hae_f : (fun ξ : Plane ↦ inner ℂ ((fuLp : Plane → ℂ) ξ) (((𝓕 convLp : Lp ℂ 2 volume) :
        Plane → ℂ) ξ)) =ᵐ[volume] fun ξ : Plane ↦
          ((Real.exp (-(2 * Real.pi * h * ‖ξ‖)) * ‖(fuLp : Plane → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) := by
      filter_upwards [MeasureTheory.Integrable.coeFn_fourier_toLp huE_int
          (memLp_extendToPlaneFun u),
        MeasureTheory.Integrable.coeFn_fourier_toLp hconv_int hconv_memLp] with ξ hfu hfc
      dsimp only [fuLp, uLp, extendToPlaneLp]
      rw [RCLike.inner_apply, hfc, Real.fourier_mul_convolution_eq hpC_int huE_int ξ,
        show pC = fun x : Plane ↦ (MeasureTheory.poissonKernel h x : ℂ) from
          funext fun x ↦ by simp [pC, poissonKernel_eq_measureTheory hh x],
        MeasureTheory.fourier_poissonKernel hh ξ, ← hfu, mul_assoc, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
    rw [integral_congr_ae hae_f, integral_complex_ofReal, Complex.ofReal_re]
  rw [hinner_lhs, hplanch]

/-- `opK12` is negative semi-definite: `⟪u, opK12 u⟫ ≤ 0` for every `u ∈ L²(Q)`. -/
theorem inner_opK12_self_nonpos {h : ℝ} (hh : 0 < h) (Q : Set Plane)
    (hQb : Bornology.IsBounded Q) (u : L2Q Q) : ⟪u, opK12 hh Q hQb u⟫ ≤ 0 := by
  rw [inner_opK12_self_eq_fourier hh Q hQb u]
  have hnonneg : 0 ≤ ∫ ξ : Plane, Real.exp (-(2 * Real.pi * h * ‖ξ‖)) *
      ‖((𝓕 (extendToPlaneLp u) : Lp ℂ 2 volume) : Plane → ℂ) ξ‖ ^ 2 :=
    integral_nonneg fun _ ↦ by positivity
  linarith

/-- Strict negativity of `opK12`: if `⟪u, opK12 u⟫ = 0`, then `u = 0` in `L²(Q)`. -/
theorem eq_zero_of_inner_opK12_self_eq_zero {h : ℝ} (hh : 0 < h) (Q : Set Plane)
    (hQb : Bornology.IsBounded Q) {u : L2Q Q} (hu : ⟪u, opK12 hh Q hQb u⟫ = 0) : u = 0 := by
  rw [inner_opK12_self_eq_fourier hh Q hQb u] at hu
  let fuLp : Lp ℂ 2 volume := 𝓕 (extendToPlaneLp u)
  have hint_int : Integrable (fun ξ : Plane ↦ Real.exp (-(2 * Real.pi * h * ‖ξ‖)) *
      ‖(fuLp : Plane → ℂ) ξ‖ ^ 2) volume := by
    have hsq : Integrable (fun ξ : Plane ↦ ‖(fuLp : Plane → ℂ) ξ‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
    refine hsq.mono' ((Real.continuous_exp.comp
      (continuous_const.mul continuous_norm).neg).aestronglyMeasurable.mul
      hsq.aestronglyMeasurable) (.of_forall fun ξ ↦ ?_)
    have hexp_le : Real.exp (-(2 * Real.pi * h * ‖ξ‖)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]; have := Real.pi_pos; positivity
    rw [Real.norm_of_nonneg (by positivity)]
    simpa using mul_le_mul_of_nonneg_right hexp_le (sq_nonneg _)
  have hae_zero := (integral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun _ ↦ by positivity) hint_int).mp (by linarith)
  have hf_zero : fuLp = 0 := by
    refine Lp.ext ?_
    filter_upwards [hae_zero, Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with ξ hξ hz0
    rw [hz0, Pi.zero_apply]
    exact (mul_eq_zero.mp hξ).elim (fun hexp ↦ absurd hexp (Real.exp_pos _).ne')
      fun hnsq ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq)
  have huLp_zero : extendToPlaneLp u = 0 := by
    rw [← norm_eq_zero, ← MeasureTheory.Lp.norm_fourier_eq]
    change ‖fuLp‖ = 0; rw [hf_zero, norm_zero]
  have hae_uE : extendToPlaneFun u =ᵐ[volume] 0 := by
    filter_upwards [(memLp_extendToPlaneFun u).coeFn_toLp,
      Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with x h1 h2
    change (extendToPlaneLp u : Plane → ℂ) x = extendToPlaneFun u x at h1
    rw [← h1, huLp_zero, h2]
  have hle_Q : volume.restrict Q ≤ volume.restrict (toMeasurable volume Q) :=
    Measure.restrict_mono (subset_toMeasurable volume Q) le_rfl
  refine Lp.ext ?_
  filter_upwards [ae_mono hle_Q (ae_restrict_of_ae hae_uE),
    ae_mono hle_Q (ae_restrict_mem (measurableSet_toMeasurable volume Q)),
    Lp.coeFn_zero ℝ 2 (volume.restrict Q)] with x hx hxQ hz0
  rw [hz0, Pi.zero_apply]
  exact Complex.ofReal_eq_zero.mp (by simpa [extendToPlaneFun, hxQ] using hx)

/-- The kernel of `opK12` on `L²(Q)` is trivial (`⊥`). -/
theorem ker_opK12_eq_bot {h : ℝ} (hh : 0 < h) (Q : Set Plane) (hQb : Bornology.IsBounded Q) :
    LinearMap.ker (opK12 hh Q hQb : L2Q Q →ₗ[ℝ] L2Q Q) = ⊥ := by
  rw [LinearMap.ker_eq_bot']; intro u hu
  refine eq_zero_of_inner_opK12_self_eq_zero hh Q hQb ?_
  change ⟪u, (opK12 hh Q hQb : L2Q Q →ₗ[ℝ] L2Q Q) u⟫ = 0; rw [hu, inner_zero_right]

/-- The range of `opK12` is dense in `L²(Q)`. -/
theorem denseRange_opK12 {h : ℝ} (hh : 0 < h) (Q : Set Plane) (hQb : Bornology.IsBounded Q) :
    DenseRange (opK12 hh Q hQb) := by
  rw [denseRange_iff_closure_range]
  let S : Submodule ℝ (L2Q Q) := LinearMap.range (opK12 hh Q hQb : L2Q Q →ₗ[ℝ] L2Q Q)
  have hS_orth : Sᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro z hz; rw [Submodule.mem_orthogonal] at hz
    have hsymm : (opK12 hh Q hQb : L2Q Q →ₗ[ℝ] L2Q Q).IsSymmetric :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_opK12 hh Q hQb)
    have hinner0 : ⟪opK12 hh Q hQb z, opK12 hh Q hQb z⟫ = 0 :=
      (hsymm z (opK12 hh Q hQb z)).trans ((real_inner_comm _ _).trans
        (hz (opK12 hh Q hQb (opK12 hh Q hQb z)) ⟨opK12 hh Q hQb z, rfl⟩))
    have hker := ker_opK12_eq_bot hh Q hQb; rw [LinearMap.ker_eq_bot'] at hker
    exact hker z (inner_self_eq_zero.mp hinner0)
  have htop : S.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, hS_orth, Submodule.bot_orthogonal_eq_top]
  ext y; simp only [Set.mem_univ, iff_true]
  have hy : y ∈ (S.topologicalClosure : Set (L2Q Q)) := htop ▸ Submodule.mem_top
  rwa [Submodule.topologicalClosure_coe] at hy

/-! ### 3. Orthonormal eigenbasis of `opK12` -/

/-- Spectral decomposition of `opK12` on `L²(Q)` with strictly negative eigenvalues `μ j < 0`. -/
theorem exists_orthonormal_eigenbasis_opK12 {h : ℝ} (hh : 0 < h) (Q : Set Plane)
    (hQb : Bornology.IsBounded Q) :
    ∃ (s : Set (L2Q Q)) (b : HilbertBasis s ℝ (L2Q Q)) (μ : s → ℝ),
      (∀ j : s, μ j < 0) ∧ ∀ j : s, opK12 hh Q hQb (b j) = μ j • b j := by
  obtain ⟨s, b, μ, hb_coe, hμ_ne, heig⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero
      (isCompactOperator_opK12 hh Q hQb)
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_opK12 hh Q hQb))
      (ker_opK12_eq_bot hh Q hQb)
  have hb_apply : ∀ j : s, opK12 hh Q hQb (b j) = μ j • b j := fun j ↦ by
    rw [show b j = (j : L2Q Q) from congrFun hb_coe j]; exact (heig j).apply_eq_smul
  refine ⟨s, b, μ, fun j ↦ lt_of_le_of_ne ?_ (hμ_ne j), hb_apply⟩
  have hnonpos := inner_opK12_self_nonpos hh Q hQb (b j)
  rw [hb_apply j, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 j] at hnonpos
  linarith

/-! ### 4. Auxiliary operator `S_J`, kernel identity, remainder convergence, and symmetry -/

/-- The integral kernel `S_J(x, t)` (`\label{eq:S_def}`) of `\mathcal{S}_J`. -/
@[expose] def auxKernelS (h : ℝ) (Q : Set Plane) {J : ℕ} (φ : Fin J → Plane → ℝ)
    (μ : Fin J → ℝ) (x t : Plane) : ℝ :=
  -∑ j : Fin J, (∫ y in Q, poissonKernelDh h (y - x) * φ j y) / (2 * μ j) * φ j t

theorem auxKernelS_def (h : ℝ) (Q : Set Plane) {J : ℕ} (φ : Fin J → Plane → ℝ)
    (μ : Fin J → ℝ) (x t : Plane) :
    auxKernelS h Q φ μ x t =
      -∑ j : Fin J, (∫ y in Q, poissonKernelDh h (y - x) * φ j y) / (2 * μ j) * φ j t := rfl

/-- Equivalent expression for `auxKernelS` in terms of `kernelK3 = -(1/2) ∂_h p_h`. -/
theorem auxKernelS_eq_sum_kernelK3 (h : ℝ) (Q : Set Plane) {J : ℕ} (φ : Fin J → Plane → ℝ)
    (μ : Fin J → ℝ) (x t : Plane) :
    auxKernelS h Q φ μ x t =
      ∑ j : Fin J, ((∫ y in Q, kernelK3 h (y - x) * φ j y) / μ j) * φ j t := by
  rw [auxKernelS_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hint : ∫ y in Q, kernelK3 h (y - x) * φ j y =
      -(1 / 2) * ∫ y in Q, poissonKernelDh h (y - x) * φ j y := by
    simp_rw [kernelK3_def, mul_assoc]; exact integral_const_mul _ _
  rw [hint]; ring

private lemma abs_poissonKernelDh_le_bound {h : ℝ} (hh : 0 < h) (x : Plane) :
    |poissonKernelDh h x| ≤ (1 / Real.pi) * h ^ (-3 : ℝ) := by
  refine (abs_poissonKernelDh_le hh x).trans ?_
  have hpow : (‖x‖ ^ 2 + h ^ 2) ^ (-(3 : ℝ) / 2) ≤ h ^ (-3 : ℝ) := by
    calc (‖x‖ ^ 2 + h ^ 2) ^ (-(3 : ℝ) / 2) ≤ (h ^ 2) ^ (-(3 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hh) (by linarith [sq_nonneg ‖x‖]) (by norm_num)
      _ = h ^ (-3 : ℝ) := by
          rw [← Real.rpow_natCast h 2, ← Real.rpow_mul hh.le]; congr 1; norm_num
  exact mul_le_mul_of_nonneg_left hpow (by have := Real.pi_pos; positivity)

private lemma memLp_auxKernelS {h : ℝ} (hh : 0 < h) (Q : Set Plane)
    (hQb : Bornology.IsBounded Q) {J : ℕ} {φ : Fin J → Plane → ℝ}
    (hφ : ∀ j : Fin J, MemLp (φ j) 2 (volume.restrict Q)) (μ : Fin J → ℝ) :
    MemLp (fun p : Plane × Plane ↦ auxKernelS h Q φ μ p.1 p.2) 2
      ((volume.restrict Q).prod (volume.restrict Q)) := by
  have : Fact ((volume : Measure Plane) Q < ⊤) := fact_volume_lt_top_of_isBounded hQb
  have hsum : MemLp (fun p : Plane × Plane ↦
      ∑ j : Fin J, ((∫ y in Q, poissonKernelDh h (y - p.1) * φ j y) / (2 * μ j)) * φ j p.2) 2
      ((volume.restrict Q).prod (volume.restrict Q)) := by
    refine memLp_finsetSum Finset.univ fun j _ ↦ ?_
    let D : ℝ := (1 / Real.pi) * h ^ (-3 : ℝ)
    let Cj : ℝ := (D * ∫ y in Q, ‖φ j y‖) / |2 * μ j|
    have hD : 0 ≤ D := by have := Real.pi_pos; positivity
    have hφ1 : Integrable (φ j) (volume.restrict Q) := (hφ j).integrable one_le_two
    have hc_meas : AEStronglyMeasurable
        (fun x ↦ (∫ y in Q, poissonKernelDh h (y - x) * φ j y) / (2 * μ j)) (volume.restrict Q) :=
      (continuous_mul_const ((2 * μ j)⁻¹)).comp_aestronglyMeasurable
        ((((contDiff_poissonKernelDh hh).continuous.comp
          (continuous_snd.sub continuous_fst)).aestronglyMeasurable.mul
          ((hφ j).aestronglyMeasurable.comp_snd (μ := volume.restrict Q))).integral_prod_right')
    have hc_bound : ∀ x : Plane,
        |(∫ y in Q, poissonKernelDh h (y - x) * φ j y) / (2 * μ j)| ≤ Cj := fun x ↦ by
      rw [abs_div]; refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
      have hpt : ∀ y : Plane, ‖poissonKernelDh h (y - x) * φ j y‖ ≤ D * ‖φ j y‖ := fun y ↦ by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_poissonKernelDh_le_bound hh _) (norm_nonneg _)
      have hint1 : Integrable (fun y ↦ ‖poissonKernelDh h (y - x) * φ j y‖)
          (volume.restrict Q) :=
        (hφ1.norm.const_mul D).mono'
          ((((contDiff_poissonKernelDh hh).continuous.comp
            (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
            (hφ j).aestronglyMeasurable).norm) (.of_forall fun y ↦ by simpa [norm_norm] using hpt y)
      calc |∫ y in Q, poissonKernelDh h (y - x) * φ j y|
          = ‖∫ y in Q, poissonKernelDh h (y - x) * φ j y‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ y in Q, ‖poissonKernelDh h (y - x) * φ j y‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y in Q, D * ‖φ j y‖ := integral_mono hint1 (hφ1.norm.const_mul D) hpt
        _ = D * ∫ y in Q, ‖φ j y‖ := integral_const_mul D _
    have hsnd : MemLp (fun p : Plane × Plane ↦ φ j p.2) 2
        ((volume.restrict Q).prod (volume.restrict Q)) := (hφ j).comp_snd (volume.restrict Q)
    refine (hsnd.norm.const_mul Cj).mono'
      ((hc_meas.comp_fst (ν := volume.restrict Q)).mul hsnd.aestronglyMeasurable)
      (.of_forall fun p ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hc_bound p.1) (norm_nonneg _)
  exact show MemLp (-fun p : Plane × Plane ↦
      ∑ j : Fin J, ((∫ y in Q, poissonKernelDh h (y - p.1) * φ j y) / (2 * μ j)) * φ j p.2) 2 _
    from hsum.neg

/-- The `L²(Q × Q)` kernel representing `auxKernelS`. -/
def auxKernelSL2 {h : ℝ} (hh : 0 < h) (Q : Set Plane) (hQb : Bornology.IsBounded Q)
    {J : ℕ} {φ : Fin J → Plane → ℝ} (hφ : ∀ j : Fin J, MemLp (φ j) 2 (volume.restrict Q))
    (μ : Fin J → ℝ) : Lp ℝ 2 ((volume.restrict Q).prod (volume.restrict Q)) :=
  (memLp_auxKernelS hh Q hQb hφ μ).toLp (fun p : Plane × Plane ↦ auxKernelS h Q φ μ p.1 p.2)

theorem coeFn_auxKernelSL2 {h : ℝ} (hh : 0 < h) (Q : Set Plane) (hQb : Bornology.IsBounded Q)
    {J : ℕ} {φ : Fin J → Plane → ℝ} (hφ : ∀ j : Fin J, MemLp (φ j) 2 (volume.restrict Q))
    (μ : Fin J → ℝ) :
    (auxKernelSL2 hh Q hQb hφ μ : Plane × Plane → ℝ) =ᵐ[(volume.restrict Q).prod
      (volume.restrict Q)] fun p : Plane × Plane ↦ auxKernelS h Q φ μ p.1 p.2 := MemLp.coeFn_toLp _

/-- The finite-rank auxiliary integral operator `\mathcal{S}_J : L²(Q) →L[ℝ] L²(Q)` with kernel
`auxKernelS` (`\label{eq:S_def}`). -/
def auxOpS {h : ℝ} (hh : 0 < h) (Q : Set Plane) (hQb : Bornology.IsBounded Q)
    {J : ℕ} {φ : Fin J → Plane → ℝ} (hφ : ∀ j : Fin J, MemLp (φ j) 2 (volume.restrict Q))
    (μ : Fin J → ℝ) : L2Q Q →L[ℝ] L2Q Q :=
  MeasureTheory.hilbertSchmidtIntegralCLM (auxKernelSL2 hh Q hQb hφ μ)

/-- Almost-everywhere integral action of `auxOpS` on `Q`. -/
theorem coeFn_auxOpS {h : ℝ} (hh : 0 < h) (Q : Set Plane) (hQb : Bornology.IsBounded Q)
    {J : ℕ} {φ : Fin J → Plane → ℝ} (hφ : ∀ j : Fin J, MemLp (φ j) 2 (volume.restrict Q))
    (μ : Fin J → ℝ) (u : L2Q Q) :
    (auxOpS hh Q hQb hφ μ u : Plane → ℝ) =ᵐ[volume.restrict Q]
      fun x ↦ ∫ t in Q, auxKernelS h Q φ μ x t * u t :=
  coeFn_hilbertSchmidt_eq hQb _ (auxKernelS h Q φ μ) (coeFn_auxKernelSL2 hh Q hQb hφ μ) u

/-- `auxOpS` is a compact operator on `L²(Q)`. -/
theorem isCompactOperator_auxOpS {h : ℝ} (hh : 0 < h) (Q : Set Plane)
    (hQb : Bornology.IsBounded Q) {J : ℕ} {φ : Fin J → Plane → ℝ}
    (hφ : ∀ j : Fin J, MemLp (φ j) 2 (volume.restrict Q)) (μ : Fin J → ℝ) :
    IsCompactOperator (auxOpS hh Q hQb hφ μ) := by
  have : Fact ((volume : Measure Plane) Q < ⊤) := fact_volume_lt_top_of_isBounded hQb
  exact MeasureTheory.isCompactOperator_hilbertSchmidtIntegralCLM _

/-- The remainder kernel `r_J(t, x)` measuring the `J`-mode truncation defect of `K_3(t - x)`. -/
@[expose] def remainderKernelR (h : ℝ) (Q : Set Plane) {J : ℕ} (φ : Fin J → Plane → ℝ)
    (x t : Plane) : ℝ :=
  (∑ j : Fin J, (∫ y in Q, kernelK3 h (y - x) * φ j y) * φ j t) - kernelK3 h (t - x)

theorem remainderKernelR_def (h : ℝ) (Q : Set Plane) {J : ℕ} (φ : Fin J → Plane → ℝ)
    (x t : Plane) :
    remainderKernelR h Q φ x t =
      (∑ j : Fin J, (∫ y in Q, kernelK3 h (y - x) * φ j y) * φ j t) - kernelK3 h (t - x) := rfl

private lemma memLp_restrict_of_continuous {Q : Set Plane} (hQb : Bornology.IsBounded Q)
    {f : Plane → ℝ} (hf : Continuous f) : MemLp f 2 (volume.restrict Q) := by
  have : Fact ((volume : Measure Plane) Q < ⊤) := fact_volume_lt_top_of_isBounded hQb
  obtain ⟨C, hC⟩ := hQb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C (ae_mem_closure_restrict.mono fun x hx ↦ hC x hx)

/-- **Kernel identity**: when `(φ_j, μ_j)_{j < J}` satisfy `K_{12} ⋆_Q φ_j = μ_j φ_j` on `Q`
with `μ_j ≠ 0`, `∫_Q K_{12}(t - y) S_J(x, y) d²y = K_3(t - x) + r_J(t, x)`. -/
theorem integral_kernelK12_mul_auxKernelS {h : ℝ} (hh : 0 < h) {Q : Set Plane}
    (hQb : Bornology.IsBounded Q) {J : ℕ} {φ : Fin J → Plane → ℝ}
    (hφ : ∀ j : Fin J, MemLp (φ j) 2 (volume.restrict Q)) {μ : Fin J → ℝ}
    (hμ : ∀ j : Fin J, μ j ≠ 0)
    (heig : ∀ j : Fin J, ∀ t ∈ Q, ∫ y in Q, kernelK12 h (t - y) * φ j y = μ j * φ j t)
    {x t : Plane} (ht : t ∈ Q) :
    ∫ y in Q, kernelK12 h (t - y) * auxKernelS h Q φ μ x y =
      kernelK3 h (t - x) + remainderKernelR h Q φ x t := by
  have hk12_mem : MemLp (fun y : Plane ↦ kernelK12 h (t - y)) 2 (volume.restrict Q) :=
    memLp_restrict_of_continuous hQb
      ((continuous_kernelK12 hh).comp (continuous_const.sub continuous_id))
  let f : Fin J → Plane → ℝ := fun j y ↦
    ((∫ z in Q, kernelK3 h (z - x) * φ j z) / μ j) * (kernelK12 h (t - y) * φ j y)
  have h_eq : (fun y : Plane ↦ kernelK12 h (t - y) * auxKernelS h Q φ μ x y) =
      fun y : Plane ↦ ∑ j : Fin J, f j y := by
    ext y; simp only [f]; rw [auxKernelS_eq_sum_kernelK3, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h_eq, integral_finsetSum Finset.univ (f := f) fun j _ ↦
    (hk12_mem.integrable_mul (hφ j)).const_mul _, remainderKernelR_def, add_sub_cancel]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [f]; rw [integral_const_mul, heig j t ht, ← mul_assoc, div_mul_cancel₀ _ (hμ j)]

private def k3SliceLp {h : ℝ} (hh : 0 < h) (Q : Set Plane) (hQb : Bornology.IsBounded Q)
    (x : Plane) : L2Q Q :=
  (memLp_restrict_of_continuous hQb
    ((continuous_kernelK3 hh).comp (continuous_id.sub continuous_const))).toLp
    (fun t : Plane ↦ kernelK3 h (t - x))

private lemma coeFn_k3SliceLp {h : ℝ} (hh : 0 < h) (Q : Set Plane)
    (hQb : Bornology.IsBounded Q) (x : Plane) :
    (k3SliceLp hh Q hQb x : Plane → ℝ) =ᵐ[volume.restrict Q]
      fun t : Plane ↦ kernelK3 h (t - x) := MemLp.coeFn_toLp _

private lemma continuous_k3SliceLp {h : ℝ} (hh : 0 < h) (Q : Set Plane)
    (hQb : Bornology.IsBounded Q) : Continuous (k3SliceLp hh Q hQb) := by
  have : Fact ((volume : Measure Plane) Q < ⊤) := fact_volume_lt_top_of_isBounded hQb
  rw [continuous_iff_continuousAt]; intro x₀; rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let D : ℝ := (1 / 2) * ((1 / Real.pi) * h ^ (-3 : ℝ))
  have hk3_bd : ∀ z : Plane, |kernelK3 h z| ≤ D := fun z ↦ by
    rw [kernelK3_def, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left (abs_poissonKernelDh_le_bound hh _) (by norm_num)
  have hsq_tendsto : Tendsto (fun x : Plane ↦ ‖k3SliceLp hh Q hQb x - k3SliceLp hh Q hQb x₀‖ ^ 2)
      (nhds x₀) (nhds 0) := by
    have heq : (fun x : Plane ↦ ‖k3SliceLp hh Q hQb x - k3SliceLp hh Q hQb x₀‖ ^ 2) =
        fun x : Plane ↦ ∫ t in Q, (kernelK3 h (t - x) - kernelK3 h (t - x₀)) ^ 2 := by
      ext x; rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (k3SliceLp hh Q hQb x) (k3SliceLp hh Q hQb x₀),
        coeFn_k3SliceLp hh Q hQb x, coeFn_k3SliceLp hh Q hQb x₀] with t hsub hx hx₀
      rw [hsub, Pi.sub_apply, hx, hx₀, RCLike.inner_apply, conj_trivial, sq]
    rw [heq]
    convert tendsto_integral_filter_of_dominated_convergence
      (F := fun x t ↦ (kernelK3 h (t - x) - kernelK3 h (t - x₀)) ^ 2)
      (fun _ ↦ (2 * D) ^ 2)
      (.of_forall fun x ↦ (((continuous_kernelK3 hh).comp
        (continuous_id.sub continuous_const)).sub
        ((continuous_kernelK3 hh).comp (continuous_id.sub continuous_const))).pow 2
        |>.aestronglyMeasurable)
      (.of_forall fun x ↦ .of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub _ _).trans (by linarith [hk3_bd (t - x), hk3_bd (t - x₀)])) 2)
      (integrable_const (μ := volume.restrict Q) ((2 * D) ^ 2)) (.of_forall fun t ↦ by
        have hc : Continuous (fun x : Plane ↦ (kernelK3 h (t - x) - kernelK3 h (t - x₀)) ^ 2) :=
          (((continuous_kernelK3 hh).comp (continuous_const.sub continuous_id)).sub
            continuous_const).pow 2
        simpa only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
          hc.continuousAt (x := x₀) |>.tendsto) using 1
    simp
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-- **Uniform remainder convergence**: for any orthonormal Hilbert basis `(b_n)_{n : ℕ}` of
`L²(Q)` and `ε > 0`, `‖r_J(·, x)‖_{L²(Q)} < ε` uniformly for all `x ∈ Q` once `J` is
sufficiently large. -/
theorem tendsto_uniform_remainderKernelR {h : ℝ} (hh : 0 < h) {Q : Set Plane}
    (hQb : Bornology.IsBounded Q) (b : HilbertBasis ℕ ℝ (L2Q Q))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J → ∀ x ∈ Q,
      ∫ t in Q, (remainderKernelR h Q (fun j : Fin J ↦ (b j : Plane → ℝ)) x t) ^ 2 < ε ^ 2 := by
  have : Fact ((volume : Measure Plane) Q < ⊤) := fact_volume_lt_top_of_isBounded hQb
  let g : Plane → L2Q Q := k3SliceLp hh Q hQb
  let P : ℕ → L2Q Q → L2Q Q := fun J v ↦ ∑ j ∈ Finset.range J, b.repr v j • b j
  have hP_proj : ∀ (J : ℕ) (w : L2Q Q), ‖P J w‖ ≤ ‖w‖ := fun J w ↦ by
    have hsq : ‖P J w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
      simpa [HilbertBasis.repr_apply_apply, sq] using
        b.orthonormal.sum_inner_products_le w (s := Finset.range J)
    nlinarith [norm_nonneg (P J w), norm_nonneg w]
  obtain ⟨S0, hS0_fin, hS0_cov⟩ := Metric.totallyBounded_iff.mp
    (hQb.isCompact_closure.image (continuous_k3SliceLp hh Q hQb)).totallyBounded
    (ε / 3) (by positivity)
  have hconv : ∀ v : L2Q Q, ∃ Jv : ℕ, ∀ (J : ℕ), Jv ≤ J → ‖P J v - v‖ < ε / 3 := fun v ↦ by
    obtain ⟨Jv, hJv⟩ := (Metric.tendsto_atTop.mp (b.hasSum_repr v).tendsto_sum_nat)
      (ε / 3) (by positivity)
    exact ⟨Jv, fun J hJ ↦ by simpa [P, dist_eq_norm] using hJv J hJ⟩
  choose Jv hJv using hconv
  refine ⟨hS0_fin.toFinset.sup Jv, fun J hJ x hx ↦ ?_⟩
  obtain ⟨v, hvS0, hv_ball⟩ := Set.mem_iUnion₂.mp (hS0_cov ⟨x, subset_closure hx, rfl⟩)
  rw [Metric.mem_ball, dist_eq_norm] at hv_ball
  have hP_sub : P J (g x) - P J v = P J (g x - v) := by
    simp [P, map_sub, sub_smul, Finset.sum_sub_distrib]
  have hnorm_lt : ‖P J (g x) - g x‖ < ε := calc
    ‖P J (g x) - g x‖ = ‖(P J (g x) - P J v) + ((P J v - v) + (v - g x))‖ := by congr 1; abel
    _ ≤ ‖P J (g x) - P J v‖ + ‖(P J v - v) + (v - g x)‖ := norm_add_le _ _
    _ ≤ ‖P J (g x - v)‖ + (‖P J v - v‖ + ‖g x - v‖) := by
        rw [hP_sub]; exact add_le_add le_rfl
          ((norm_add_le (P J v - v) (v - g x)).trans_eq (by rw [norm_sub_rev v (g x)]))
    _ ≤ ‖g x - v‖ + (‖P J v - v‖ + ‖g x - v‖) := by gcongr; exact hP_proj J (g x - v)
    _ < ε / 3 + (ε / 3 + ε / 3) :=
        add_lt_add hv_ball
          (add_lt_add (hJv v J ((Finset.le_sup (hS0_fin.mem_toFinset.mpr hvS0)).trans hJ)) hv_ball)
    _ = ε := by ring
  have hrem_eq : ∫ t in Q, (remainderKernelR h Q (fun j : Fin J ↦ (b j : Plane → ℝ)) x t) ^ 2 =
      ‖P J (g x) - g x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcoeff : ∀ j : ℕ, b.repr (g x) j =
        ∫ y in Q, kernelK3 h (y - x) * (b j : Plane → ℝ) y := fun j ↦ by
      rw [HilbertBasis.repr_apply_apply, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_k3SliceLp hh Q hQb x] with y hy
      rw [hy, RCLike.inner_apply, conj_trivial, mul_comm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (P J (g x)) (g x),
      (Lp.coeFn_finsetSum (Finset.range J) (fun j ↦ b.repr (g x) j • b j)).trans
        (eventuallyEq_sum fun j _ ↦ Lp.coeFn_smul (b.repr (g x) j) (b j)),
      coeFn_k3SliceLp hh Q hQb x] with t hsub hP hg_ae
    rw [hsub, Pi.sub_apply, hP, Finset.sum_apply, hg_ae, remainderKernelR_def,
      RCLike.inner_apply, conj_trivial, sq]
    simp only [Pi.smul_apply, smul_eq_mul, ← Fin.sum_univ_eq_sum_range, hcoeff]
  rw [hrem_eq]
  exact sq_lt_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hε]; exact hnorm_lt)

/-- **Kernel symmetry of `S_J (K_3 ⋆_Q)`**:
`∫_Q S_J(x, y) K_3(y - t) d²y = ∫_Q K_3(x - y) S_J(t, y) d²y`. -/
theorem integral_auxKernelS_mul_kernelK3_symm {h : ℝ} (hh : 0 < h) {Q : Set Plane}
    (hQb : Bornology.IsBounded Q) {J : ℕ} {φ : Fin J → Plane → ℝ}
    (hφ : ∀ j : Fin J, MemLp (φ j) 2 (volume.restrict Q)) (μ : Fin J → ℝ)
    (x t : Plane) :
    ∫ y in Q, auxKernelS h Q φ μ x y * kernelK3 h (y - t) =
      ∫ y in Q, kernelK3 h (x - y) * auxKernelS h Q φ μ t y := by
  have hk3 : ∀ z : Plane, MemLp (fun y : Plane ↦ kernelK3 h (y - z)) 2 (volume.restrict Q) :=
    fun z ↦ memLp_restrict_of_continuous hQb
      ((continuous_kernelK3 hh).comp (continuous_id.sub continuous_const))
  let fL : Fin J → Plane → ℝ := fun j y ↦
    ((∫ z in Q, kernelK3 h (z - x) * φ j z) / μ j) * (kernelK3 h (y - t) * φ j y)
  let fR : Fin J → Plane → ℝ := fun j y ↦
    ((∫ z in Q, kernelK3 h (z - t) * φ j z) / μ j) * (kernelK3 h (y - x) * φ j y)
  have hlhs_eq : (fun y : Plane ↦ auxKernelS h Q φ μ x y * kernelK3 h (y - t)) =
      fun y : Plane ↦ ∑ j : Fin J, fL j y := by
    ext y; simp only [fL]; rw [auxKernelS_eq_sum_kernelK3, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hrhs_eq : (fun y : Plane ↦ kernelK3 h (x - y) * auxKernelS h Q φ μ t y) =
      fun y : Plane ↦ ∑ j : Fin J, fR j y := by
    ext y; simp only [fR]; rw [auxKernelS_eq_sum_kernelK3, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [kernelK3_comm h x y]; ring
  rw [hlhs_eq, hrhs_eq,
    integral_finsetSum Finset.univ (f := fL) fun j _ ↦ ((hk3 t).integrable_mul (hφ j)).const_mul _,
    integral_finsetSum Finset.univ (f := fR) fun j _ ↦ ((hk3 x).integrable_mul (hφ j)).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [fL, fR]; rw [integral_const_mul, integral_const_mul]; ring

/-- The composed operator `\mathcal{S}_J \circ (K_3 \star_Q)` is self-adjoint on `L²(Q)`. -/
theorem isSelfAdjoint_auxOpS_comp_opK3 {h : ℝ} (hh : 0 < h) (Q : Set Plane)
    (hQb : Bornology.IsBounded Q) {J : ℕ} {φ : Fin J → Plane → ℝ}
    (hφ : ∀ j : Fin J, MemLp (φ j) 2 (volume.restrict Q)) (μ : Fin J → ℝ) :
    IsSelfAdjoint (auxOpS hh Q hQb hφ μ ∘L opK3 hh Q hQb) := by
  have : Fact ((volume : Measure Plane) Q < ⊤) := fact_volume_lt_top_of_isBounded hQb
  set KS := auxKernelSL2 hh Q hQb hφ μ
  set K3 := truncConvKernelL2 (kernelK3 h) (continuous_kernelK3 hh) Q hQb
  rw [auxOpS, opK3, ← MeasureTheory.hilbertSchmidtIntegralCLM_compKernelL2 KS K3]
  refine MeasureTheory.isSelfAdjoint_hilbertSchmidtIntegralCLM_of_adjointKernelL2_eq
    (MeasureTheory.adjointKernelL2_eq_iff.2 ?_)
  have hae_KS := Measure.ae_ae_of_ae_prod (coeFn_auxKernelSL2 hh Q hQb hφ μ)
  have hae_K3 := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := volume.restrict Q)
      (ν := volume.restrict Q)).quasiMeasurePreserving.ae_eq_comp
      (coeFn_truncConvKernelL2 (kernelK3 h) (continuous_kernelK3 hh) Q hQb))
  filter_upwards [(Measure.measurePreserving_swap (μ := volume.restrict Q)
      (ν := volume.restrict Q)).quasiMeasurePreserving.ae_eq_comp
      (MeasureTheory.coeFn_compKernelL2 KS K3), MeasureTheory.coeFn_compKernelL2 KS K3,
    (Measure.quasiMeasurePreserving_fst (μ := volume.restrict Q)
      (ν := volume.restrict Q)).tendsto_ae.eventually hae_KS,
    (Measure.quasiMeasurePreserving_snd (μ := volume.restrict Q)
      (ν := volume.restrict Q)).tendsto_ae.eventually hae_KS,
    (Measure.quasiMeasurePreserving_fst (μ := volume.restrict Q)
      (ν := volume.restrict Q)).tendsto_ae.eventually hae_K3,
    (Measure.quasiMeasurePreserving_snd (μ := volume.restrict Q)
      (ν := volume.restrict Q)).tendsto_ae.eventually hae_K3]
    with q hq_swap hq hKS1 hKS2 hK3_1 hK3_2
  have hq' : MeasureTheory.compKernelL2 KS K3 q.swap =
      ∫ y in Q, KS (q.2, y) * K3 (y, q.1) := hq_swap
  simp only [starRingEnd_apply, star_trivial, hq', hq]
  have hint_lhs : ∫ y in Q, KS (q.2, y) * K3 (y, q.1) =
      ∫ y in Q, kernelK3 h (q.1 - y) * auxKernelS h Q φ μ q.2 y :=
    integral_congr_ae ((hKS2.and hK3_1).mono fun y ⟨hy1, hy2⟩ ↦ by
      have h1 : KS (q.2, y) = auxKernelS h Q φ μ q.2 y := hy1
      have h2 : K3 (y, q.1) = kernelK3 h (y - q.1) := hy2
      dsimp only; rw [h1, h2, kernelK3_comm, mul_comm])
  have hint_rhs : ∫ y in Q, KS (q.1, y) * K3 (y, q.2) =
      ∫ y in Q, auxKernelS h Q φ μ q.1 y * kernelK3 h (y - q.2) :=
    integral_congr_ae ((hKS1.and hK3_2).mono fun y ⟨hy1, hy2⟩ ↦ by
      have h1 : KS (q.1, y) = auxKernelS h Q φ μ q.1 y := hy1
      have h2 : K3 (y, q.2) = kernelK3 h (y - q.2) := hy2
      dsimp only; rw [h1, h2])
  rw [hint_lhs, hint_rhs, integral_auxKernelS_mul_kernelK3_symm hh hQb hφ μ q.1 q.2]

end Papers.arxiv_2411_09331
