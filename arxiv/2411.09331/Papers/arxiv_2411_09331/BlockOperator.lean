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

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2411_09331.TruncatedOperators
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Normed.Lp.ProdLp

/-!
# Integration by Parts and Self-Adjoint Compact Block Operator `L_J`

This module formalizes the reformulation of the planar inverse magnetisation forward problem
(`arXiv:2411.09331v1`, Section 2, "Towards justification of the method", lines 156–211):

1. **Planar divergence & integration by parts** (`divM12`, `forwardB3_eq_conv_div`): for
   `M₁, M₂ ∈ W^{1,2}(ℝ²)` supported in a bounded open set `Q ⊆ ℝ²` and `M₃ ∈ L²(ℝ²)` supported
   in `Q`, `B_3(x, h) = (K_{12} ⋆_Q D_{M_{12}})(x) + (K_3 ⋆_Q M_3)(x)` where
   `D_{M_{12}} = ∂_{t_1} M_1 + ∂_{t_2} M_2`.
2. **Initial vector system** (`vec_reform_init`, `\label{eq:vec_reform_init}`): applying `S_J`
   yields the coupled system for `[D_{M_{12}}, M_3]^T` on `Q`.
3. **Self-adjoint compact block operator `L_J`** (`BlockL2`, `blockOpL`, `isSelfAdjoint_blockOpL`,
   `isCompactOperator_blockOpL`, `exists_orthonormal_eigenbasis_blockOpL`): the `2 × 2` operator
   matrix `[[K_{12} ⋆_Q, K_3 ⋆_Q], [K_3 ⋆_Q, S_J K_3 ⋆_Q]]` on `[L²(Q)]²` is self-adjoint and
   compact, admitting an orthonormal Hilbert basis of eigenvectors.
4. **Reformulated equation & vanishing defect** (`vecReformRemainder`, `vec_reform_eq`,
   `tendsto_vecReformRemainder_norm_zero`, `\label{eq:vec_reform}`): `L_J [D_{M_{12}}, M_3]^T`
   equals `[B_3^{meas}, S_J B_3^{meas}]^T - [0, ∫_Q r_J(t, ·) D_{M_{12}}(t) d²t]^T`, whose defect
   tends to `0` in `L²(Q)` as `J → ∞`.

## Main declarations

* `Papers.«arxiv-2411.09331».divM12`, `Papers.«arxiv-2411.09331».forwardB3_eq_conv_div`,
  `Papers.«arxiv-2411.09331».vec_reform_init`: divergence reformulation Eq. `(2.7)` and initial
  coupled system Eq. `(2.8)`.
* `Papers.«arxiv-2411.09331».BlockL2`, `Papers.«arxiv-2411.09331».blockOpL`,
  `Papers.«arxiv-2411.09331».isSelfAdjoint_blockOpL`,
  `Papers.«arxiv-2411.09331».isCompactOperator_blockOpL`,
  `Papers.«arxiv-2411.09331».exists_orthonormal_eigenbasis_blockOpL`: self-adjoint compact block
  operator `L_J` on `[L²(Q)]²`.
* `Papers.«arxiv-2411.09331».vecReformRemainder`, `Papers.«arxiv-2411.09331».vec_reform_eq`,
  `Papers.«arxiv-2411.09331».tendsto_vecReformRemainder_norm_zero`: reformulated equation `(2.9)`
  with vanishing defect as `J → ∞`.

## Source correspondence

In `ponomarev_paper_preprint.tex` (`arXiv:2411.09331v1`):
* Section 2, Eqs. `(2.7)`–`(2.9)` (`\label{eq:vec_reform_init}`, `\label{eq:vec_reform}`,
  lines 157–210).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Distributions ENNReal RealInnerProductSpace

namespace Papers.arxiv_2411_09331

/-! ### 1. Planar divergence and integration by parts -/

/-- The planar divergence `D_{M_{12}}(t) = ∂_{t_1} M_1(t) + ∂_{t_2} M_2(t)` of
`M₁, M₂ ∈ W^{1,2}(ℝ²)`. -/
def divM12 (M₁ M₂ : TauCeti.W1p (volume : Measure Plane) ⊤ 2) (t : Plane) : ℝ :=
  ⟪TauCeti.W1p.gradient M₁ t, EuclideanSpace.single 0 1⟫ +
    ⟪TauCeti.W1p.gradient M₂ t, EuclideanSpace.single 1 1⟫

theorem divM12_def (M₁ M₂ : TauCeti.W1p (volume : Measure Plane) ⊤ 2) (t : Plane) :
    divM12 M₁ M₂ t =
      ⟪TauCeti.W1p.gradient M₁ t, EuclideanSpace.single 0 1⟫ +
        ⟪TauCeti.W1p.gradient M₂ t, EuclideanSpace.single 1 1⟫ := by
  unfold divM12; rfl

private lemma memLp_gradient_inner_single (M : TauCeti.W1p (volume : Measure Plane) ⊤ 2)
    (i : Fin 2) :
    MemLp (fun t : Plane ↦ ⟪TauCeti.W1p.gradient M t, EuclideanSpace.single i 1⟫) 2 volume := by
  have hg : MemLp (TauCeti.W1p.gradient M : Plane → Plane) 2 volume := by
    simpa using Lp.memLp (TauCeti.W1p.gradient M)
  have hcont : Continuous (fun v : Plane ↦ ⟪v, EuclideanSpace.single i 1⟫) :=
    continuous_id.inner continuous_const
  refine hg.of_le (hcont.comp_aestronglyMeasurable hg.aestronglyMeasurable) (.of_forall fun t ↦ ?_)
  calc ‖⟪TauCeti.W1p.gradient M t, EuclideanSpace.single i 1⟫‖
      ≤ ‖TauCeti.W1p.gradient M t‖ * ‖(EuclideanSpace.single i (1 : ℝ) : Plane)‖ :=
        abs_real_inner_le_norm _ _
    _ = ‖TauCeti.W1p.gradient M t‖ := by simp [EuclideanSpace.single, PiLp.norm_single]

/-- `D_{M_{12}} ∈ L²(ℝ²)`. -/
theorem memLp_divM12 (M₁ M₂ : TauCeti.W1p (volume : Measure Plane) ⊤ 2) :
    MemLp (divM12 M₁ M₂) 2 volume :=
  (memLp_gradient_inner_single M₁ 0).add (memLp_gradient_inner_single M₂ 1)

/-- `D_{M_{12}} ∈ L²(Q)` for any `Q ⊆ ℝ²`. -/
theorem memLp_divM12_restrict (M₁ M₂ : TauCeti.W1p (volume : Measure Plane) ⊤ 2) (Q : Set Plane) :
    MemLp (divM12 M₁ M₂) 2 (volume.restrict Q) :=
  (memLp_divM12 M₁ M₂).restrict Q

private lemma lineDeriv_poissonKernel_sub {h : ℝ} (hh : 0 < h) (x t : Plane) (i : Fin 2) :
    lineDeriv ℝ (fun s : Plane ↦ poissonKernel h (x - s)) t (EuclideanSpace.single i 1) =
      -poissonKernelDx h i (x - t) := by
  have hsub : HasFDerivAt (fun s : Plane ↦ x - s)
      (-(ContinuousLinearMap.id ℝ Plane)) t := by
    convert (hasFDerivAt_const x t).add (hasFDerivAt_id (𝕜 := ℝ) (x := t)).neg using 1 <;>
      ext <;> simp [sub_eq_add_neg]
  have hcomp : HasFDerivAt (fun s : Plane ↦ poissonKernel h (x - s))
      ((∑ j : Fin 2, poissonKernelDx h j (x - t) •
        (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) j : Plane →L[ℝ] ℝ)).comp
        (-(ContinuousLinearMap.id ℝ Plane))) t :=
    (hasFDerivAt_poissonKernel hh (x - t)).comp t hsub
  rw [hcomp.differentiableAt.lineDeriv_eq_fderiv, hcomp.fderiv]
  fin_cases i <;> simp [EuclideanSpace.single]

/-- **Integration by parts on a bounded open patch `Q`**: for `M ∈ W^{1,2}(ℝ²)` supported in `Q`,
`∫_Q ∂_{x_i} p_h(x - t) M(t) d²t = ∫_Q p_h(x - t) ∂_{t_i} M(t) d²t`. -/
theorem integral_poissonKernelDx_mul_eq_integral_poissonKernel_mul_weakDeriv
    {h : ℝ} (hh : 0 < h) {Q : Set Plane} (hQ : IsOpen Q) (hQb : Bornology.IsBounded Q)
    (M : TauCeti.W1p (volume : Measure Plane) ⊤ 2)
    (hsupp : tsupport (TauCeti.W1p.value M : Plane → ℝ) ⊆ Q)
    (i : Fin 2) (x : Plane) :
    ∫ t in Q, poissonKernelDx h i (x - t) * (TauCeti.W1p.value M : Plane → ℝ) t =
      ∫ t in Q, poissonKernel h (x - t) *
        ⟪TauCeti.W1p.gradient M t, EuclideanSpace.single i 1⟫ := by
  by_cases hQne : Q.Nonempty
  · obtain ⟨R, hR⟩ := hQb.subset_ball 0
    have hRpos : 0 < R := by
      obtain ⟨y, hy⟩ := hQne
      have hyb := hR hy
      rw [Metric.mem_ball, dist_zero_right] at hyb
      exact (norm_nonneg y).trans_lt hyb
    let bump : ContDiffBump (0 : Plane) := ⟨R, R + 1, hRpos, by linarith⟩
    let φ : Plane → ℝ := fun t ↦ bump t * poissonKernel h (x - t)
    have hφ_cd : ContDiff ℝ ∞ φ :=
      bump.contDiff.mul (((contDiff_poissonKernel hh).of_le le_top).comp
        (contDiff_const.sub contDiff_id))
    have hφ_cs : HasCompactSupport φ := bump.hasCompactSupport.mul_right
    let v : Plane := EuclideanSpace.single i 1
    have hibp := ((TauCeti.hasWeakFDerivOn_iff.mp (TauCeti.W1p.hasWeakFDerivOn M))
      v).integral_lineDeriv_smul_eq_neg_integral_smul ⟨φ, hφ_cd, hφ_cs, Set.subset_univ _⟩
    simp only [smul_eq_mul, innerSL_apply_apply] at hibp
    have hcl_sub : closure Q ⊆ Metric.closedBall (0 : Plane) R :=
      closure_minimal (hR.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
    let K : Set Plane := tsupport (TauCeti.W1p.value M : Plane → ℝ)
    let hcompl_open : TopologicalSpace.Opens Plane :=
      ⟨Kᶜ, isOpen_compl_iff.mpr (isClosed_tsupport _)⟩
    have hgrad_Kc : ∀ᵐ t ∂(volume.restrict Kᶜ), TauCeti.W1p.gradient M t = 0 := by
      refine TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero (p := 2) (mu := volume)
        (V := hcompl_open) (u := M) le_top ?_
      filter_upwards [ae_restrict_mem hcompl_open.isOpen.measurableSet] with t ht
      exact Function.notMem_support.mp fun hm ↦ ht (subset_tsupport _ hm)
    have hgrad_compl : ∀ᵐ t ∂(volume.restrict Qᶜ), TauCeti.W1p.gradient M t = 0 :=
      ae_mono (Measure.restrict_mono (Set.compl_subset_compl.mpr hsupp) le_rfl) hgrad_Kc
    have h_on_Q : ∀ t ∈ Q,
        φ t = poissonKernel h (x - t) ∧ lineDeriv ℝ φ t v = -poissonKernelDx h i (x - t) := by
      intro t ht
      have hball : t ∈ Metric.ball (0 : Plane) R := hR ht
      have hev : φ =ᶠ[𝓝 t] fun s : Plane ↦ poissonKernel h (x - s) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hball] with s hs
        simp [φ, bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hs)]
      refine ⟨by simp [φ, bump.one_of_mem_closedBall (hcl_sub (subset_closure ht))], ?_⟩
      rw [hev.lineDeriv_eq, lineDeriv_poissonKernel_sub hh x t i]
    have hLHS : ∫ t : Plane, lineDeriv ℝ φ t v * (TauCeti.W1p.value M : Plane → ℝ) t =
        -∫ t in Q, poissonKernelDx h i (x - t) * (TauCeti.W1p.value M : Plane → ℝ) t := by
      have h1 : ∫ t in Q, lineDeriv ℝ φ t v * (TauCeti.W1p.value M : Plane → ℝ) t =
          ∫ t : Plane, lineDeriv ℝ φ t v * (TauCeti.W1p.value M : Plane → ℝ) t :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
          have : (TauCeti.W1p.value M : Plane → ℝ) t = 0 :=
            Function.notMem_support.mp fun hm ↦ ht (hsupp (subset_tsupport _ hm))
          simp [this]
      have h2 : ∫ t in Q, lineDeriv ℝ φ t v * (TauCeti.W1p.value M : Plane → ℝ) t =
          ∫ t in Q, -(poissonKernelDx h i (x - t) * (TauCeti.W1p.value M : Plane → ℝ) t) := by
        refine setIntegral_congr_fun hQ.measurableSet fun t ht ↦ ?_
        rw [(h_on_Q t ht).2]; ring
      rw [← h1, h2, integral_neg]
    have hRHS : ∫ t : Plane, φ t * ⟪TauCeti.W1p.gradient M t, v⟫ =
        ∫ t in Q, poissonKernel h (x - t) * ⟪TauCeti.W1p.gradient M t, v⟫ := by
      have hint_grad : Integrable (fun t : Plane ↦ φ t * ⟪TauCeti.W1p.gradient M t, v⟫) volume := by
        have hφ_mem : MemLp φ 2 volume :=
          hφ_cd.continuous.memLp_of_hasCompactSupport hφ_cs
        exact hφ_mem.integrable_mul (memLp_gradient_inner_single M i)
      rw [← integral_add_compl hQ.measurableSet hint_grad]
      have hcompl_zero : ∫ t in Qᶜ, φ t * ⟪TauCeti.W1p.gradient M t, v⟫ = 0 := by
        have hae : (fun t : Plane ↦ φ t * ⟪TauCeti.W1p.gradient M t, v⟫) =ᵐ[volume.restrict Qᶜ]
            0 := by
          filter_upwards [hgrad_compl] with t ht
          simp [ht]
        rw [integral_congr_ae hae]; simp
      rw [hcompl_zero, add_zero]
      refine setIntegral_congr_fun hQ.measurableSet fun t ht ↦ ?_
      rw [(h_on_Q t ht).1]
    change ∫ t : Plane, lineDeriv ℝ φ t v * (TauCeti.W1p.value M : Plane → ℝ) t =
      -∫ t : Plane, φ t * ⟪TauCeti.W1p.gradient M t, v⟫ at hibp
    linarith [hibp, hLHS, hRHS]
  · rw [Set.not_nonempty_iff_eq_empty.mp hQne]; simp

/-- **Forward operator in divergence form** (`arXiv:2411.09331`, line 159):
`B_3(x, h) = (K_{12} ⋆_Q D_{M_{12}})(x) + (K_3 ⋆_Q M_3)(x)` for `M₁, M₂ ∈ W^{1,2}(ℝ²)`
supported in `Q`. -/
theorem forwardB3_eq_conv_div {h : ℝ} (hh : 0 < h) {Q : Set Plane} (hQ : IsOpen Q)
    (hQb : Bornology.IsBounded Q) (M₁ M₂ : TauCeti.W1p (volume : Measure Plane) ⊤ 2)
    (hsupp₁ : tsupport (TauCeti.W1p.value M₁ : Plane → ℝ) ⊆ Q)
    (hsupp₂ : tsupport (TauCeti.W1p.value M₂ : Plane → ℝ) ⊆ Q)
    (M₃ : Plane → ℝ) (x : Plane) :
    forwardB3 h Q (TauCeti.W1p.value M₁) (TauCeti.W1p.value M₂) M₃ x =
      (∫ t in Q, kernelK12 h (x - t) * divM12 M₁ M₂ t) +
        (∫ t in Q, kernelK3 h (x - t) * M₃ t) := by
  have : Fact ((volume : Measure Plane) Q < ⊤) :=
    ⟨(measure_mono subset_closure).trans_lt hQb.isCompact_closure.measure_lt_top⟩
  have hk12 : MemLp (fun t : Plane ↦ kernelK12 h (x - t)) 2 (volume.restrict Q) := by
    obtain ⟨C, hC⟩ := hQb.isCompact_closure.exists_bound_of_continuousOn
      ((continuous_kernelK12 hh).comp (continuous_const.sub continuous_id)).continuousOn
    have hae : ∀ᵐ t ∂(volume.restrict Q), t ∈ closure Q :=
      ae_mono (Measure.restrict_mono subset_closure le_rfl)
        (ae_restrict_mem isClosed_closure.measurableSet)
    exact MemLp.of_bound ((continuous_kernelK12 hh).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable C (hae.mono fun t ht ↦ hC t ht)
  have hi₀ := integral_poissonKernelDx_mul_eq_integral_poissonKernel_mul_weakDeriv hh hQ hQb
    M₁ hsupp₁ 0 x
  have hi₁ := integral_poissonKernelDx_mul_eq_integral_poissonKernel_mul_weakDeriv hh hQ hQb
    M₂ hsupp₂ 1 x
  have hsum : ∫ t in Q, kernelK12 h (x - t) * divM12 M₁ M₂ t =
      (-(1 / 2) * ∫ t in Q, poissonKernel h (x - t) *
        ⟪TauCeti.W1p.gradient M₁ t, EuclideanSpace.single 0 1⟫) +
      (-(1 / 2) * ∫ t in Q, poissonKernel h (x - t) *
        ⟪TauCeti.W1p.gradient M₂ t, EuclideanSpace.single 1 1⟫) := by
    have hfun : (fun t : Plane ↦ kernelK12 h (x - t) * divM12 M₁ M₂ t) =
        fun t : Plane ↦
          (-(1 / 2) * (poissonKernel h (x - t) *
            ⟪TauCeti.W1p.gradient M₁ t, EuclideanSpace.single 0 1⟫)) +
          (-(1 / 2) * (poissonKernel h (x - t) *
            ⟪TauCeti.W1p.gradient M₂ t, EuclideanSpace.single 1 1⟫)) := by
      ext t; simp only [kernelK12_def, divM12_def]; ring
    rw [hfun, integral_add
      ((hk12.integrable_mul ((memLp_gradient_inner_single M₁ 0).restrict Q)).congr
        (.of_forall fun t ↦ by simp [kernelK12_def, mul_assoc]))
      ((hk12.integrable_mul ((memLp_gradient_inner_single M₂ 1).restrict Q)).congr
        (.of_forall fun t ↦ by simp [kernelK12_def, mul_assoc])),
      integral_const_mul, integral_const_mul]
  have hk3 : ∫ t in Q, kernelK3 h (x - t) * M₃ t =
      -(1 / 2) * ∫ t in Q, poissonKernelDh h (x - t) * M₃ t := by
    simp_rw [kernelK3_def, mul_assoc]; exact integral_const_mul _ _
  rw [forwardB3_def, hi₀, hi₁, hsum, hk3]; ring

/-! ### 2. Initial vector reformulation (`\label{eq:vec_reform_init}`) -/

/-- **Initial vector system on `Q`** (`\label{eq:vec_reform_init}`, lines 163–174):
`[K_{12} ⋆_Q D_{M_{12}} + K_3 ⋆_Q M_3, S_J (K_{12} ⋆_Q D_{M_{12}} + K_3 ⋆_Q M_3)]` equals
`[B_3^{meas}, S_J B_3^{meas}]` in `L²(Q) × L²(Q)`. -/
theorem vec_reform_init {h : ℝ} (hh : 0 < h) {Q : Set Plane} (hQ : IsOpen Q)
    (hQb : Bornology.IsBounded Q) (M₁ M₂ : TauCeti.W1p (volume : Measure Plane) ⊤ 2)
    (hsupp₁ : tsupport (TauCeti.W1p.value M₁ : Plane → ℝ) ⊆ Q)
    (hsupp₂ : tsupport (TauCeti.W1p.value M₂ : Plane → ℝ) ⊆ Q)
    {M₃ : Plane → ℝ} (hM₃ : MemLp M₃ 2 (volume.restrict Q))
    {J : ℕ} {φ : Fin J → Plane → ℝ} (hφ : ∀ j : Fin J, MemLp (φ j) 2 (volume.restrict Q))
    (μ : Fin J → ℝ)
    (b3Meas : L2Q Q)
    (hb3 : (b3Meas : Plane → ℝ) =ᵐ[volume.restrict Q]
      forwardB3 h Q (TauCeti.W1p.value M₁) (TauCeti.W1p.value M₂) M₃) :
    let dM12Lp : L2Q Q := (memLp_divM12_restrict M₁ M₂ Q).toLp (divM12 M₁ M₂)
    let m3Lp : L2Q Q := hM₃.toLp M₃
    opK12 hh Q hQb dM12Lp + opK3 hh Q hQb m3Lp = b3Meas ∧
      auxOpS hh Q hQb hφ μ (opK12 hh Q hQb dM12Lp) +
        auxOpS hh Q hQb hφ μ (opK3 hh Q hQb m3Lp) = auxOpS hh Q hQb hφ μ b3Meas := by
  intro dM12Lp m3Lp
  have : Fact ((volume : Measure Plane) Q < ⊤) :=
    ⟨(measure_mono subset_closure).trans_lt hQb.isCompact_closure.measure_lt_top⟩
  have htop : opK12 hh Q hQb dM12Lp + opK3 hh Q hQb m3Lp = b3Meas := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add (opK12 hh Q hQb dM12Lp) (opK3 hh Q hQb m3Lp),
      coeFn_opK12 hh Q hQb dM12Lp, coeFn_opK3 hh Q hQb m3Lp, hb3] with x hadd hk12 hk3 hb
    rw [hadd, Pi.add_apply, hk12, hk3, hb,
      forwardB3_eq_conv_div hh hQ hQb M₁ M₂ hsupp₁ hsupp₂ M₃ x]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [(memLp_divM12_restrict M₁ M₂ Q).coeFn_toLp] with t ht
      rw [ht]
    · refine integral_congr_ae ?_
      filter_upwards [hM₃.coeFn_toLp] with t ht
      rw [ht]
  refine ⟨htop, ?_⟩
  rw [← map_add, htop]

/-! ### 3. Self-adjoint compact `2 × 2` block operator `L_J` on `[L²(Q)]²` -/

/-- The Hilbert direct sum `[L²(Q)]² = WithLp 2 (L2Q Q × L2Q Q)`. -/
abbrev BlockL2 (Q : Set Plane) := WithLp 2 (L2Q Q × L2Q Q)

/-- The `2 × 2` block operator matrix
`L_J = [[K_{12} ⋆_Q, K_3 ⋆_Q], [K_3 ⋆_Q, S_J K_3 ⋆_Q]]` on `[L²(Q)]²` (lines 190–193). -/
def blockOpL {h : ℝ} (hh : 0 < h) (Q : Set Plane) (hQb : Bornology.IsBounded Q)
    {J : ℕ} {φ : Fin J → Plane → ℝ} (hφ : ∀ j : Fin J, MemLp (φ j) 2 (volume.restrict Q))
    (μ : Fin J → ℝ) : BlockL2 Q →L[ℝ] BlockL2 Q :=
  let fstL : BlockL2 Q →L[ℝ] L2Q Q :=
    ContinuousLinearMap.fst ℝ (L2Q Q) (L2Q Q) ∘L
      (WithLp.prodContinuousLinearEquiv 2 ℝ (L2Q Q) (L2Q Q)).toContinuousLinearMap
  let sndL : BlockL2 Q →L[ℝ] L2Q Q :=
    ContinuousLinearMap.snd ℝ (L2Q Q) (L2Q Q) ∘L
      (WithLp.prodContinuousLinearEquiv 2 ℝ (L2Q Q) (L2Q Q)).toContinuousLinearMap
  let inlL : L2Q Q →L[ℝ] BlockL2 Q :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (L2Q Q) (L2Q Q)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inl ℝ (L2Q Q) (L2Q Q)
  let inrL : L2Q Q →L[ℝ] BlockL2 Q :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (L2Q Q) (L2Q Q)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inr ℝ (L2Q Q) (L2Q Q)
  inlL ∘L (opK12 hh Q hQb ∘L fstL + opK3 hh Q hQb ∘L sndL) +
    inrL ∘L (opK3 hh Q hQb ∘L fstL + (auxOpS hh Q hQb hφ μ ∘L opK3 hh Q hQb) ∘L sndL)

theorem blockOpL_apply {h : ℝ} (hh : 0 < h) (Q : Set Plane) (hQb : Bornology.IsBounded Q)
    {J : ℕ} {φ : Fin J → Plane → ℝ} (hφ : ∀ j : Fin J, MemLp (φ j) 2 (volume.restrict Q))
    (μ : Fin J → ℝ) (x : BlockL2 Q) :
    blockOpL hh Q hQb hφ μ x =
      WithLp.toLp 2 (opK12 hh Q hQb x.ofLp.1 + opK3 hh Q hQb x.ofLp.2,
        opK3 hh Q hQb x.ofLp.1 + auxOpS hh Q hQb hφ μ (opK3 hh Q hQb x.ofLp.2)) := by
  refine (WithLp.ofLp_injective (p := 2) (V := L2Q Q × L2Q Q)) ?_
  ext <;> simp [blockOpL]

/-- **Self-adjointness of `L_J`** (lines 188–195): `L_J` is self-adjoint on `[L²(Q)]²`. -/
theorem isSelfAdjoint_blockOpL {h : ℝ} (hh : 0 < h) (Q : Set Plane) (hQb : Bornology.IsBounded Q)
    {J : ℕ} {φ : Fin J → Plane → ℝ} (hφ : ∀ j : Fin J, MemLp (φ j) 2 (volume.restrict Q))
    (μ : Fin J → ℝ) :
    IsSelfAdjoint (blockOpL hh Q hQb hφ μ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  have h1 := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_opK12 hh Q hQb)
  have h3 := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_opK3 hh Q hQb)
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_auxOpS_comp_opK3 hh Q hQb hφ μ)
  simp only [ContinuousLinearMap.coe_coe, blockOpL_apply, WithLp.prod_inner_apply,
    inner_add_left, inner_add_right]
  have h1' : ∀ a b, ⟪opK12 hh Q hQb a, b⟫ = ⟪a, opK12 hh Q hQb b⟫ := fun a b ↦ h1 a b
  have h3' : ∀ a b, ⟪opK3 hh Q hQb a, b⟫ = ⟪a, opK3 hh Q hQb b⟫ := fun a b ↦ h3 a b
  have hs' : ∀ a b, ⟪auxOpS hh Q hQb hφ μ (opK3 hh Q hQb a), b⟫ =
      ⟪a, auxOpS hh Q hQb hφ μ (opK3 hh Q hQb b)⟫ := fun a b ↦ hs a b
  rw [h1' x.ofLp.1 y.ofLp.1, h3' x.ofLp.2 y.ofLp.1, h3' x.ofLp.1 y.ofLp.2, hs' x.ofLp.2 y.ofLp.2]
  ring

/-- **Compactness of `L_J`** (line 210): `L_J` is a compact operator on `[L²(Q)]²`. -/
theorem isCompactOperator_blockOpL {h : ℝ} (hh : 0 < h) (Q : Set Plane)
    (hQb : Bornology.IsBounded Q) {J : ℕ} {φ : Fin J → Plane → ℝ}
    (hφ : ∀ j : Fin J, MemLp (φ j) 2 (volume.restrict Q)) (μ : Fin J → ℝ) :
    IsCompactOperator (blockOpL hh Q hQb hφ μ) := by
  let fstL : BlockL2 Q →L[ℝ] L2Q Q :=
    ContinuousLinearMap.fst ℝ (L2Q Q) (L2Q Q) ∘L
      (WithLp.prodContinuousLinearEquiv 2 ℝ (L2Q Q) (L2Q Q)).toContinuousLinearMap
  let sndL : BlockL2 Q →L[ℝ] L2Q Q :=
    ContinuousLinearMap.snd ℝ (L2Q Q) (L2Q Q) ∘L
      (WithLp.prodContinuousLinearEquiv 2 ℝ (L2Q Q) (L2Q Q)).toContinuousLinearMap
  let inlL : L2Q Q →L[ℝ] BlockL2 Q :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (L2Q Q) (L2Q Q)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inl ℝ (L2Q Q) (L2Q Q)
  let inrL : L2Q Q →L[ℝ] BlockL2 Q :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (L2Q Q) (L2Q Q)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inr ℝ (L2Q Q) (L2Q Q)
  change IsCompactOperator
    (⇑(inlL ∘L (opK12 hh Q hQb ∘L fstL + opK3 hh Q hQb ∘L sndL)) +
      ⇑(inrL ∘L (opK3 hh Q hQb ∘L fstL + (auxOpS hh Q hQb hφ μ ∘L opK3 hh Q hQb) ∘L sndL)))
  refine IsCompactOperator.add ?_ ?_
  · exact (((isCompactOperator_opK12 hh Q hQb).comp_clm fstL).add
      ((isCompactOperator_opK3 hh Q hQb).comp_clm sndL)).clm_comp inlL
  · exact (((isCompactOperator_opK3 hh Q hQb).comp_clm fstL).add
      ((isCompactOperator_auxOpS hh Q hQb hφ μ).comp_clm (opK3 hh Q hQb ∘L sndL))).clm_comp inrL

/-- **Spectral theorem applicability for `L_J`** (line 210): `L_J` admits an orthonormal Hilbert
basis of eigenvectors in `[L²(Q)]²` with real eigenvalues. -/
theorem exists_orthonormal_eigenbasis_blockOpL {h : ℝ} (hh : 0 < h) (Q : Set Plane)
    (hQb : Bornology.IsBounded Q) {J : ℕ} {φ : Fin J → Plane → ℝ}
    (hφ : ∀ j : Fin J, MemLp (φ j) 2 (volume.restrict Q)) (μ : Fin J → ℝ) :
    ∃ (s : Set (BlockL2 Q)) (b : HilbertBasis s ℝ (BlockL2 Q)) (lam : s → ℝ),
      ∀ n : s, blockOpL hh Q hQb hφ μ (b n) = lam n • b n := by
  obtain ⟨s, b, lam, hb_coe, heig⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector
      (isCompactOperator_blockOpL hh Q hQb hφ μ)
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        (isSelfAdjoint_blockOpL hh Q hQb hφ μ))
  refine ⟨s, b, lam, fun n ↦ ?_⟩
  rw [show b n = (n : BlockL2 Q) from congrFun hb_coe n]
  exact (heig n).apply_eq_smul

/-! ### 4. Reformulated block equation (`\label{eq:vec_reform}`) and vanishing defect -/

/-- The second-component remainder `∫_Q r_J(t, x) D_{M_{12}}(t) d²t` in `\label{eq:vec_reform}`
(line 205, where `remainderKernelR h Q φ x t` encodes the paper's `r_J(t, x)`). -/
def vecReformRemainder (h : ℝ) (Q : Set Plane) {J : ℕ} (φ : Fin J → Plane → ℝ)
    (dM12 : Plane → ℝ) (x : Plane) : ℝ :=
  ∫ t in Q, remainderKernelR h Q φ x t * dM12 t

theorem vecReformRemainder_def (h : ℝ) (Q : Set Plane) {J : ℕ} (φ : Fin J → Plane → ℝ)
    (dM12 : Plane → ℝ) (x : Plane) :
    vecReformRemainder h Q φ dM12 x = ∫ t in Q, remainderKernelR h Q φ x t * dM12 t := by
  unfold vecReformRemainder; rfl

private lemma memLp_restrict_of_cont {Q : Set Plane} (hQb : Bornology.IsBounded Q)
    {f : Plane → ℝ} (hf : Continuous f) : MemLp f 2 (volume.restrict Q) := by
  have : Fact ((volume : Measure Plane) Q < ⊤) :=
    ⟨(measure_mono subset_closure).trans_lt hQb.isCompact_closure.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hQb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  have hae : ∀ᵐ x ∂(volume.restrict Q), x ∈ closure Q :=
    ae_mono (Measure.restrict_mono subset_closure le_rfl)
      (ae_restrict_mem isClosed_closure.measurableSet)
  exact MemLp.of_bound hf.aestronglyMeasurable C (hae.mono fun x hx ↦ hC x hx)

private lemma memLp_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → Plane → ℝ}
    {μ : Measure Plane} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Square-integrability of `vecReformRemainder` on `Q`. -/
theorem memLp_vecReformRemainder {h : ℝ} (hh : 0 < h) {Q : Set Plane}
    (hQb : Bornology.IsBounded Q) {J : ℕ} {φ : Fin J → Plane → ℝ}
    (hφ : ∀ j : Fin J, MemLp (φ j) 2 (volume.restrict Q))
    {dM12 : Plane → ℝ} (hd : MemLp dM12 2 (volume.restrict Q)) :
    MemLp (vecReformRemainder h Q φ dM12) 2 (volume.restrict Q) := by
  have : Fact ((volume : Measure Plane) Q < ⊤) :=
    ⟨(measure_mono subset_closure).trans_lt hQb.isCompact_closure.measure_lt_top⟩
  have hk3 : ∀ x : Plane, MemLp (fun t : Plane ↦ kernelK3 h (t - x)) 2 (volume.restrict Q) :=
    fun x ↦ memLp_restrict_of_cont hQb
      ((continuous_kernelK3 hh).comp (continuous_id.sub continuous_const))
  have h_all : ∀ j : Fin J,
      (opK3 hh Q hQb ((hφ j).toLp (φ j)) : Plane → ℝ) =ᵐ[volume.restrict Q]
        fun x : Plane ↦ ∫ y in Q, kernelK3 h (y - x) * φ j y := by
    intro j
    filter_upwards [coeFn_opK3 hh Q hQb ((hφ j).toLp (φ j))] with x hx
    rw [hx]
    refine integral_congr_ae ?_
    filter_upwards [(hφ j).coeFn_toLp] with y hy
    change kernelK3 h (x - y) * ((hφ j).toLp (φ j) : Plane → ℝ) y =
      kernelK3 h (y - x) * φ j y
    rw [hy, kernelK3_comm]
  have hae : vecReformRemainder h Q φ dM12 =ᵐ[volume.restrict Q]
      fun x : Plane ↦
        (∑ j : Fin J,
          (∫ t in Q, φ j t * dM12 t) * (opK3 hh Q hQb ((hφ j).toLp (φ j)) : Plane → ℝ) x) -
        (opK3 hh Q hQb (hd.toLp dM12) : Plane → ℝ) x := by
    filter_upwards [(ae_ball_iff (Finset.countable_toSet Finset.univ)).mpr fun j _ ↦ h_all j,
      coeFn_opK3 hh Q hQb (hd.toLp dM12)] with x hall hx_d
    rw [vecReformRemainder_def]
    have hsplit : ∫ t in Q, remainderKernelR h Q φ x t * dM12 t =
        (∑ j : Fin J, (∫ t in Q, φ j t * dM12 t) * (∫ y in Q, kernelK3 h (y - x) * φ j y)) -
          ∫ t in Q, kernelK3 h (t - x) * dM12 t := by
      let f : Fin J → Plane → ℝ := fun j t ↦
        (∫ y in Q, kernelK3 h (y - x) * φ j y) * (φ j t * dM12 t)
      have hfun : (fun t : Plane ↦ remainderKernelR h Q φ x t * dM12 t) =
          fun t : Plane ↦ (∑ j : Fin J, f j t) - kernelK3 h (t - x) * dM12 t := by
        ext t; simp only [f, remainderKernelR_def, sub_mul, Finset.sum_mul]
        refine congrArg (· - _) (Finset.sum_congr rfl fun j _ ↦ by ring)
      have hint_f : ∀ j ∈ (Finset.univ : Finset (Fin J)),
          Integrable (f j) (volume.restrict Q) := fun j _ ↦
        (((hφ j).integrable_mul hd).const_mul _).congr
          (.of_forall fun t ↦ by simp only [f, Pi.mul_apply]; ring)
      rw [hfun, integral_sub (integrable_finsetSum Finset.univ hint_f)
        (((hk3 x).integrable_mul hd).congr (.of_forall fun t ↦ by simp [Pi.mul_apply])),
        integral_finsetSum Finset.univ hint_f]
      refine congrArg (· - _) (Finset.sum_congr rfl fun j _ ↦ ?_)
      dsimp only [f]; rw [integral_const_mul]; ring
    rw [hsplit, hx_d]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hall j hj]
    · refine integral_congr_ae ?_
      filter_upwards [hd.coeFn_toLp] with t ht
      change kernelK3 h (t - x) * dM12 t = kernelK3 h (x - t) * (hd.toLp dM12 : Plane → ℝ) t
      rw [ht, kernelK3_comm]
  exact ((memLp_finset_sum_aux (Finset.univ : Finset (Fin J)) fun j _ ↦
    (Lp.memLp _).const_mul _).sub (Lp.memLp _)).ae_eq hae.symm

/-- **Reformulated block equation (`\label{eq:vec_reform}`, lines 196–209)**:
for eigenmodes `(φ_j, μ_j)_{j < J}` of `K_{12} ⋆_Q` on `Q` with `μ_j ≠ 0`,
`L_J [D_{M_{12}}, M_3]^T = [B_3^{meas}, S_J B_3^{meas}]^T - [0, ∫_Q r_J(t, ·) D_{M_{12}}(t) d²t]^T`
in `[L²(Q)]²`. -/
theorem vec_reform_eq {h : ℝ} (hh : 0 < h) {Q : Set Plane} (hQ : IsOpen Q)
    (hQb : Bornology.IsBounded Q) (M₁ M₂ : TauCeti.W1p (volume : Measure Plane) ⊤ 2)
    (hsupp₁ : tsupport (TauCeti.W1p.value M₁ : Plane → ℝ) ⊆ Q)
    (hsupp₂ : tsupport (TauCeti.W1p.value M₂ : Plane → ℝ) ⊆ Q)
    {M₃ : Plane → ℝ} (hM₃ : MemLp M₃ 2 (volume.restrict Q))
    {J : ℕ} {φ : Fin J → Plane → ℝ} (hφ : ∀ j : Fin J, MemLp (φ j) 2 (volume.restrict Q))
    {μ : Fin J → ℝ} (hμ : ∀ j : Fin J, μ j ≠ 0)
    (heig : ∀ j : Fin J, ∀ t ∈ Q, ∫ y in Q, kernelK12 h (t - y) * φ j y = μ j * φ j t)
    (b3Meas : L2Q Q)
    (hb3 : (b3Meas : Plane → ℝ) =ᵐ[volume.restrict Q]
      forwardB3 h Q (TauCeti.W1p.value M₁) (TauCeti.W1p.value M₂) M₃) :
    let dM12Lp : L2Q Q := (memLp_divM12_restrict M₁ M₂ Q).toLp (divM12 M₁ M₂)
    let m3Lp : L2Q Q := hM₃.toLp M₃
    let remLp : L2Q Q := (memLp_vecReformRemainder hh hQb hφ
      (memLp_divM12_restrict M₁ M₂ Q)).toLp (vecReformRemainder h Q φ (divM12 M₁ M₂))
    blockOpL hh Q hQb hφ μ (WithLp.toLp 2 (dM12Lp, m3Lp)) =
      WithLp.toLp 2 (b3Meas, auxOpS hh Q hQb hφ μ b3Meas) - WithLp.toLp 2 (0, remLp) := by
  intro dM12Lp m3Lp remLp
  have : Fact ((volume : Measure Plane) Q < ⊤) :=
    ⟨(measure_mono subset_closure).trans_lt hQb.isCompact_closure.measure_lt_top⟩
  let dM12 := divM12 M₁ M₂
  have hd : MemLp dM12 2 (volume.restrict Q) := memLp_divM12_restrict M₁ M₂ Q
  have hd_int : Integrable dM12 (volume.restrict Q) := hd.integrable (by norm_num)
  have hcross : auxOpS hh Q hQb hφ μ (opK12 hh Q hQb dM12Lp) = opK3 hh Q hQb dM12Lp + remLp := by
    refine Lp.ext ?_
    filter_upwards [coeFn_auxOpS hh Q hQb hφ μ (opK12 hh Q hQb dM12Lp),
      Lp.coeFn_add (opK3 hh Q hQb dM12Lp) remLp,
      coeFn_opK3 hh Q hQb dM12Lp,
      (memLp_vecReformRemainder hh hQb hφ hd).coeFn_toLp] with x hs hadd hk3 hrem
    rw [hs, hadd, Pi.add_apply, hk3, hrem]
    have h_op12 : ∫ y in Q, auxKernelS h Q φ μ x y * (opK12 hh Q hQb dM12Lp : Plane → ℝ) y =
        ∫ y in Q, auxKernelS h Q φ μ x y * (∫ t in Q, kernelK12 h (y - t) * dM12 t) := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_opK12 hh Q hQb dM12Lp] with y hy
      rw [hy]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hd.coeFn_toLp] with t ht
      rw [ht]
    rw [h_op12]
    let μQ : Measure Plane := volume.restrict Q
    have hS_mem : MemLp (auxKernelS h Q φ μ x) 2 μQ := by
      have heqS : auxKernelS h Q φ μ x =
          fun y : Plane ↦ ∑ j : Fin J, ((∫ z in Q, kernelK3 h (z - x) * φ j z) / μ j) * φ j y := by
        ext y; exact auxKernelS_eq_sum_kernelK3 h Q φ μ x y
      rw [heqS]
      exact memLp_finset_sum_aux (Finset.univ : Finset (Fin J)) fun j _ ↦ (hφ j).const_mul _
    obtain ⟨Ck, hCk⟩ :=
      (hQb.isCompact_closure.prod hQb.isCompact_closure).exists_bound_of_continuousOn
        ((continuous_kernelK12 hh).comp (continuous_fst.sub continuous_snd)).continuousOn
    have hae_cl : ∀ᵐ y ∂μQ, y ∈ closure Q :=
      ae_mono (Measure.restrict_mono subset_closure le_rfl)
        (ae_restrict_mem isClosed_closure.measurableSet)
    have h_fubini_int : Integrable
        (Function.uncurry fun y t : Plane ↦
          auxKernelS h Q φ μ x y * (kernelK12 h (y - t) * dM12 t))
        (μQ.prod μQ) := by
      have haesm : AEStronglyMeasurable
          (Function.uncurry fun y t : Plane ↦
            auxKernelS h Q φ μ x y * (kernelK12 h (y - t) * dM12 t))
          (μQ.prod μQ) := by
        have h1 : AEStronglyMeasurable (fun p : Plane × Plane ↦ auxKernelS h Q φ μ x p.1)
            (μQ.prod μQ) :=
          hS_mem.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst
        have h2 : AEStronglyMeasurable (fun p : Plane × Plane ↦ kernelK12 h (p.1 - p.2))
            (μQ.prod μQ) :=
          ((continuous_kernelK12 hh).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
        have h3 : AEStronglyMeasurable (fun p : Plane × Plane ↦ dM12 p.2) (μQ.prod μQ) :=
          hd.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd
        exact h1.mul (h2.mul h3)
      rw [MeasureTheory.integrable_prod_iff haesm]
      have h_slice : ∀ y ∈ closure Q,
          Integrable (fun t : Plane ↦
            auxKernelS h Q φ μ x y * (kernelK12 h (y - t) * dM12 t)) μQ := by
        intro y hy
        have hk_bdd : ∀ᵐ t ∂μQ, ‖kernelK12 h (y - t)‖ ≤ Ck :=
          hae_cl.mono fun t ht ↦ hCk (y, t) ⟨hy, ht⟩
        have hk_meas : AEStronglyMeasurable (fun t : Plane ↦ kernelK12 h (y - t)) μQ :=
          ((continuous_kernelK12 hh).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        exact (hd_int.bdd_mul hk_meas hk_bdd).const_mul _
      refine ⟨hae_cl.mono h_slice, ?_⟩
      have h_dom : Integrable (fun y : Plane ↦
          ‖auxKernelS h Q φ μ x y‖ * (Ck * ∫ t, ‖dM12 t‖ ∂μQ)) μQ :=
        (hS_mem.integrable (by norm_num)).norm.mul_const _
      refine h_dom.mono' haesm.norm.integral_prod_right' ?_
      filter_upwards [hae_cl] with y hy
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      calc ∫ t, ‖auxKernelS h Q φ μ x y * (kernelK12 h (y - t) * dM12 t)‖ ∂μQ
          ≤ ∫ t, ‖auxKernelS h Q φ μ x y‖ * (Ck * ‖dM12 t‖) ∂μQ := by
              refine integral_mono_ae (h_slice y hy).norm
                ((hd_int.norm.const_mul Ck).const_mul _) ?_
              filter_upwards [hae_cl] with t ht
              rw [norm_mul, norm_mul]
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              exact mul_le_mul_of_nonneg_right (hCk (y, t) ⟨hy, ht⟩) (norm_nonneg _)
        _ = ‖auxKernelS h Q φ μ x y‖ * (Ck * ∫ t, ‖dM12 t‖ ∂μQ) := by
              rw [integral_const_mul, integral_const_mul]
    have h_swap : (∫ y in Q, auxKernelS h Q φ μ x y * (∫ t in Q, kernelK12 h (y - t) * dM12 t)) =
        ∫ t in Q, (∫ y in Q, kernelK12 h (t - y) * auxKernelS h Q φ μ x y) * dM12 t := by
      calc (∫ y in Q, auxKernelS h Q φ μ x y * (∫ t in Q, kernelK12 h (y - t) * dM12 t))
          = ∫ y in Q, ∫ t in Q, auxKernelS h Q φ μ x y * (kernelK12 h (y - t) * dM12 t) := by
              refine integral_congr_ae (.of_forall fun y ↦ ?_)
              dsimp only; rw [integral_const_mul]
        _ = ∫ t in Q, ∫ y in Q, auxKernelS h Q φ μ x y * (kernelK12 h (y - t) * dM12 t) :=
              MeasureTheory.integral_integral_swap h_fubini_int
        _ = ∫ t in Q, (∫ y in Q, kernelK12 h (t - y) * auxKernelS h Q φ μ x y) * dM12 t := by
              refine integral_congr_ae (.of_forall fun t ↦ ?_)
              dsimp only; rw [← integral_mul_const]
              refine integral_congr_ae (.of_forall fun y ↦ ?_)
              dsimp only; rw [kernelK12_comm h y t]; ring
    rw [h_swap]
    have hk3_pt : ∀ t : Plane, MemLp (fun y : Plane ↦ kernelK3 h (t - y)) 2 (volume.restrict Q) :=
      fun t ↦ memLp_restrict_of_cont hQb
        ((continuous_kernelK3 hh).comp (continuous_const.sub continuous_id))
    have hrem_int : Integrable (fun t : Plane ↦ remainderKernelR h Q φ x t * dM12 t)
        (volume.restrict Q) := by
      have hr_mem : MemLp (fun t : Plane ↦ remainderKernelR h Q φ x t) 2 (volume.restrict Q) := by
        simp_rw [remainderKernelR_def]
        refine (memLp_finset_sum_aux (Finset.univ : Finset (Fin J)) fun j _ ↦
          (hφ j).const_mul _).sub ?_
        exact memLp_restrict_of_cont hQb
          ((continuous_kernelK3 hh).comp (continuous_id.sub continuous_const))
      exact (hr_mem.integrable_mul hd).congr (.of_forall fun t ↦ rfl)
    have h_inner : (∫ t in Q, (∫ y in Q, kernelK12 h (t - y) * auxKernelS h Q φ μ x y) * dM12 t) =
        ∫ t in Q, (kernelK3 h (x - t) * dM12 t + remainderKernelR h Q φ x t * dM12 t) := by
      refine setIntegral_congr_fun hQ.measurableSet fun t ht ↦ ?_
      rw [integral_kernelK12_mul_auxKernelS hh hQb hφ hμ heig ht, add_mul, kernelK3_comm h t x]
    rw [h_inner, integral_add (((hk3_pt x).integrable_mul hd).congr
      (.of_forall fun t ↦ by simp [Pi.mul_apply]))
      hrem_int, ← vecReformRemainder_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hd.coeFn_toLp] with t ht
    rw [ht]
  obtain ⟨hinit1, hinit2⟩ :=
    vec_reform_init hh hQ hQb M₁ M₂ hsupp₁ hsupp₂ hM₃ hφ μ b3Meas hb3
  rw [blockOpL_apply, hinit1, ← hinit2, hcross]
  refine (WithLp.ofLp_injective (p := 2) (V := L2Q Q × L2Q Q)) ?_
  refine Prod.ext (by simp) (by simp; dsimp only [m3Lp]; abel)

/-- **Vanishing of the block defect as `J → ∞`** (line 209): for any orthonormal Hilbert basis
`(b_n)_{n : ℕ}` of `L²(Q)`, the `L²(Q)`-norm of `∫_Q r_J(t, ·) D_{M_{12}}(t) d²t` converges to `0`
as `J → ∞`. -/
theorem tendsto_vecReformRemainder_norm_zero {h : ℝ} (hh : 0 < h) {Q : Set Plane}
    (hQ : IsOpen Q) (hQb : Bornology.IsBounded Q)
    (M₁ M₂ : TauCeti.W1p (volume : Measure Plane) ⊤ 2)
    (b : HilbertBasis ℕ ℝ (L2Q Q)) :
    Tendsto
      (fun J : ℕ ↦
        ‖(memLp_vecReformRemainder hh hQb (fun j : Fin J ↦ Lp.memLp (b j))
          (memLp_divM12_restrict M₁ M₂ Q)).toLp
          (vecReformRemainder h Q (fun j : Fin J ↦ (b j : Plane → ℝ)) (divM12 M₁ M₂))‖)
      atTop (nhds 0) := by
  have hQvol : (volume : Measure Plane) Q < ⊤ :=
    (measure_mono subset_closure).trans_lt hQb.isCompact_closure.measure_lt_top
  have : Fact ((volume : Measure Plane) Q < ⊤) := ⟨hQvol⟩
  let dM12 := divM12 M₁ M₂
  have hd : MemLp dM12 2 (volume.restrict Q) := memLp_divM12_restrict M₁ M₂ Q
  let dM12Lp : L2Q Q := hd.toLp dM12
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C : ℝ := Real.sqrt ((volume Q).toReal * ‖dM12Lp‖ ^ 2) + 1
  have hC : 0 < C := by positivity
  have hδ : 0 < ε / C := div_pos hε hC
  obtain ⟨J₀, hJ₀⟩ := tendsto_uniform_remainderKernelR hh hQb b hδ
  refine ⟨J₀, fun J hJ ↦ ?_⟩
  let remLp : L2Q Q :=
    (memLp_vecReformRemainder hh hQb (fun j : Fin J ↦ Lp.memLp (b j)) hd).toLp
      (vecReformRemainder h Q (fun j : Fin J ↦ (b j : Plane → ℝ)) dM12)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg remLp)]
  have hpt : ∀ x ∈ Q, (vecReformRemainder h Q (fun j : Fin J ↦ (b j : Plane → ℝ)) dM12 x) ^ 2 ≤
      (ε / C) ^ 2 * ‖dM12Lp‖ ^ 2 := by
    intro x hx
    have hr_mem : MemLp (fun t : Plane ↦
        remainderKernelR h Q (fun j : Fin J ↦ (b j : Plane → ℝ)) x t) 2 (volume.restrict Q) := by
      simp_rw [remainderKernelR_def]
      refine (memLp_finset_sum_aux (Finset.univ : Finset (Fin J)) fun j _ ↦
        (Lp.memLp (b j)).const_mul _).sub ?_
      exact memLp_restrict_of_cont hQb
        ((continuous_kernelK3 hh).comp (continuous_id.sub continuous_const))
    let rLp : L2Q Q := hr_mem.toLp _
    have hinner : vecReformRemainder h Q (fun j : Fin J ↦ (b j : Plane → ℝ)) dM12 x =
        ⟪rLp, dM12Lp⟫ := by
      rw [vecReformRemainder_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hr_mem.coeFn_toLp, hd.coeFn_toLp] with t hrt hdt
      rw [hrt, hdt, RCLike.inner_apply, conj_trivial, mul_comm]
    have hcs : (vecReformRemainder h Q (fun j : Fin J ↦ (b j : Plane → ℝ)) dM12 x) ^ 2 ≤
        ‖rLp‖ ^ 2 * ‖dM12Lp‖ ^ 2 := by
      rw [hinner, ← mul_pow]
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact abs_real_inner_le_norm rLp dM12Lp)
    have hr_norm : ‖rLp‖ ^ 2 < (ε / C) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have heq_int : ∫ t in Q, inner ℝ (rLp t) (rLp t) =
          ∫ t in Q, (remainderKernelR h Q (fun j : Fin J ↦ (b j : Plane → ℝ)) x t) ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [hr_mem.coeFn_toLp] with t hrt
        rw [hrt, RCLike.inner_apply, conj_trivial, sq]
      rw [heq_int]
      exact hJ₀ J hJ x hx
    exact hcs.trans (mul_le_mul_of_nonneg_right hr_norm.le (sq_nonneg _))
  have hnorm_sq : ‖remLp‖ ^ 2 ≤ ((ε / C) ^ 2 * ‖dM12Lp‖ ^ 2) * (volume Q).toReal := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have heq_int : ∫ x in Q, inner ℝ (remLp x) (remLp x) =
        ∫ x in Q, (vecReformRemainder h Q (fun j : Fin J ↦ (b j : Plane → ℝ)) dM12 x) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_vecReformRemainder hh hQb (fun j : Fin J ↦ Lp.memLp (b j))
        hd).coeFn_toLp] with x hrx
      rw [hrx, RCLike.inner_apply, conj_trivial, sq]
    rw [heq_int]
    calc ∫ x in Q, (vecReformRemainder h Q (fun j : Fin J ↦ (b j : Plane → ℝ)) dM12 x) ^ 2
        ≤ ∫ _ in Q, ((ε / C) ^ 2 * ‖dM12Lp‖ ^ 2) := by
            refine integral_mono_ae
              (memLp_vecReformRemainder hh hQb (fun j : Fin J ↦ Lp.memLp (b j))
                hd).integrable_sq
              (integrableOn_const (hs := hQvol.ne)) ?_
            filter_upwards [ae_restrict_mem hQ.measurableSet] with x hx
            exact hpt x hx
      _ = ((ε / C) ^ 2 * ‖dM12Lp‖ ^ 2) * (volume Q).toReal := by
            simp [Measure.real, mul_comm]
  have hbound_lt : ((ε / C) ^ 2 * ‖dM12Lp‖ ^ 2) * (volume Q).toReal < ε ^ 2 := by
    have h1 : ((ε / C) ^ 2 * ‖dM12Lp‖ ^ 2) * (volume Q).toReal =
        (ε / C) ^ 2 * ((volume Q).toReal * ‖dM12Lp‖ ^ 2) := by ring
    have h2 : (volume Q).toReal * ‖dM12Lp‖ ^ 2 < C ^ 2 := by
      have hsq : Real.sqrt ((volume Q).toReal * ‖dM12Lp‖ ^ 2) ^ 2 =
          (volume Q).toReal * ‖dM12Lp‖ ^ 2 :=
        Real.sq_sqrt (by positivity)
      dsimp only [C]
      nlinarith [Real.sqrt_nonneg ((volume Q).toReal * ‖dM12Lp‖ ^ 2)]
    rw [h1]
    calc (ε / C) ^ 2 * ((volume Q).toReal * ‖dM12Lp‖ ^ 2)
        < (ε / C) ^ 2 * C ^ 2 := mul_lt_mul_of_pos_left h2 (sq_pos_of_pos hδ)
      _ = ε ^ 2 := by field_simp [hC.ne']
  simpa [abs_of_nonneg (norm_nonneg remLp), abs_of_pos hε] using
    (sq_lt_sq (a := ‖remLp‖) (b := ε)).mp (hnorm_sq.trans_lt hbound_lt)

end Papers.arxiv_2411_09331
