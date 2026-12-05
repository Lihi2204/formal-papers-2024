/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenguo Liang, Zhengce Zhang, "A priori
   estimates and Liouville-type theorems for the semilinear parabolic equations involving the
   nonlinear gradient source", arXiv:2408.02893, https://arxiv.org/abs/2408.02893, DOI:
   https://doi.org/10.1007/s00526-024-02907-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2408_02893.Defs
import PaperLib.Analysis.PDE.SemilinearHeat.QuittnerSouplet
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral

/-!
# Section 3 Integral Bernstein Identities (`arXiv:2408.02893v1`)

This module specializes the Quittner--Souplet integral Bernstein inequality (`lem:souplet`),
establishes space-time integration-by-parts identities for `C^{2,1}` functions via time
mollification, and provides space-time integrability and constant-shift helpers used by Section 3
estimates in `IntegralBernstein.lean`.

## Main declarations

* `Papers.arxiv_2408_02893.lem_souplet`: Euclidean specialization of Quittner--Souplet (`a : ℝ`).
* `Papers.arxiv_2408_02893.lem_souplet_zero`: `a = 0` specialization used in `est:u^2p`.
* `Papers.arxiv_2408_02893.setIntegral_time_ibp`: time integration by parts on `Ω × I`.
* `Papers.arxiv_2408_02893.setIntegral_space_ibp_rpow_mul_grad`: spatial Green identity for
  `v^{p-1} |∇ v|^2` on `Ω`.
* `Papers.arxiv_2408_02893.setIntegral_mixed_time_space_ibp`: mixed space-time gradient IBP
  for `C^{2,1}` functions via 1D time mollification.
* `Papers.arxiv_2408_02893.integrable_of_φ`,
  `Papers.arxiv_2408_02893.setIntegral_time_space_eq_prod`,
  `Papers.arxiv_2408_02893.prod_integrable_of_φ`,
  `Papers.arxiv_2408_02893.setIntegral_time_space_mono`,
  `Papers.arxiv_2408_02893.abs_setIntegral_time_space_le`,
  `Papers.arxiv_2408_02893.gradient_add_const`,
  `Papers.arxiv_2408_02893.laplacian_add_const`,
  `Papers.arxiv_2408_02893.isClassicalC21On_add_const`: space-time integration and positive-shift
  helpers.

## Source correspondence

* `main.tex` (`arXiv:2408.02893v1`):
  * Lemma `lem:souplet` (`main.tex:810-823`): `lem_souplet`, `lem_souplet_zero`.
  * Space-time and spatial integration-by-parts steps in `est:u^2p` (`main.tex:874-882`) and
    `\eqref{iint v_t}`, `\eqref{part-t-u}` (`main.tex:1022-1030`):
    `setIntegral_time_ibp`, `setIntegral_space_ibp_rpow_mul_grad`,
    `setIntegral_mixed_time_space_ibp`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ContDiff Gradient InnerProductSpace Laplacian

namespace Papers.arxiv_2408_02893

section Souplet

/-- Specialization of `InnerProductSpace.quittnerSouplet_setIntegral_le` to
`EuclideanSpace ℝ (Fin N)` for `0 < N`, matching Lemma `lem:souplet` (`main.tex:810-823`)
for all `a, k : ℝ`. -/
theorem lem_souplet {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {φ v : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_cpt : HasCompactSupport φ)
    (hφ_supp : tsupport φ ⊆ Ω) (hφ_nonneg : ∀ x, 0 ≤ φ x)
    (hv : ContDiffOn ℝ 2 v Ω) (hv_pos : ∀ x ∈ Ω, 0 < v x) (a k : ℝ) :
    (((-((N : ℝ) - 1) / (N : ℝ) * k ^ 2 + (a - 1) * k - a * (a - 1) / 2) *
        ∫ x in Ω, φ x * v x ^ (a - 2) * ‖gradient v x‖ ^ 4) +
      (((N : ℝ) + 2) / (N : ℝ) * k - 3 / 2 * a) *
        (∫ x in Ω, φ x * v x ^ (a - 1) * ‖gradient v x‖ ^ 2 * Δ v x) +
      (-((N : ℝ) - 1) / (N : ℝ)) *
        ∫ x in Ω, φ x * v x ^ a * (Δ v x) ^ 2) ≤
      (1 / 2 : ℝ) * (∫ x in Ω, v x ^ a * ‖gradient v x‖ ^ 2 * Δ φ x) +
        (∫ x in Ω, v x ^ a * Δ v x * ⟪gradient v x, gradient φ x⟫_ℝ) +
        (a - k) * ∫ x in Ω, v x ^ (a - 1) * ‖gradient v x‖ ^ 2 *
          ⟪gradient v x, gradient φ x⟫_ℝ := by
  have hfin : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by
    simpa [finrank_euclideanSpace_fin] using hN
  have h := InnerProductSpace.quittnerSouplet_setIntegral_le (μ := volume) hfin hΩ hφ hφ_cpt
    hφ_supp hφ_nonneg hv hv_pos a k
  simp only [finrank_euclideanSpace_fin] at h
  exact h

/-- The `a = 0` specialization of `lem_souplet` used in the proof of `est:u^2p`
(`main.tex:856-864`). -/
theorem lem_souplet_zero {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {φ v : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_cpt : HasCompactSupport φ)
    (hφ_supp : tsupport φ ⊆ Ω) (hφ_nonneg : ∀ x, 0 ≤ φ x)
    (hv : ContDiffOn ℝ 2 v Ω) (hv_pos : ∀ x ∈ Ω, 0 < v x) (k : ℝ) :
    (((-((N : ℝ) - 1) / (N : ℝ) * k ^ 2 - k) *
        ∫ x in Ω, φ x * v x ^ (-2 : ℝ) * ‖gradient v x‖ ^ 4) +
      (((N : ℝ) + 2) / (N : ℝ) * k) *
        (∫ x in Ω, φ x * v x ^ (-1 : ℝ) * ‖gradient v x‖ ^ 2 * Δ v x) +
      (-((N : ℝ) - 1) / (N : ℝ)) *
        ∫ x in Ω, φ x * (Δ v x) ^ 2) ≤
      (1 / 2 : ℝ) * (∫ x in Ω, ‖gradient v x‖ ^ 2 * Δ φ x) +
        (∫ x in Ω, Δ v x * ⟪gradient v x, gradient φ x⟫_ℝ) -
        k * ∫ x in Ω, v x ^ (-1 : ℝ) * ‖gradient v x‖ ^ 2 *
          ⟪gradient v x, gradient φ x⟫_ℝ := by
  have h0 := lem_souplet hN hΩ hφ hφ_cpt hφ_supp hφ_nonneg hv hv_pos 0 k
  simp only [Real.rpow_zero, sub_zero, zero_sub, mul_one, one_mul, mul_zero, zero_mul] at h0
  simpa [sub_eq_add_neg, neg_mul] using h0

end Souplet

section SpaceTimeHelpers

theorem φ_eq_zero_of_notMem {E : Type*} [TopologicalSpace E] {φ : E → ℝ → ℝ}
    (x : E) (t : ℝ) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : φ x t = 0 :=
  image_eq_zero_of_notMem_tsupport (f := Function.uncurry φ) h

private lemma φ_ev_zero_t {E : Type*} [TopologicalSpace E] {φ : E → ℝ → ℝ}
    (x : E) (t : ℝ) (h : (x, t) ∉ tsupport (Function.uncurry φ)) :
    φ x =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
  Filter.eventually_of_mem ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
    ((isClosed_tsupport (Function.uncurry φ)).isOpen_compl.mem_nhds h))
    fun s hs ↦ φ_eq_zero_of_notMem x s hs

private lemma φ_ev_zero_x {E : Type*} [TopologicalSpace E] {φ : E → ℝ → ℝ}
    (x : E) (t : ℝ) (h : (x, t) ∉ tsupport (Function.uncurry φ)) :
    (fun y ↦ φ y t) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
  Filter.eventually_of_mem ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
    ((isClosed_tsupport (Function.uncurry φ)).isOpen_compl.mem_nhds h))
    fun y hy ↦ φ_eq_zero_of_notMem y t hy

theorem φ_slice_tsupport_subset {E : Type*} [TopologicalSpace E]
    {Ω : Set E} {I : Set ℝ} {φ : E → ℝ → ℝ}
    (hφ_supp : tsupport (Function.uncurry φ) ⊆ Ω ×ˢ I) (t : ℝ) :
    tsupport (fun y ↦ φ y t) ⊆ Ω := fun x hx ↦ by
  by_contra h
  exact (notMem_tsupport_iff_eventuallyEq.mpr
    (φ_ev_zero_x x t fun hk ↦ h (hφ_supp hk).1)) hx

private lemma deriv_φ_eq_zero_of_notMem {E : Type*} [TopologicalSpace E] {φ : E → ℝ → ℝ}
    (x : E) (t : ℝ) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : deriv (φ x) t = 0 := by
  simpa using (φ_ev_zero_t x t h).deriv_eq

private lemma gradient_φ_eq_zero_of_notMem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ → ℝ}
    (x : E) (t : ℝ) (h : (x, t) ∉ tsupport (Function.uncurry φ)) :
    gradient (fun y ↦ φ y t) x = 0 := by
  simp [gradient, (φ_ev_zero_x x t h).fderiv_eq]

theorem laplacian_φ_eq_zero_of_notMem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : E → ℝ → ℝ}
    (x : E) (t : ℝ) (h : (x, t) ∉ tsupport (Function.uncurry φ)) :
    Δ (fun y ↦ φ y t) x = 0 := by
  have hf1 : fderiv ℝ (fun y ↦ φ y t) =ᶠ[𝓝 x] fun _ ↦ (0 : E →L[ℝ] ℝ) :=
    (φ_ev_zero_x x t h).eventually_nhds.mono fun y hy ↦ by
      simpa using Filter.EventuallyEq.fderiv_eq hy
  rw [TauCeti.laplacian_eq_traceL, hf1.fderiv_eq]; simp

theorem φ_slice_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ → ℝ} {n : ℕ∞} (hφ : ContDiff ℝ n (Function.uncurry φ)) (t : ℝ) :
    ContDiff ℝ n (fun x ↦ φ x t) :=
  hφ.comp (contDiff_id.prodMk contDiff_const)

private lemma φ_time_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ → ℝ} {n : ℕ∞} (hφ : ContDiff ℝ n (Function.uncurry φ)) (x : E) :
    ContDiff ℝ n (φ x) :=
  hφ.comp (contDiff_const.prodMk contDiff_id)

theorem φ_slice_hasCompactSupport {E : Type*} [TopologicalSpace E] [T2Space E]
    {φ : E → ℝ → ℝ} (hφ_cpt : HasCompactSupport (Function.uncurry φ)) (t : ℝ) :
    HasCompactSupport (fun x ↦ φ x t) :=
  HasCompactSupport.of_support_subset_isCompact (hφ_cpt.isCompact.image continuous_fst)
    fun x hx ↦ by
      by_contra hnot; exact hx (φ_eq_zero_of_notMem x t fun hmem ↦ hnot ⟨(x, t), hmem, rfl⟩)

private lemma φ_time_hasCompactSupport {E : Type*} [TopologicalSpace E]
    {φ : E → ℝ → ℝ} (hφ_cpt : HasCompactSupport (Function.uncurry φ)) (x : E) :
    HasCompactSupport (φ x) :=
  HasCompactSupport.of_support_subset_isCompact (hφ_cpt.isCompact.image continuous_snd)
    fun t ht ↦ by
      by_contra hnot; exact ht (φ_eq_zero_of_notMem x t fun hmem ↦ hnot ⟨(x, t), hmem, rfl⟩)

theorem continuous_deriv_φ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ → ℝ} (hφ : ContDiff ℝ 1 (Function.uncurry φ)) :
    Continuous (fun z : E × ℝ ↦ deriv (φ z.1) z.2) := by
  refine ((hφ.continuous_fderiv one_ne_zero).clm_apply
    (continuous_const (y := ((0 : E), (1 : ℝ))))).congr fun z ↦ ?_
  have hmap : HasDerivAt (fun s : ℝ ↦ (z.1, s)) ((0 : E), (1 : ℝ)) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  exact ((hφ.differentiable one_ne_zero z).hasFDerivAt.comp_hasDerivAt z.2 hmap).deriv.symm

theorem continuous_gradient_φ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : E → ℝ → ℝ} (hφ : ContDiff ℝ 1 (Function.uncurry φ)) :
    Continuous (fun z : E × ℝ ↦ gradient (fun y ↦ φ y z.2) z.1) := by
  refine ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
    (((ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip
      (ContinuousLinearMap.inl ℝ E ℝ)).continuous.comp
      (hφ.continuous_fderiv one_ne_zero))).congr fun z ↦ ?_
  have hmap : HasFDerivAt (fun y : E ↦ (y, z.2)) (ContinuousLinearMap.inl ℝ E ℝ) z.1 :=
    (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
  have hcomp := (hφ.differentiable one_ne_zero z).hasFDerivAt.comp z.1 hmap
  rw [gradient, show fderiv ℝ (fun y : E ↦ φ y z.2) z.1 =
    (fderiv ℝ (Function.uncurry φ) z).comp (ContinuousLinearMap.inl ℝ E ℝ) from hcomp.fderiv]; rfl

theorem continuous_laplacian_φ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {φ : E → ℝ → ℝ} (hφ : ContDiff ℝ 2 (Function.uncurry φ)) :
    Continuous (fun z : E × ℝ ↦ Δ (fun y ↦ φ y z.2) z.1) := by
  let inl := ContinuousLinearMap.inl ℝ E ℝ
  let R : (E × ℝ →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip inl
  have hc : Continuous (fun z : E × ℝ ↦
      TauCeti.traceL (R.comp ((fderiv ℝ (fderiv ℝ (Function.uncurry φ)) z).comp inl))) :=
    (TauCeti.traceL (E := E) (F := ℝ)).continuous.comp
      (continuous_const.clm_comp
        (((hφ.fderiv_right (by norm_num)).continuous_fderiv one_ne_zero).clm_comp
          continuous_const))
  refine hc.congr fun z ↦ ?_
  have hfn : fderiv ℝ (fun w ↦ φ w z.2) = fun y ↦
      R (fderiv ℝ (Function.uncurry φ) (y, z.2)) := funext fun y ↦ by
    have hmap : HasFDerivAt (fun w : E ↦ (w, z.2)) inl y :=
      (hasFDerivAt_id y).prodMk (hasFDerivAt_const z.2 y)
    exact ((hφ.differentiable (by norm_num) (y, z.2)).hasFDerivAt.comp y hmap).fderiv
  have hmap : HasFDerivAt (fun y : E ↦ (y, z.2)) inl z.1 :=
    (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
  have hfd2 : HasFDerivAt (fun y : E ↦ R (fderiv ℝ (Function.uncurry φ) (y, z.2)))
      (R.comp ((fderiv ℝ (fderiv ℝ (Function.uncurry φ)) z).comp inl)) z.1 :=
    R.hasFDerivAt.comp z.1
      ((((hφ.fderiv_right (by norm_num)).differentiable one_ne_zero z).hasFDerivAt).comp
        z.1 hmap)
  rw [TauCeti.laplacian_eq_traceL, hfn, hfd2.fderiv]

private lemma continuous_extension_of_continuousOn_compact {E F : Type*} [TopologicalSpace E]
    [T2Space E] [TopologicalSpace F] [Zero F] {Ω : Set E} (hΩ : IsOpen Ω) {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (f : E → F) (hf : ContinuousOn f Ω)
    (hf0 : ∀ x ∉ K, f x = 0) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ Ω
  · exact hf.continuousAt (hΩ.mem_nhds hx)
  · have hev : f =ᶠ[𝓝 x] fun _ ↦ (0 : F) :=
      Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds fun h ↦ hx (hKΩ h))
        fun y hy ↦ hf0 y hy
    exact continuousAt_const.congr hev.symm

private lemma hasCompactSupport_of_vanish {α F : Type*} [TopologicalSpace α] [T2Space α]
    [Zero F] {K : Set α} (hK : IsCompact K) {f : α → F} (hf : ∀ x ∉ K, f x = 0) :
    HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ by
    by_contra hnot; exact hx (hf x hnot)

private lemma spatial_integrable_of_compact {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω K : Set E} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) {f : E → ℝ}
    (hf : ContinuousOn f Ω) (hf0 : ∀ x ∉ K, f x = 0) :
    Integrable f volume :=
  (continuous_extension_of_continuousOn_compact hΩ hK hKΩ f hf hf0).integrable_of_hasCompactSupport
    (hasCompactSupport_of_vanish hK hf0)

private lemma integrable_prod_of_continuousOn_compact {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) {I : Set ℝ} (hI : IsOpen I)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hφ_cpt : HasCompactSupport (Function.uncurry φ))
    (hφ_supp : tsupport (Function.uncurry φ) ⊆ Ω ×ˢ I)
    {f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Ω ×ˢ I))
    (hf0 : ∀ x t, (x, t) ∉ tsupport (Function.uncurry φ) → f x t = 0) :
    Integrable (Function.uncurry f) (volume.prod volume) :=
  (continuous_extension_of_continuousOn_compact (hΩ.prod hI) hφ_cpt.isCompact hφ_supp
    (Function.uncurry f) hf fun z hz ↦ hf0 z.1 z.2 hz).integrable_of_hasCompactSupport
    (hasCompactSupport_of_vanish hφ_cpt.isCompact fun z hz ↦ hf0 z.1 z.2 hz)

theorem setIntegral_time_space_eq_integral {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {φ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hφ_supp : tsupport (Function.uncurry φ) ⊆ Ω ×ˢ I)
    {f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hf0 : ∀ x t, (x, t) ∉ tsupport (Function.uncurry φ) → f x t = 0) :
    ∫ t in I, ∫ x in Ω, f x t = ∫ t, ∫ x, f x t := by
  have hinner : ∀ t, ∫ x in Ω, f x t = ∫ x, f x t := fun t ↦
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      hf0 x t fun h ↦ hx (hφ_supp h).1
  simp_rw [hinner]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
  simp [fun x ↦ hf0 x t fun h ↦ ht (hφ_supp h).2]

/-- Space-time time-derivative integration by parts on `Ω × I` for `C^{2,1}`-type functions `w`
and compactly supported `C¹` test functions `φ` with `tsupport (uncurry φ) ⊆ Ω ×ˢ I`. -/
theorem setIntegral_time_ibp {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) {I : Set ℝ} (hI : IsOpen I)
    {φ w : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hφ_cd : ContDiff ℝ 1 (Function.uncurry φ))
    (hφ_cpt : HasCompactSupport (Function.uncurry φ))
    (hφ_supp : tsupport (Function.uncurry φ) ⊆ Ω ×ˢ I)
    (hw_diff : ∀ x ∈ Ω, ContDiffOn ℝ 1 (w x) I)
    (hw_cont : ContinuousOn (Function.uncurry w) (Ω ×ˢ I))
    (hw_dt_cont : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ deriv (w z.1) z.2)
      (Ω ×ˢ I)) :
    ∫ t in I, ∫ x in Ω, φ x t * deriv (w x) t =
      -∫ t in I, ∫ x in Ω, deriv (φ x) t * w x t := by
  have hI1 := integrable_prod_of_continuousOn_compact hΩ hI hφ_cpt hφ_supp
    (f := fun x t ↦ φ x t * deriv (w x) t)
    ((hφ_cd.continuous.continuousOn).mul hw_dt_cont)
    fun x t h ↦ by simp [φ_eq_zero_of_notMem x t h]
  have hI2 := integrable_prod_of_continuousOn_compact hΩ hI hφ_cpt hφ_supp
    (f := fun x t ↦ deriv (φ x) t * w x t)
    (((continuous_deriv_φ hφ_cd).continuousOn).mul hw_cont)
    fun x t h ↦ by simp [deriv_φ_eq_zero_of_notMem x t h]
  have hI1s : Integrable (Function.uncurry fun t x ↦ φ x t * deriv (w x) t)
      (volume.prod volume) := hI1.swap
  have hI2s : Integrable (Function.uncurry fun t x ↦ deriv (φ x) t * w x t)
      (volume.prod volume) := hI2.swap
  rw [setIntegral_time_space_eq_integral hφ_supp fun x t h ↦ by simp [φ_eq_zero_of_notMem x t h],
    setIntegral_time_space_eq_integral hφ_supp fun x t h ↦ by
      simp [deriv_φ_eq_zero_of_notMem x t h],
    integral_integral_swap hI1s, integral_integral_swap hI2s, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hI1.prod_right_ae, hI2.prod_right_ae] with x hi1 hi2
  by_cases hx : x ∈ Ω
  · have hzero : ∫ t : ℝ, deriv (fun s ↦ φ x s * w x s) t = 0 := by
      have hcd : ContDiff ℝ 1 (fun s ↦ φ x s * w x s) := contDiff_iff_contDiffAt.mpr fun t ↦ by
        by_cases ht : t ∈ I
        · exact ((φ_time_contDiff hφ_cd x).contDiffAt).mul
            ((hw_diff x hx).contDiffAt (hI.mem_nhds ht))
        · have hev : (fun s ↦ φ x s * w x s) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
            (φ_ev_zero_t x t fun h ↦ ht (hφ_supp h).2).mono fun s hs ↦ by simp [hs]
          exact contDiffAt_const.congr_of_eventuallyEq hev
      simpa using TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hcd
        ((φ_time_hasCompactSupport hφ_cpt x).mul_right) (1 : ℝ)
    have hpt : (fun t ↦ deriv (fun s ↦ φ x s * w x s) t) =
        fun t ↦ deriv (φ x) t * w x t + φ x t * deriv (w x) t := funext fun t ↦ by
      by_cases ht : t ∈ I
      · exact (((φ_time_contDiff hφ_cd x).differentiable one_ne_zero t).hasDerivAt.mul
          ((((hw_diff x hx).differentiableOn one_ne_zero t ht).differentiableAt
            (hI.mem_nhds ht)).hasDerivAt)).deriv
      · have hnot : (x, t) ∉ tsupport (Function.uncurry φ) := fun h ↦ ht (hφ_supp h).2
        have hev : (fun s ↦ φ x s * w x s) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
          (φ_ev_zero_t x t hnot).mono fun s hs ↦ by simp [hs]
        rw [hev.deriv_eq, deriv_const, φ_eq_zero_of_notMem x t hnot,
          deriv_φ_eq_zero_of_notMem x t hnot]
        ring
    have hi1' : Integrable (fun t ↦ φ x t * deriv (w x) t) volume := hi1
    have hi2' : Integrable (fun t ↦ deriv (φ x) t * w x t) volume := hi2
    rw [hpt, integral_add hi2' hi1'] at hzero
    linarith
  · simp [fun t ↦ φ_eq_zero_of_notMem x t fun h ↦ hx (hφ_supp h).1,
      fun t ↦ deriv_φ_eq_zero_of_notMem x t fun h ↦ hx (hφ_supp h).1]

/-- Spatial Green's identity for `v^{p-1} |∇ v|^2` on `Ω` at fixed time `t ∈ I`, matching the
expansion of `J` in `est:u^2p` (`main.tex:880-881`). -/
theorem setIntegral_space_ibp_rpow_mul_grad {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) {I : Set ℝ} (_hI : IsOpen I)
    {φ v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hφ_cd : ContDiff ℝ 2 (Function.uncurry φ))
    (hφ_cpt : HasCompactSupport (Function.uncurry φ))
    (hφ_supp : tsupport (Function.uncurry φ) ⊆ Ω ×ˢ I)
    (hv : IsClassicalC21On Ω I v)
    (hv_pos : ∀ x ∈ Ω, ∀ t ∈ I, 0 < v x t)
    {p : ℝ} (hp : p ≠ 0) {t : ℝ} (ht : t ∈ I) :
    -∫ x in Ω, φ x t * v x t ^ (p - 1) * ‖gradient (fun y ↦ v y t) x‖ ^ 2 =
      (1 / p) * (∫ x in Ω, v x t ^ p *
          ⟪gradient (fun y ↦ v y t) x, gradient (fun y ↦ φ y t) x⟫_ℝ) +
        (1 / p) * ∫ x in Ω, φ x t * v x t ^ p * Δ (fun y ↦ v y t) x := by
  have hvc := isClassicalC21On_def.mp hv
  have hK : IsCompact (tsupport (fun x ↦ φ x t)) :=
    (φ_slice_hasCompactSupport hφ_cpt t).isCompact
  have hK_sub : tsupport (fun x ↦ φ x t) ⊆ Ω := fun x hx ↦ by
    by_contra hxΩ
    exact (notMem_tsupport_iff_eventuallyEq.mpr
      (φ_ev_zero_x x t fun h ↦ hxΩ (hφ_supp h).1)) hx
  obtain ⟨ψ, hψ_cd, hψ_rng, hψ_one, _, hψ_supp⟩ := hK.exists_contDiff_cutoff hΩ hK_sub
  let vExt : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ψ x * v x t + (1 - ψ x)
  have hvExt_cd : ContDiff ℝ 2 vExt := contDiff_iff_contDiffAt.mpr fun x ↦ by
    by_cases hx : x ∈ Ω
    · exact ((hψ_cd.of_le (by norm_num)).contDiffAt.mul
        ((hvc.2.2.1 t ht).contDiffAt (hΩ.mem_nhds hx))).add
          (contDiffAt_const.sub (hψ_cd.of_le (by norm_num)).contDiffAt)
    · have hev : vExt =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
        (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hψ_supp h)).mono fun y hy ↦ by
          simp [vExt, hy]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hvExt_pos : ∀ x, 0 < vExt x := fun x ↦ by
    by_cases hx : x ∈ Ω
    · obtain ⟨h0, h1⟩ := hψ_rng ⟨x, rfl⟩
      rcases eq_or_lt_of_le h0 with hψ0 | hψ0
      · simp [vExt, ← hψ0]
      · exact add_pos_of_pos_of_nonneg (mul_pos hψ0 (hv_pos x hx t ht)) (sub_nonneg.mpr h1)
    · simp [vExt, image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψ_supp h)]
  have hvExt_pow_cd : ContDiff ℝ 1 (fun x ↦ vExt x ^ p) := contDiff_iff_contDiffAt.mpr fun x ↦
    (Real.contDiffAt_rpow_const_of_ne (hvExt_pos x).ne').comp x
      ((hvExt_cd.of_le (by norm_num)).contDiffAt)
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ φ x t * vExt x ^ p
  have hibp := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume)
    hvExt_cd (((φ_slice_contDiff hφ_cd t).of_le (by norm_num)).mul hvExt_pow_cd)
    ((φ_slice_hasCompactSupport hφ_cpt t).mul_right)
  have hgrad_g : ∀ x, gradient g x = vExt x ^ p • gradient (fun y ↦ φ y t) x +
      (p * φ x t * vExt x ^ (p - 1)) • gradient vExt x := fun x ↦ by
    have hd1 := ((φ_slice_contDiff hφ_cd t).differentiable (by norm_num) x).hasFDerivAt
    have hd2 := (Real.hasDerivAt_rpow_const (p := p) (Or.inl (hvExt_pos x).ne')).comp_hasFDerivAt x
      ((hvExt_cd.differentiable (by norm_num) x).hasFDerivAt)
    apply ext_inner_right ℝ; intro w
    simp only [gradient, InnerProductSpace.toDual_symm_apply, inner_add_left, inner_smul_left,
      RCLike.conj_to_real]
    change fderiv ℝ g x w = _
    rw [show fderiv ℝ g x = _ from (hd1.fun_mul hd2).fderiv]; simp [smul_eq_mul]; ring
  have hvExt_eq : ∀ x ∈ tsupport (fun y ↦ φ y t), vExt =ᶠ[𝓝 x] fun y ↦ v y t := fun x hx ↦
    Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp (hψ_one hx))
      fun y (hy : ψ y = 1) ↦ by simp [vExt, hy]
  have hv_val (x) (hx : x ∈ tsupport (fun y ↦ φ y t)) : vExt x = v x t :=
    (hvExt_eq x hx).eq_of_nhds
  have hv_grad (x) (hx : x ∈ tsupport (fun y ↦ φ y t)) :
      gradient vExt x = gradient (fun y ↦ v y t) x := by simp [gradient, (hvExt_eq x hx).fderiv_eq]
  have hv_lap (x) (hx : x ∈ tsupport (fun y ↦ φ y t)) : Δ vExt x = Δ (fun y ↦ v y t) x := by
    have hf1 : fderiv ℝ vExt =ᶠ[𝓝 x] fderiv ℝ (fun y ↦ v y t) :=
      (hvExt_eq x hx).eventually_nhds.mono fun y hy ↦ Filter.EventuallyEq.fderiv_eq hy
    rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, hf1.fderiv_eq]
  have hlhs_pt : ∀ x, ⟪gradient vExt x, gradient g x⟫_ℝ =
      v x t ^ p * ⟪gradient (fun y ↦ v y t) x, gradient (fun y ↦ φ y t) x⟫_ℝ +
        p * (φ x t * v x t ^ (p - 1) * ‖gradient (fun y ↦ v y t) x‖ ^ 2) := fun x ↦ by
    by_cases hx : x ∈ tsupport (fun y ↦ φ y t)
    · rw [hgrad_g x, inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq, hv_val x hx, hv_grad x hx]; ring
    · have hφ0 : φ x t = 0 := image_eq_zero_of_notMem_tsupport (f := fun y ↦ φ y t) hx
      have hgf0 : gradient (fun y ↦ φ y t) x = 0 := by
        simp [gradient, fderiv_of_notMem_tsupport ℝ hx]
      have hev_g : g =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        (notMem_tsupport_iff_eventuallyEq.mp hx).mono fun y hy ↦ by simp [g, hy]
      simp [hφ0, hgf0, show gradient g x = 0 by simp [gradient, hev_g.fderiv_eq]]
  have hrhs_pt : ∀ x, g x * Δ vExt x = φ x t * v x t ^ p * Δ (fun y ↦ v y t) x := fun x ↦ by
    by_cases hx : x ∈ tsupport (fun y ↦ φ y t)
    · simp [g, hv_val x hx, hv_lap x hx, mul_assoc]
    · simp [g, image_eq_zero_of_notMem_tsupport (f := fun y ↦ φ y t) hx]
  have hgradv_cont : ContinuousOn (fun x ↦ gradient (fun y ↦ v y t) x) Ω :=
    hvc.2.2.2.2.2.1.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ ⟨hx, ht⟩
  have hv_cont : ContinuousOn (fun x ↦ v x t) Ω :=
    hvc.2.2.2.2.1.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ ⟨hx, ht⟩
  have hgradφ_cont : Continuous (fun x ↦ gradient (fun y ↦ φ y t) x) :=
    (continuous_gradient_φ (hφ_cd.of_le (by norm_num))).comp (continuous_id.prodMk continuous_const)
  have hint1 := spatial_integrable_of_compact hΩ hK hK_sub
    (f := fun x ↦ v x t ^ p * ⟪gradient (fun y ↦ v y t) x, gradient (fun y ↦ φ y t) x⟫_ℝ)
    ((hv_cont.rpow_const (p := p) fun x hx ↦ Or.inl (hv_pos x hx t ht).ne').mul
      (hgradv_cont.inner hgradφ_cont.continuousOn))
    fun x hx ↦ by simp [gradient, fderiv_of_notMem_tsupport ℝ hx]
  have hint2 := spatial_integrable_of_compact hΩ hK hK_sub
    (f := fun x ↦ p * (φ x t * v x t ^ (p - 1) * ‖gradient (fun y ↦ v y t) x‖ ^ 2))
    (continuousOn_const.mul ((((φ_slice_contDiff hφ_cd t).continuous.continuousOn).mul
      (hv_cont.rpow_const (p := p - 1) fun x hx ↦ Or.inl (hv_pos x hx t ht).ne')).mul
      (hgradv_cont.norm.pow 2)))
    fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport (f := fun y ↦ φ y t) hx]
  have hibp' : ∫ x, ⟪gradient vExt x, gradient g x⟫_ℝ = -∫ x, g x * Δ vExt x := hibp
  simp_rw [hlhs_pt, hrhs_pt] at hibp'
  rw [integral_add hint1 hint2, integral_const_mul] at hibp'
  have hs1 : ∫ x in Ω, φ x t * v x t ^ (p - 1) * ‖gradient (fun y ↦ v y t) x‖ ^ 2 =
      ∫ x, φ x t * v x t ^ (p - 1) * ‖gradient (fun y ↦ v y t) x‖ ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [φ_eq_zero_of_notMem x t fun h ↦ hx (hφ_supp h).1]
  have hs2 : ∫ x in Ω, v x t ^ p *
        ⟪gradient (fun y ↦ v y t) x, gradient (fun y ↦ φ y t) x⟫_ℝ =
      ∫ x, v x t ^ p * ⟪gradient (fun y ↦ v y t) x, gradient (fun y ↦ φ y t) x⟫_ℝ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [gradient_φ_eq_zero_of_notMem x t fun h ↦ hx (hφ_supp h).1]
  have hs3 : ∫ x in Ω, φ x t * v x t ^ p * Δ (fun y ↦ v y t) x =
      ∫ x, φ x t * v x t ^ p * Δ (fun y ↦ v y t) x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [φ_eq_zero_of_notMem x t fun h ↦ hx (hφ_supp h).1]
  rw [hs1, hs2, hs3]
  field_simp [hp]; linarith

private lemma contDiff_one_integral_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {κ : ℝ → ℝ} (hκ : Continuous κ) {S : Set ℝ} (hS : IsCompact S)
    (g : E × ℝ → F) (g' : E × ℝ → E →L[ℝ] F)
    (hg_cont : Continuous g) (hg'_cont : Continuous g')
    (hg_supp : ∀ x s, s ∉ S → g (x, s) = 0) (hg'_supp : ∀ x s, s ∉ S → g' (x, s) = 0)
    (hg_diff : ∀ x s, HasFDerivAt (fun y ↦ g (y, s)) (g' (x, s)) x) :
    ContDiff ℝ 1 (fun x ↦ ∫ s, κ s • g (x, s)) ∧
      (∀ x, fderiv ℝ (fun y ↦ ∫ s, κ s • g (y, s)) x = ∫ s, κ s • g' (x, s)) ∧
      ∀ x, Integrable (fun s ↦ κ s • g' (x, s)) volume := by
  have hF_int : ∀ x : E, Integrable (fun s ↦ κ s • g (x, s)) volume := fun x ↦
    (hκ.smul (hg_cont.comp ((continuous_const (y := x)).prodMk
      continuous_id))).integrable_of_hasCompactSupport
      (hasCompactSupport_of_vanish hS fun s hs ↦ by simp [hg_supp x s hs])
  have hF'_int : ∀ x : E, Integrable (fun s ↦ κ s • g' (x, s)) volume := fun x ↦
    (hκ.smul (hg'_cont.comp ((continuous_const (y := x)).prodMk
      continuous_id))).integrable_of_hasCompactSupport
      (hasCompactSupport_of_vanish hS fun s hs ↦ by simp [hg'_supp x s hs])
  have hbd : ∀ x₀ : E, ∃ C : ℝ, 0 ≤ C ∧
      ∀ y ∈ Metric.closedBall x₀ 1, ∀ s : ℝ, ‖κ s • g' (y, s)‖ ≤ S.indicator (fun _ ↦ C) s := by
    intro x₀
    by_cases hSne : S.Nonempty
    · obtain ⟨Mκ, hMκ⟩ := (hS.image hκ.norm).bddAbove
      obtain ⟨Mg, hMg⟩ := (((isCompact_closedBall x₀ 1).prod hS).image hg'_cont.norm).bddAbove
      refine ⟨max Mκ 0 * max Mg 0, by positivity, fun y hy s ↦ ?_⟩
      by_cases hs : s ∈ S
      · rw [Set.indicator_of_mem hs, norm_smul]
        exact mul_le_mul ((hMκ ⟨s, hs, rfl⟩).trans (le_max_left _ _))
          ((hMg ⟨(y, s), ⟨hy, hs⟩, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
      · rw [Set.indicator_of_notMem hs, hg'_supp y s hs, smul_zero, norm_zero]
    · rw [Set.not_nonempty_iff_eq_empty] at hSne
      exact ⟨0, le_rfl, fun y _ s ↦ by simp [hg'_supp y s (by simp [hSne])]⟩
  have hfderiv : ∀ x : E,
      HasFDerivAt (fun y ↦ ∫ s, κ s • g (y, s)) (∫ s, κ s • g' (x, s)) x := fun x₀ ↦ by
    obtain ⟨C, _, hC⟩ := hbd x₀
    have hbi : Integrable (S.indicator (fun _ ↦ C)) volume :=
      (integrableOn_const (hs := hS.measure_lt_top.ne)).integrable_indicator hS.measurableSet
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.closedBall_mem_nhds x₀ one_pos)
      (.of_forall fun y ↦ (hF_int y).aestronglyMeasurable) (hF_int x₀)
      (hF'_int x₀).aestronglyMeasurable (.of_forall fun s y hy ↦ hC y hy s) hbi
      (.of_forall fun s y _ ↦ (hg_diff y s).const_smul (κ s))
  have hderiv_eq : ∀ x, fderiv ℝ (fun y ↦ ∫ s, κ s • g (y, s)) x = ∫ s, κ s • g' (x, s) :=
    fun x ↦ (hfderiv x).fderiv
  have hcont_fd : Continuous (fun x ↦ ∫ s, κ s • g' (x, s)) := by
    rw [continuous_iff_continuousAt]
    intro x₀
    obtain ⟨C, _, hC⟩ := hbd x₀
    have hbi : Integrable (S.indicator (fun _ ↦ C)) volume :=
      (integrableOn_const (hs := hS.measure_lt_top.ne)).integrable_indicator hS.measurableSet
    have hball : Continuous (fun y : Metric.ball x₀ 1 ↦ ∫ s, κ s • g' (y.1, s)) :=
      continuous_of_dominated (fun y ↦ (hF'_int y.1).aestronglyMeasurable)
        (fun y ↦ .of_forall fun s ↦ hC y.1 (Metric.ball_subset_closedBall y.2) s) hbi
        (.of_forall fun s ↦ (continuous_const (y := κ s)).smul ((hg'_cont.comp
          (continuous_id.prodMk (continuous_const (y := s)))).comp continuous_subtype_val))
    exact (continuousOn_iff_continuous_domRestrict.mpr hball).continuousAt
      (Metric.ball_mem_nhds x₀ one_pos)
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun x ↦ (hfderiv x).differentiableAt, ?_⟩,
    hderiv_eq, hF'_int⟩
  simpa [funext hderiv_eq] using hcont_fd

private lemma continuous_time_conv {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {κ : ℝ → ℝ} (hκ : Continuous κ) (hκ_cpt : HasCompactSupport κ)
    (g : E × ℝ → F) (hg : Continuous g) (hg_cpt : HasCompactSupport g) :
    Continuous (fun z : E × ℝ ↦ ∫ s, κ s • g (z.1, z.2 - s)) := by
  let S : Set ℝ := tsupport κ
  obtain ⟨Mκ, hMκ⟩ := hκ_cpt.exists_bound_of_continuous hκ
  obtain ⟨Mg, hMg⟩ := hg_cpt.exists_bound_of_continuous hg
  have hbi : Integrable (S.indicator (fun _ ↦ max Mκ 0 * max Mg 0)) volume :=
    (integrableOn_const (hs := hκ_cpt.isCompact.measure_lt_top.ne)).integrable_indicator
      hκ_cpt.isCompact.measurableSet
  refine continuous_of_dominated (fun z ↦ ?_) (fun z ↦ .of_forall fun s ↦ ?_) hbi
    (.of_forall fun s ↦ continuous_const.smul (hg.comp (continuous_fst.prodMk
      (continuous_snd.sub (continuous_const (y := s))))))
  · exact ((hκ.smul (hg.comp ((continuous_const (y := z.1)).prodMk
      ((continuous_const (y := z.2)).sub continuous_id)))).integrable_of_hasCompactSupport
      (hκ_cpt.smul_right)).aestronglyMeasurable
  · by_cases hs : s ∈ S
    · rw [Set.indicator_of_mem hs, norm_smul]
      exact mul_le_mul ((hMκ s).trans (le_max_left _ _))
        ((hMg (z.1, z.2 - s)).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
    · simp [Set.indicator_of_notMem hs, image_eq_zero_of_notMem_tsupport (f := κ) hs]

private structure CompactC21 {N : ℕ} (w : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) : Prop where
  cpt : HasCompactSupport (Function.uncurry w)
  x_cd : ∀ t, ContDiff ℝ 2 (fun x ↦ w x t)
  t_cd : ∀ x, ContDiff ℝ 1 (w x)
  cont : Continuous (Function.uncurry w)
  dt_cont : Continuous (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ deriv (w z.1) z.2)
  fd_cont : Continuous (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ fderiv ℝ (fun y ↦ w y z.2) z.1)
  fd2_cont : Continuous (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
    fderiv ℝ (fun y ↦ fderiv ℝ (fun u ↦ w u z.2) y) z.1)

private lemma CompactC21.grad_cont {N : ℕ} {w : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hw : CompactC21 w) :
    Continuous (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ gradient (fun y ↦ w y z.2) z.1) :=
  (InnerProductSpace.toDual ℝ _).symm.continuous.comp hw.fd_cont

private lemma CompactC21.lap_cont {N : ℕ} {w : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hw : CompactC21 w) :
    Continuous (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ Δ (fun y ↦ w y z.2) z.1) := by
  have htr : (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ Δ (fun y ↦ w y z.2) z.1) =
      fun z ↦ TauCeti.traceL (fderiv ℝ (fun y ↦ fderiv ℝ (fun u ↦ w u z.2) y) z.1) :=
    funext fun z ↦ TauCeti.laplacian_eq_traceL _ _
  rw [htr]
  exact (TauCeti.traceL (E := EuclideanSpace ℝ (Fin N)) (F := ℝ)).continuous.comp hw.fd2_cont

private lemma exists_c21_compact_extension {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) {I : Set ℝ} (hI : IsOpen I)
    {K : Set (EuclideanSpace ℝ (Fin N) × ℝ)} (hK : IsCompact K) (hK_sub : K ⊆ Ω ×ˢ I)
    {v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hv : IsClassicalC21On Ω I v) :
    ∃ w : EuclideanSpace ℝ (Fin N) → ℝ → ℝ,
      CompactC21 w ∧
      ∀ x t, (x, t) ∈ K →
        w x t = v x t ∧ deriv (w x) t = deriv (v x) t ∧
        gradient (fun y ↦ w y t) x = gradient (fun y ↦ v y t) x ∧
        Δ (fun y ↦ w y t) x = Δ (fun y ↦ v y t) x := by
  have hvc := isClassicalC21On_def.mp hv
  obtain ⟨ψ, hψ_cd, _, hψ_one, hψ_cpt, hψ_supp⟩ := (hK.image continuous_fst).exists_contDiff_cutoff
    hΩ (by rintro x ⟨⟨y, s⟩, hmem, rfl⟩; exact (hK_sub hmem).1)
  obtain ⟨χ, hχ_cd, _, hχ_one, hχ_cpt, hχ_supp⟩ := (hK.image continuous_snd).exists_contDiff_cutoff
    hI (by rintro t ⟨⟨y, s⟩, hmem, rfl⟩; exact (hK_sub hmem).2)
  let w : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun x t ↦ ψ x * (χ t * v x t)
  have hw_supp_x (x t) (hx : x ∉ tsupport ψ) : w x t = 0 := by
    simp [w, image_eq_zero_of_notMem_tsupport (f := ψ) hx]
  have hw_supp_t (x t) (ht : t ∉ tsupport χ) : w x t = 0 := by
    simp [w, image_eq_zero_of_notMem_tsupport (f := χ) ht]
  have hw_cpt : HasCompactSupport (Function.uncurry w) :=
    hasCompactSupport_of_vanish (hψ_cpt.isCompact.prod hχ_cpt.isCompact) fun z hz ↦
      (not_and_or.mp hz).elim (hw_supp_x z.1 z.2) (hw_supp_t z.1 z.2)
  have hw_x_cd : ∀ t, ContDiff ℝ 2 (fun x ↦ w x t) := fun t ↦ by
    by_cases ht : t ∈ tsupport χ
    · exact contDiff_iff_contDiffAt.mpr fun x ↦ by
        by_cases hx : x ∈ Ω
        · exact (hψ_cd.of_le (by norm_num)).contDiffAt.mul
            (contDiffAt_const.mul ((hvc.2.2.1 t (hχ_supp ht)).contDiffAt (hΩ.mem_nhds hx)))
        · exact contDiffAt_const.congr_of_eventuallyEq
            ((notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hψ_supp h)).mono fun y hy ↦ by
              simp [w, hy] : (fun y ↦ w y t) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ))
    · rw [show (fun x ↦ w x t) = fun _ ↦ (0 : ℝ) from funext fun x ↦ hw_supp_t x t ht]
      exact contDiff_const
  have hw_t_cd : ∀ x, ContDiff ℝ 1 (w x) := fun x ↦ by
    by_cases hx : x ∈ tsupport ψ
    · exact contDiff_iff_contDiffAt.mpr fun t ↦ by
        by_cases ht : t ∈ I
        · exact contDiffAt_const.mul (((hχ_cd.of_le (by norm_num)).contDiffAt).mul
            ((hvc.2.2.2.1 x (hψ_supp hx)).contDiffAt (hI.mem_nhds ht)))
        · exact contDiffAt_const.congr_of_eventuallyEq
            ((notMem_tsupport_iff_eventuallyEq.mp fun h ↦ ht (hχ_supp h)).mono fun s hs ↦ by
              simp [w, hs] : w x =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ))
    · rw [show w x = fun _ ↦ (0 : ℝ) from funext fun t ↦ hw_supp_x x t hx]
      exact contDiff_const
  have hK_ext := hψ_cpt.isCompact.prod hχ_cpt.isCompact
  have hK_sub_ext := Set.prod_mono hψ_supp hχ_supp
  have hw_cont : Continuous (Function.uncurry w) :=
    continuous_extension_of_continuousOn_compact (hΩ.prod hI) hK_ext hK_sub_ext
      (Function.uncurry w) (((hψ_cd.continuous.comp continuous_fst).continuousOn).mul
        (((hχ_cd.continuous.comp continuous_snd).continuousOn).mul hvc.2.2.2.2.1))
      fun z hz ↦ (not_and_or.mp hz).elim (hw_supp_x z.1 z.2) (hw_supp_t z.1 z.2)
  have hw_dt_cont :
      Continuous (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ deriv (w z.1) z.2) := by
    refine continuous_extension_of_continuousOn_compact (hΩ.prod hI) hK_ext hK_sub_ext _ ?_
      fun z hz ↦ ?_
    · refine (((hψ_cd.continuous.comp continuous_fst).continuousOn).mul
        (((((hχ_cd.continuous_deriv (by norm_num)).comp continuous_snd).continuousOn).mul
          hvc.2.2.2.2.1).add
          (((hχ_cd.continuous.comp continuous_snd).continuousOn).mul
            hvc.2.2.2.2.2.2.2))).congr fun z hz ↦ ?_
      have h1 := ((hχ_cd.of_le (by norm_num)).differentiable one_ne_zero z.2).hasDerivAt
      have h2 := (((hvc.2.2.2.1 z.1 hz.1).differentiableOn one_ne_zero z.2 hz.2).differentiableAt
        (hI.mem_nhds hz.2)).hasDerivAt
      exact ((h1.mul h2).const_mul (ψ z.1)).deriv
    · rcases not_and_or.mp hz with hx | ht
      · simp [show w z.1 = fun _ ↦ (0 : ℝ) from funext fun t ↦ hw_supp_x z.1 t hx]
      · have hev : w z.1 =ᶠ[𝓝 z.2] fun _ ↦ (0 : ℝ) :=
          (notMem_tsupport_iff_eventuallyEq.mp ht).mono fun s hs ↦ by simp [w, hs]
        simp [hev.deriv_eq]
  have hfv1 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      fderiv ℝ (fun y ↦ v y z.2) z.1) (Ω ×ˢ I) :=
    ((InnerProductSpace.toDual ℝ _).continuous.continuousOn.comp
      hvc.2.2.2.2.2.1 (fun _ _ ↦ Set.mem_univ _)).congr fun z _ ↦ by simp [gradient]
  have hw_fd_cont : Continuous (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      fderiv ℝ (fun y ↦ w y z.2) z.1) := by
    refine continuous_extension_of_continuousOn_compact (hΩ.prod hI) hK_ext hK_sub_ext _ ?_
      fun z hz ↦ ?_
    · refine (((hχ_cd.continuous.comp continuous_snd).continuousOn).smul
        ((hvc.2.2.2.2.1.smul ((((hψ_cd.of_le (by norm_num)).continuous_fderiv one_ne_zero).comp
          continuous_fst).continuousOn)).add
          (((hψ_cd.continuous.comp continuous_fst).continuousOn).smul hfv1))).congr fun z hz ↦ ?_
      have h1 := ((hψ_cd.of_le (by norm_num)).differentiable one_ne_zero z.1).hasFDerivAt
      have h2 := (((hvc.2.2.1 z.2 hz.2).differentiableOn (by norm_num) z.1 hz.1).differentiableAt
        (hΩ.mem_nhds hz.1)).hasFDerivAt
      have hfn : (fun y ↦ χ z.2 • (ψ y * v y z.2)) = fun y ↦ w y z.2 := by
        ext y; simp [w, smul_eq_mul]; ring
      have hfd := ((h1.fun_mul h2).const_smul (χ z.2)).fderiv
      change fderiv ℝ (fun y ↦ χ z.2 • (ψ y * v y z.2)) z.1 = _ at hfd
      rw [← hfn, hfd]; ext u; simp [Function.comp_apply, smul_add, smul_smul]; ring
    · rcases not_and_or.mp hz with hx | ht
      · have hev : (fun y ↦ w y z.2) =ᶠ[𝓝 z.1] fun _ ↦ (0 : ℝ) :=
          (notMem_tsupport_iff_eventuallyEq.mp hx).mono fun y hy ↦ by simp [w, hy]
        simp [hev.fderiv_eq]
      · simp [show (fun y ↦ w y z.2) = fun _ ↦ (0 : ℝ) from funext fun y ↦ hw_supp_t y z.2 ht]
  have hw_fd2_cont : Continuous (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      fderiv ℝ (fun y ↦ fderiv ℝ (fun u ↦ w u z.2) y) z.1) := by
    refine continuous_extension_of_continuousOn_compact (hΩ.prod hI) hK_ext hK_sub_ext _ ?_
      fun z hz ↦ ?_
    · have hsmul : Continuous (fun p : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) ×
          (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) ↦ p.1.smulRight p.2) :=
        (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin N))
          (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)).isBoundedBilinearMap.continuous
      have hfd_ψ : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ fderiv ℝ ψ z.1)
          (Ω ×ˢ I) := (((hψ_cd.of_le (by norm_num)).continuous_fderiv one_ne_zero).comp
        (continuous_fst : Continuous (Prod.fst : EuclideanSpace ℝ (Fin N) × ℝ → _))).continuousOn
      have hc : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ χ z.2 • (
          (v z.1 z.2 • fderiv ℝ (fderiv ℝ ψ) z.1 +
            ContinuousLinearMap.smulRight (fderiv ℝ (fun y ↦ v y z.2) z.1) (fderiv ℝ ψ z.1)) +
          (ψ z.1 • fderiv ℝ (fun y ↦ fderiv ℝ (fun u ↦ v u z.2) y) z.1 +
            ContinuousLinearMap.smulRight (fderiv ℝ ψ z.1) (fderiv ℝ (fun y ↦ v y z.2) z.1))))
          (Ω ×ˢ I) := ((hχ_cd.continuous.comp continuous_snd).continuousOn).smul
        (((hvc.2.2.2.2.1.smul ((((hψ_cd.fderiv_right (by norm_num)).continuous_fderiv
          one_ne_zero).comp continuous_fst).continuousOn)).add
          (hsmul.comp_continuousOn (hfv1.prodMk hfd_ψ))).add
          ((((hψ_cd.continuous.comp continuous_fst).continuousOn).smul hvc.2.2.2.2.2.2.1).add
            (hsmul.comp_continuousOn (hfd_ψ.prodMk hfv1))))
      refine hc.congr fun z hz ↦ ?_
      have hev_fd : (fun y ↦ fderiv ℝ (fun u ↦ w u z.2) y) =ᶠ[𝓝 z.1]
          fun y ↦ χ z.2 • (v y z.2 • fderiv ℝ ψ y + ψ y • fderiv ℝ (fun u ↦ v u z.2) y) := by
        filter_upwards [hΩ.mem_nhds hz.1] with y hy
        have h1 := ((hψ_cd.of_le (by norm_num)).differentiable one_ne_zero y).hasFDerivAt
        have h2 := (((hvc.2.2.1 z.2 hz.2).differentiableOn (by norm_num) y hy).differentiableAt
          (hΩ.mem_nhds hy)).hasFDerivAt
        have hfn : (fun u ↦ χ z.2 • (ψ u * v u z.2)) = fun u ↦ w u z.2 := by
          ext u; simp [w, smul_eq_mul]; ring
        have hfd := ((h1.fun_mul h2).const_smul (χ z.2)).fderiv
        change fderiv ℝ (fun u ↦ χ z.2 • (ψ u * v u z.2)) y = _ at hfd
        rw [← hfn, hfd, add_comm]
      rw [hev_fd.fderiv_eq]
      have hv_c2 : ContDiffAt ℝ 2 (fun x ↦ v x z.2) z.1 :=
        (hvc.2.2.1 z.2 hz.2).contDiffAt (hΩ.mem_nhds hz.1)
      have hψ_c2 : ContDiffAt ℝ 2 ψ z.1 := (hψ_cd.of_le (by norm_num)).contDiffAt (x := z.1)
      have hdA := ((hv_c2.of_le (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.fun_smul
        ((hψ_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      have hdB := ((hψ_c2.of_le (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.fun_smul
        ((hv_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      have hfd2 := ((hdA.fun_add hdB).const_smul (χ z.2)).fderiv
      change fderiv ℝ (fun y ↦
        χ z.2 • (v y z.2 • fderiv ℝ ψ y + ψ y • fderiv ℝ (fun u ↦ v u z.2) y)) z.1 = _ at hfd2
      dsimp only; exact hfd2
    · rcases not_and_or.mp hz with hx | ht
      · have hev : (fun y ↦ w y z.2) =ᶠ[𝓝 z.1] fun _ ↦ (0 : ℝ) :=
          (notMem_tsupport_iff_eventuallyEq.mp hx).mono fun y hy ↦ by simp [w, hy]
        have hev2 : (fun y ↦ fderiv ℝ (fun u ↦ w u z.2) y) =ᶠ[𝓝 z.1] fun _ ↦ 0 :=
          hev.eventually_nhds.mono fun y hy ↦ by simp [Filter.EventuallyEq.fderiv_eq hy]
        simp [hev2.fderiv_eq]
      · simp [show (fun y ↦ w y z.2) = fun _ ↦ (0 : ℝ) from funext fun y ↦ hw_supp_t y z.2 ht]
  refine ⟨w, ⟨hw_cpt, hw_x_cd, hw_t_cd, hw_cont, hw_dt_cont, hw_fd_cont, hw_fd2_cont⟩,
    fun x t hmem ↦ ?_⟩
  have hx_nhds : ∀ᶠ y in 𝓝 x, ψ y = 1 :=
    mem_interior_iff_mem_nhds.mp (hψ_one ⟨(x, t), hmem, rfl⟩)
  have ht_nhds : ∀ᶠ s in 𝓝 t, χ s = 1 :=
    mem_interior_iff_mem_nhds.mp (hχ_one ⟨(x, t), hmem, rfl⟩)
  have hx1 : ψ x = 1 := hx_nhds.self_of_nhds; have ht1 : χ t = 1 := ht_nhds.self_of_nhds
  have hev_x : (fun y ↦ w y t) =ᶠ[𝓝 x] fun y ↦ v y t := hx_nhds.mono fun y hy ↦ by
    simp [w, hy, ht1]
  have hev_t : w x =ᶠ[𝓝 t] v x := ht_nhds.mono fun s hs ↦ by simp [w, hx1, hs]
  refine ⟨by simp [w, hx1, ht1], hev_t.deriv_eq, by simp [gradient, hev_x.fderiv_eq], ?_⟩
  have hf1 : fderiv ℝ (fun y ↦ w y t) =ᶠ[𝓝 x] fderiv ℝ (fun y ↦ v y t) :=
    hev_x.eventually_nhds.mono fun y hy ↦ Filter.EventuallyEq.fderiv_eq hy
  rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, hf1.fderiv_eq]

private def timeMollify {N : ℕ} (κ : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) : ℝ :=
  ∫ s, κ (t - s) • w x s

private lemma integral_sub_smul_eq_convolution {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (κ : ℝ → ℝ) (g : ℝ → F) (t : ℝ) :
    (∫ s, κ (t - s) • g s) =
      convolution κ g (ContinuousLinearMap.lsmul ℝ ℝ) volume t := by
  rw [convolution_def]
  simpa [sub_sub_cancel] using
    (integral_sub_left_eq_self (fun s ↦ κ (t - s) • g s) volume t).symm

private lemma hasDerivAt_time_conv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ 1 κ) (hκ_cpt : HasCompactSupport κ)
    {S : Set ℝ} (hS : IsCompact S) (g : ℝ → F) (hg_cont : Continuous g)
    (hg_supp : ∀ s ∉ S, g s = 0) (t : ℝ) :
    HasDerivAt (fun τ ↦ ∫ s, κ (τ - s) • g s) (∫ s, deriv κ (t - s) • g s) t := by
  have hdκ_cont : Continuous (deriv κ) := hκ.continuous_deriv le_rfl
  have hint1 : ∀ τ : ℝ, Integrable (fun s ↦ κ (τ - s) • g s) volume := fun τ ↦
    ((hκ.continuous.comp (continuous_const.sub continuous_id)).smul
      hg_cont).integrable_of_hasCompactSupport
      (hasCompactSupport_of_vanish hS fun s hs ↦ by simp [hg_supp s hs])
  have hint2 : Integrable (fun s ↦ deriv κ (t - s) • g s) volume :=
    ((hdκ_cont.comp (continuous_const.sub continuous_id)).smul
      hg_cont).integrable_of_hasCompactSupport
      (hasCompactSupport_of_vanish hS fun s hs ↦ by simp [hg_supp s hs])
  obtain ⟨Mκ, hMκ⟩ := hκ_cpt.deriv.exists_bound_of_continuous hdκ_cont
  obtain ⟨Mg, hMg⟩ := (hasCompactSupport_of_vanish hS hg_supp).exists_bound_of_continuous hg_cont
  have hbi : Integrable (S.indicator (fun _ ↦ max Mκ 0 * max Mg 0)) volume :=
    (integrableOn_const (hs := hS.measure_lt_top.ne)).integrable_indicator hS.measurableSet
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun τ s ↦ κ (τ - s) • g s) (F' := fun τ s ↦ deriv κ (τ - s) • g s)
    Filter.univ_mem (.of_forall fun τ ↦ (hint1 τ).aestronglyMeasurable) (hint1 t)
    hint2.aestronglyMeasurable (.of_forall fun s τ _ ↦ ?_) hbi
    (.of_forall fun s τ _ ↦ ?_)).2
  · by_cases hs : s ∈ S
    · rw [Set.indicator_of_mem hs, norm_smul]
      exact mul_le_mul ((hMκ (τ - s)).trans (le_max_left _ _))
        ((hMg s).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
    · rw [Set.indicator_of_notMem hs, hg_supp s hs, smul_zero, norm_zero]
  · simpa [Function.comp_def, mul_one] using
      (((hκ.differentiable one_ne_zero (τ - s)).hasDerivAt.comp τ
        ((hasDerivAt_id τ).sub_const s)).smul_const (g s))

private lemma time_mollify_ibp {N : ℕ}
    {φ w : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hφ_cd : ContDiff ℝ 2 (Function.uncurry φ)) (hφ_cpt : HasCompactSupport (Function.uncurry φ))
    (hw : CompactC21 w) {κ : ℝ → ℝ} (hκ_cd : ContDiff ℝ 1 κ) (hκ_cpt : HasCompactSupport κ) :
    (∀ t x, gradient (fun y ↦ timeMollify κ w y t) x =
      convolution κ (fun s ↦ gradient (fun y ↦ w y s) x)
        (ContinuousLinearMap.lsmul ℝ ℝ) volume t) ∧
    (∀ t x, Δ (fun y ↦ timeMollify κ w y t) x =
      convolution κ (fun s ↦ Δ (fun y ↦ w y s) x)
        (ContinuousLinearMap.lsmul ℝ ℝ) volume t) ∧
    (∀ x t, deriv (timeMollify κ w x) t =
      convolution κ (deriv (w x)) (ContinuousLinearMap.lsmul ℝ ℝ) volume t) ∧
    Continuous (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ deriv (timeMollify κ w z.1) z.2) ∧
    Continuous (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      gradient (fun y ↦ timeMollify κ w y z.2) z.1) ∧
    Continuous (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      Δ (fun y ↦ timeMollify κ w y z.2) z.1) ∧
    ∫ t, ∫ x, φ x t * deriv (timeMollify κ w x) t * Δ (fun y ↦ timeMollify κ w y t) x =
      -(∫ t, ∫ x, deriv (timeMollify κ w x) t *
          ⟪gradient (fun y ↦ φ y t) x, gradient (fun y ↦ timeMollify κ w y t) x⟫_ℝ) +
        (1 / 2 : ℝ) * ∫ t, ∫ x, deriv (φ x) t *
          ‖gradient (fun y ↦ timeMollify κ w y t) x‖ ^ 2 := by
  have hw_grad_cont := hw.grad_cont; have hw_lap_cont := hw.lap_cont
  rcases hw with ⟨hw_cpt, hw_x_cd, hw_t_cd, hw_cont, hw_dt_cont, hw_fd_cont, hw_fd2_cont⟩
  let S : Set ℝ := Prod.snd '' tsupport (Function.uncurry w)
  have hS_cpt : IsCompact S := hw_cpt.isCompact.image continuous_snd
  have hw_supp_t : ∀ x s, s ∉ S → w x s = 0 := fun x s hs ↦
    φ_eq_zero_of_notMem x s fun hmem ↦ hs ⟨(x, s), hmem, rfl⟩
  have hw0 : ∀ s ∉ S, (fun y ↦ w y s) = 0 := fun s hs ↦ funext fun y ↦ hw_supp_t y s hs
  have hgrad_cpt := hasCompactSupport_of_vanish hw_cpt.isCompact
    fun z hz ↦ gradient_φ_eq_zero_of_notMem z.1 z.2 hz
  have hdt_cpt := hasCompactSupport_of_vanish hw_cpt.isCompact
    fun z hz ↦ deriv_φ_eq_zero_of_notMem z.1 z.2 hz
  have hlap_cpt := hasCompactSupport_of_vanish hw_cpt.isCompact
    fun z hz ↦ laplacian_φ_eq_zero_of_notMem z.1 z.2 hz
  have hW_x : ∀ t, ContDiff ℝ 2 (fun x ↦ timeMollify κ w x t) ∧
      (∀ x, gradient (fun y ↦ timeMollify κ w y t) x =
        ∫ s, κ (t - s) • gradient (fun y ↦ w y s) x) ∧
      (∀ x, Δ (fun y ↦ timeMollify κ w y t) x = ∫ s, κ (t - s) • Δ (fun y ↦ w y s) x) := fun t ↦ by
    have hκt : Continuous (fun s ↦ κ (t - s)) :=
      hκ_cd.continuous.comp (continuous_const.sub continuous_id)
    have hd1 := contDiff_one_integral_smul hκt hS_cpt
      (fun z ↦ w z.1 z.2) (fun z ↦ fderiv ℝ (fun y ↦ w y z.2) z.1)
      hw_cont hw_fd_cont hw_supp_t (fun x s hs ↦ by simp [hw0 s hs])
      (fun x s ↦ ((hw_x_cd s).differentiable (by norm_num) x).hasFDerivAt)
    have hd2 := contDiff_one_integral_smul hκt hS_cpt
      (fun z ↦ fderiv ℝ (fun y ↦ w y z.2) z.1)
      (fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun u ↦ w u z.2) y) z.1)
      hw_fd_cont hw_fd2_cont (fun x s hs ↦ by simp [hw0 s hs])
      (fun x s hs ↦ by
        have h0 : (fun y ↦ fderiv ℝ (fun u ↦ w u s) y) = 0 := funext fun y ↦ by simp [hw0 s hs]
        simp [h0])
      (fun x s ↦ (((hw_x_cd s).fderiv_right (by norm_num)).differentiable
        one_ne_zero x).hasFDerivAt)
    dsimp only at hd1 hd2
    have hW_fn : (fun x ↦ timeMollify κ w x t) = fun x ↦ ∫ s, κ (t - s) • w x s := rfl
    have hfd1_fn : fderiv ℝ (fun x ↦ ∫ s, κ (t - s) • w x s) =
        fun x ↦ ∫ s, κ (t - s) • fderiv ℝ (fun y ↦ w y s) x := funext hd1.2.1
    have hcd2 : ContDiff ℝ 2 (fun x ↦ timeMollify κ w x t) := by
      rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by norm_num, contDiff_succ_iff_fderiv, hW_fn]
      exact ⟨hd1.1.differentiable one_ne_zero, fun h ↦ absurd h (by simp), hfd1_fn ▸ hd2.1⟩
    refine ⟨hcd2, fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [gradient, hW_fn, hd1.2.1 x]
      have hcomm := ((InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin N))).symm.toContinuousLinearMap).integral_comp_comm (hd1.2.2 x)
      change (InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin N))).symm.toContinuousLinearMap _ = _
      rw [← hcomm]; exact integral_congr_ae (.of_forall fun s ↦ by simp [gradient])
    · rw [TauCeti.laplacian_eq_traceL, hW_fn, hfd1_fn, hd2.2.1 x,
        ← (TauCeti.traceL (E := EuclideanSpace ℝ (Fin N)) (F := ℝ)).integral_comp_comm
          (hd2.2.2 x)]
      exact integral_congr_ae (.of_forall fun s ↦ by simp [TauCeti.laplacian_eq_traceL])
  have hdκ_cont : Continuous (deriv κ) := hκ_cd.continuous_deriv le_rfl
  have hdκ_cpt : HasCompactSupport (deriv κ) := hκ_cpt.deriv
  have hW_t : ∀ x t, deriv (timeMollify κ w x) t = ∫ s, deriv κ (t - s) • w x s ∧
      deriv (timeMollify κ w x) t =
        convolution κ (deriv (w x)) (ContinuousLinearMap.lsmul ℝ ℝ) volume t := fun x t ↦ by
    have hW_conv : timeMollify κ w x =
        convolution κ (w x) (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
      funext fun τ ↦ integral_sub_smul_eq_convolution κ (w x) τ
    refine ⟨(hasDerivAt_time_conv hκ_cd hκ_cpt hS_cpt (w x) (hw_t_cd x).continuous
      (hw_supp_t x) t).deriv, ?_⟩
    have hfd_conv := HasCompactSupport.fderiv_convolution_right_apply (μ := volume)
      (ContinuousLinearMap.lsmul ℝ ℝ)
      (hasCompactSupport_of_vanish hS_cpt fun s hs ↦ hw_supp_t x s hs)
      hκ_cd.continuous.locallyIntegrable (hw_t_cd x) t (1 : ℝ)
    rw [hW_conv]; simpa using hfd_conv
  have hW_dt_x : ∀ t, ContDiff ℝ 1 (fun y ↦ deriv (timeMollify κ w y) t) ∧
      ∀ x, gradient (fun y ↦ deriv (timeMollify κ w y) t) x =
        ∫ s, deriv κ (t - s) • gradient (fun y ↦ w y s) x := fun t ↦ by
    have hdκt : Continuous (fun s ↦ deriv κ (t - s)) :=
      hdκ_cont.comp (continuous_const.sub continuous_id)
    have hdt := contDiff_one_integral_smul hdκt hS_cpt
      (fun z ↦ w z.1 z.2) (fun z ↦ fderiv ℝ (fun y ↦ w y z.2) z.1) hw_cont hw_fd_cont
      hw_supp_t (fun x s hs ↦ by simp [hw0 s hs])
      (fun x s ↦ ((hw_x_cd s).differentiable (by norm_num) x).hasFDerivAt)
    dsimp only at hdt
    have hfn : (fun y ↦ deriv (timeMollify κ w y) t) = fun y ↦ ∫ s, deriv κ (t - s) • w y s :=
      funext fun y ↦ (hW_t y t).1
    refine ⟨hfn ▸ hdt.1, fun x ↦ ?_⟩
    rw [hfn, gradient, hdt.2.1 x]
    have hcomm := ((InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin N))).symm.toContinuousLinearMap).integral_comp_comm (hdt.2.2 x)
    change (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin N))).symm.toContinuousLinearMap _ = _
    rw [← hcomm]; exact integral_congr_ae (.of_forall fun s ↦ by simp [gradient])
  have hW_grad_dt : ∀ x t,
      HasDerivAt (fun τ ↦ gradient (fun y ↦ timeMollify κ w y τ) x)
        (gradient (fun y ↦ deriv (timeMollify κ w y) t) x) t := fun x t ↦ by
    rw [(hW_dt_x t).2 x, show (fun τ ↦ gradient (fun y ↦ timeMollify κ w y τ) x) =
      fun τ ↦ ∫ s, κ (τ - s) • gradient (fun y ↦ w y s) x from funext fun τ ↦ (hW_x τ).2.1 x]
    exact hasDerivAt_time_conv hκ_cd hκ_cpt hS_cpt (fun s ↦ gradient (fun y ↦ w y s) x)
      (hw_grad_cont.comp ((continuous_const (y := x)).prodMk continuous_id))
      (fun s hs ↦ by simp [gradient, hw0 s hs]) t
  have hW_dt_cont :
      Continuous (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ deriv (timeMollify κ w z.1) z.2) := by
    rw [show (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ deriv (timeMollify κ w z.1) z.2) =
      fun z ↦ ∫ s, κ s • deriv (w z.1) (z.2 - s) from funext fun z ↦ by
        rw [(hW_t z.1 z.2).2, convolution_def]; rfl]
    exact continuous_time_conv hκ_cd.continuous hκ_cpt _ hw_dt_cont hdt_cpt
  have hW_grad_cont : Continuous (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      gradient (fun y ↦ timeMollify κ w y z.2) z.1) := by
    rw [show (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
        gradient (fun y ↦ timeMollify κ w y z.2) z.1) =
      fun z ↦ ∫ s, κ s • gradient (fun y ↦ w y (z.2 - s)) z.1 from funext fun z ↦ by
        rw [(hW_x z.2).2.1 z.1, integral_sub_smul_eq_convolution, convolution_def]; rfl]
    exact continuous_time_conv hκ_cd.continuous hκ_cpt _ hw_grad_cont hgrad_cpt
  have hW_lap_cont : Continuous (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      Δ (fun y ↦ timeMollify κ w y z.2) z.1) := by
    rw [show (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ Δ (fun y ↦ timeMollify κ w y z.2) z.1) =
      fun z ↦ ∫ s, κ s • Δ (fun y ↦ w y (z.2 - s)) z.1 from funext fun z ↦ by
        rw [(hW_x z.2).2.2 z.1, integral_sub_smul_eq_convolution, convolution_def]; rfl]
    exact continuous_time_conv hκ_cd.continuous hκ_cpt _ hw_lap_cont hlap_cpt
  have hW_dt_grad_cont : Continuous (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      gradient (fun y ↦ deriv (timeMollify κ w y) z.2) z.1) := by
    rw [show (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
        gradient (fun y ↦ deriv (timeMollify κ w y) z.2) z.1) =
      fun z ↦ ∫ s, deriv κ s • gradient (fun y ↦ w y (z.2 - s)) z.1 from funext fun z ↦ by
        rw [(hW_dt_x z.2).2 z.1, integral_sub_smul_eq_convolution, convolution_def]; rfl]
    exact continuous_time_conv hdκ_cont hdκ_cpt _ hw_grad_cont hgrad_cpt
  refine ⟨fun t x ↦ ?_, fun t x ↦ ?_, fun x t ↦ (hW_t x t).2,
    hW_dt_cont, hW_grad_cont, hW_lap_cont, ?_⟩
  · rw [(hW_x t).2.1 x, integral_sub_smul_eq_convolution]
  · rw [(hW_x t).2.2 x, integral_sub_smul_eq_convolution]
  have hspatial : ∀ t : ℝ,
      ∫ x, φ x t * deriv (timeMollify κ w x) t * Δ (fun y ↦ timeMollify κ w y t) x =
        -(∫ x, deriv (timeMollify κ w x) t *
            ⟪gradient (fun y ↦ φ y t) x, gradient (fun y ↦ timeMollify κ w y t) x⟫_ℝ) -
          ∫ x, φ x t * ⟪gradient (fun y ↦ deriv (timeMollify κ w y) t) x,
            gradient (fun y ↦ timeMollify κ w y t) x⟫_ℝ := fun t ↦ by
    let g : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ φ y t * deriv (timeMollify κ w y) t
    have hg_cd : ContDiff ℝ 1 g :=
      ((φ_slice_contDiff hφ_cd t).of_le (by norm_num)).mul (hW_dt_x t).1
    have hg_cpt : HasCompactSupport g := (φ_slice_hasCompactSupport hφ_cpt t).mul_right
    have hibp := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume)
      (hW_x t).1 hg_cd hg_cpt
    have hgrad_g : ∀ x, ⟪gradient (fun y ↦ timeMollify κ w y t) x, gradient g x⟫_ℝ =
        deriv (timeMollify κ w x) t *
            ⟪gradient (fun y ↦ φ y t) x, gradient (fun y ↦ timeMollify κ w y t) x⟫_ℝ +
          φ x t * ⟪gradient (fun y ↦ deriv (timeMollify κ w y) t) x,
            gradient (fun y ↦ timeMollify κ w y t) x⟫_ℝ := fun x ↦ by
      have hd1 := ((φ_slice_contDiff hφ_cd t).differentiable (by norm_num) x).hasFDerivAt
      have hd2 := ((hW_dt_x t).1.differentiable one_ne_zero x).hasFDerivAt
      have hgrad_eq : gradient g x = deriv (timeMollify κ w x) t • gradient (fun y ↦ φ y t) x +
          φ x t • gradient (fun y ↦ deriv (timeMollify κ w y) t) x := by
        apply ext_inner_right ℝ; intro u
        simp only [gradient, InnerProductSpace.toDual_symm_apply, inner_add_left, inner_smul_left,
          RCLike.conj_to_real]
        change fderiv ℝ g x u = _; rw [(hd1.fun_mul hd2).fderiv]; simp [smul_eq_mul]; ring
      rw [hgrad_eq, inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_comm (gradient (fun y ↦ timeMollify κ w y t) x) (gradient (fun y ↦ φ y t) x),
        real_inner_comm (gradient (fun y ↦ timeMollify κ w y t) x)
          (gradient (fun y ↦ deriv (timeMollify κ w y) t) x)]
    have hint_x (g0 : EuclideanSpace ℝ (Fin N) → ℝ) (hg0c : Continuous g0)
        (hg0v : ∀ x, (x, t) ∉ tsupport (Function.uncurry φ) → g0 x = 0) : Integrable g0 volume :=
      hg0c.integrable_of_hasCompactSupport (hasCompactSupport_of_vanish
        (hφ_cpt.isCompact.image continuous_fst) fun x hx ↦ hg0v x fun h ↦ hx ⟨(x, t), h, rfl⟩)
    have hint_a := hint_x (fun x ↦ deriv (timeMollify κ w x) t *
        ⟪gradient (fun y ↦ φ y t) x, gradient (fun y ↦ timeMollify κ w y t) x⟫_ℝ)
      ((hW_dt_cont.comp (continuous_id.prodMk continuous_const)).mul
        (((continuous_gradient_φ (hφ_cd.of_le (by norm_num))).comp
          (continuous_id.prodMk continuous_const)).inner
          (hW_grad_cont.comp (continuous_id.prodMk continuous_const))))
      fun x hx ↦ by simp [gradient_φ_eq_zero_of_notMem x t hx]
    have hint_b := hint_x (fun x ↦ φ x t *
        ⟪gradient (fun y ↦ deriv (timeMollify κ w y) t) x,
          gradient (fun y ↦ timeMollify κ w y t) x⟫_ℝ)
      (((φ_slice_contDiff hφ_cd t).continuous).mul
        (((InnerProductSpace.toDual ℝ _).symm.continuous.comp
          ((hW_dt_x t).1.continuous_fderiv one_ne_zero)).inner
          (hW_grad_cont.comp (continuous_id.prodMk continuous_const))))
      fun x hx ↦ by simp [φ_eq_zero_of_notMem x t hx]
    simp_rw [hgrad_g] at hibp; rw [integral_add hint_a hint_b] at hibp
    have hneg := congrArg Neg.neg hibp; simp only [neg_neg] at hneg
    change ∫ x, g x * Δ (fun y ↦ timeMollify κ w y t) x = _; rw [← hneg]; ring
  have hsw (F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) (hFc : Continuous (Function.uncurry F))
      (hF0 : ∀ x t, (x, t) ∉ tsupport (Function.uncurry φ) → F x t = 0) :
      Integrable (Function.uncurry fun t x ↦ F x t) (volume.prod volume) :=
    (hFc.comp continuous_swap).integrable_of_hasCompactSupport (hasCompactSupport_of_vanish
      (hφ_cpt.isCompact.image continuous_swap) fun ⟨t, x⟩ hx ↦ hF0 x t fun h ↦ hx ⟨(x, t), h, rfl⟩)
  have hI_cross := hsw (fun x t ↦ φ x t *
      ⟪gradient (fun y ↦ deriv (timeMollify κ w y) t) x,
        gradient (fun y ↦ timeMollify κ w y t) x⟫_ℝ)
    (hφ_cd.continuous.mul (hW_dt_grad_cont.inner hW_grad_cont))
    fun x t h ↦ by simp [φ_eq_zero_of_notMem x t h]
  have hI_grad := hsw (fun x t ↦ deriv (timeMollify κ w x) t *
      ⟪gradient (fun y ↦ φ y t) x, gradient (fun y ↦ timeMollify κ w y t) x⟫_ℝ)
    (hW_dt_cont.mul ((continuous_gradient_φ (hφ_cd.of_le (by norm_num))).inner hW_grad_cont))
    fun x t h ↦ by simp [gradient_φ_eq_zero_of_notMem x t h]
  have hI_dt2 := hsw (fun x t ↦ deriv (φ x) t * ‖gradient (fun y ↦ timeMollify κ w y t) x‖ ^ 2)
    (show Continuous (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
        deriv (φ z.1) z.2 * ‖gradient (fun y ↦ timeMollify κ w y z.2) z.1‖ ^ 2) from
      (continuous_deriv_φ (hφ_cd.of_le (by norm_num))).mul (hW_grad_cont.norm.pow 2))
    fun x t h ↦ by simp [deriv_φ_eq_zero_of_notMem x t h]
  have hI_grad_int : Integrable (fun t ↦ -(∫ x, deriv (timeMollify κ w x) t *
      ⟪gradient (fun y ↦ φ y t) x, gradient (fun y ↦ timeMollify κ w y t) x⟫_ℝ)) volume :=
    hI_grad.integral_prod_left.neg
  have hI_cross_int : Integrable (fun t ↦ ∫ x, φ x t *
      ⟪gradient (fun y ↦ deriv (timeMollify κ w y) t) x,
        gradient (fun y ↦ timeMollify κ w y t) x⟫_ℝ) volume := hI_cross.integral_prod_left
  simp_rw [hspatial]; rw [integral_sub hI_grad_int hI_cross_int]
  have hcross_eq : -(∫ t, ∫ x, φ x t *
        ⟪gradient (fun y ↦ deriv (timeMollify κ w y) t) x,
          gradient (fun y ↦ timeMollify κ w y t) x⟫_ℝ) =
      (1 / 2 : ℝ) * ∫ t, ∫ x, deriv (φ x) t * ‖gradient (fun y ↦ timeMollify κ w y t) x‖ ^ 2 := by
    rw [integral_integral_swap hI_cross, integral_integral_swap hI_dt2,
      ← integral_const_mul, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hI_cross.prod_left_ae, hI_dt2.prod_left_ae] with x hi2 hdt2_x
    have hg_cont : Continuous (fun s ↦ ‖gradient (fun y ↦ timeMollify κ w y s) x‖ ^ 2) :=
      (hW_grad_cont.comp ((continuous_const (y := x)).prodMk continuous_id)).norm.pow 2
    have hf1_cont : Continuous (fun s ↦
        deriv (φ x) s * ((1 / 2 : ℝ) * ‖gradient (fun y ↦ timeMollify κ w y s) x‖ ^ 2)) :=
      ((continuous_deriv_φ (hφ_cd.of_le (by norm_num))).comp
        ((continuous_const (y := x)).prodMk continuous_id)).mul (continuous_const.mul hg_cont)
    have hf2_cont : Continuous (fun s ↦ φ x s *
        ⟪gradient (fun y ↦ deriv (timeMollify κ w y) s) x,
          gradient (fun y ↦ timeMollify κ w y s) x⟫_ℝ) :=
      (φ_time_contDiff hφ_cd x).continuous.mul
        ((hW_dt_grad_cont.comp ((continuous_const (y := x)).prodMk continuous_id)).inner
          (hW_grad_cont.comp ((continuous_const (y := x)).prodMk continuous_id)))
    have hderiv_pt : ∀ s, HasDerivAt
        (fun τ ↦ φ x τ * ((1 / 2 : ℝ) * ‖gradient (fun y ↦ timeMollify κ w y τ) x‖ ^ 2))
        (deriv (φ x) s * ((1 / 2 : ℝ) * ‖gradient (fun y ↦ timeMollify κ w y s) x‖ ^ 2) +
          φ x s * ⟪gradient (fun y ↦ deriv (timeMollify κ w y) s) x,
            gradient (fun y ↦ timeMollify κ w y s) x⟫_ℝ) s := fun s ↦
      ((φ_time_contDiff hφ_cd x).differentiable (by norm_num) s).hasDerivAt.mul
        (((hW_grad_dt x s).norm_sq.const_mul (1 / 2 : ℝ)).congr_deriv
          (by rw [real_inner_comm]; ring))
    have hder_eq : deriv (fun τ ↦ φ x τ *
          ((1 / 2 : ℝ) * ‖gradient (fun y ↦ timeMollify κ w y τ) x‖ ^ 2)) =
        fun s ↦ deriv (φ x) s * ((1 / 2 : ℝ) * ‖gradient (fun y ↦ timeMollify κ w y s) x‖ ^ 2) +
          φ x s * ⟪gradient (fun y ↦ deriv (timeMollify κ w y) s) x,
            gradient (fun y ↦ timeMollify κ w y s) x⟫_ℝ := funext fun s ↦ (hderiv_pt s).deriv
    have hF_cd : ContDiff ℝ 1
        (fun τ ↦ φ x τ * ((1 / 2 : ℝ) * ‖gradient (fun y ↦ timeMollify κ w y τ) x‖ ^ 2)) :=
      contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hderiv_pt s).differentiableAt,
        hder_eq ▸ hf1_cont.add hf2_cont⟩
    have hF_zero : ∫ s, deriv (fun τ ↦
        φ x τ * ((1 / 2 : ℝ) * ‖gradient (fun y ↦ timeMollify κ w y τ) x‖ ^ 2)) s = 0 := by
      simpa using TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hF_cd
        ((φ_time_hasCompactSupport hφ_cpt x).mul_right) (1 : ℝ)
    have hi1 : Integrable (fun s ↦ deriv (φ x) s *
        ((1 / 2 : ℝ) * ‖gradient (fun y ↦ timeMollify κ w y s) x‖ ^ 2)) volume := by
      simpa [mul_left_comm, mul_assoc] using hdt2_x.const_mul (1 / 2 : ℝ)
    have hi2' : Integrable (fun s ↦ φ x s *
        ⟪gradient (fun y ↦ deriv (timeMollify κ w y) s) x,
          gradient (fun y ↦ timeMollify κ w y s) x⟫_ℝ) volume := hi2
    rw [hder_eq, integral_add hi1 hi2'] at hF_zero
    have hpull : ∫ s, deriv (φ x) s *
          ((1 / 2 : ℝ) * ‖gradient (fun y ↦ timeMollify κ w y s) x‖ ^ 2) =
        (1 / 2 : ℝ) * ∫ s, deriv (φ x) s * ‖gradient (fun y ↦ timeMollify κ w y s) x‖ ^ 2 := by
      rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun s ↦ by ring)
    linarith
  rw [integral_neg]; linarith [hcross_eq]

private lemma tendsto_conv_shrinking {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (ρ : ℕ → ContDiffBump (0 : ℝ))
    (hρ : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0))
    {S : Set ℝ} (hS : IsCompact S) (g : ℝ → F)
    (hg_cont : Continuous g) (hg_supp : ∀ s ∉ S, g s = 0) (t : ℝ) :
    Tendsto (fun n ↦ convolution ((ρ n).normed volume)
      g (ContinuousLinearMap.lsmul ℝ ℝ) volume t) atTop (𝓝 (g t)) :=
  (ContDiffBump.tendstoUniformly_normed_convolution hρ
    ((hasCompactSupport_of_vanish hS hg_supp).uniformContinuous_of_continuous
      hg_cont)).tendsto_at t

private lemma tendsto_prod_compact {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N) × ℝ)}
    (hK : IsCompact K) (F : ℕ → EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (Cbd : ℝ)
    (hF_cont : ∀ n, Continuous (F n)) (hf_cont : Continuous f) (_hCbd : 0 ≤ Cbd)
    (hF_bd : ∀ n z, z ∈ K → |F n z| ≤ Cbd) (hF_out : ∀ n z, z ∉ K → F n z = 0)
    (hf_out : ∀ z, z ∉ K → f z = 0)
    (hF_tend : ∀ z, Tendsto (fun n ↦ F n z) atTop (𝓝 (f z))) :
    Tendsto (fun n ↦ ∫ t, ∫ x, F n (x, t)) atTop (𝓝 (∫ t, ∫ x, f (x, t))) := by
  have hK_int : Integrable (K.indicator (fun _ ↦ (1 : ℝ))) (volume.prod volume) :=
    (integrableOn_const (hs := hK.measure_lt_top.ne)).integrable_indicator hK.measurableSet
  have hint_n : ∀ n, Integrable (F n) (volume.prod volume) := fun n ↦
    (hF_cont n).integrable_of_hasCompactSupport (hasCompactSupport_of_vanish hK (hF_out n))
  have hint_lim : Integrable f (volume.prod volume) :=
    hf_cont.integrable_of_hasCompactSupport (hasCompactSupport_of_vanish hK hf_out)
  have hbd_ae : ∀ n, ∀ᵐ z ∂(volume.prod volume),
      ‖F n z‖ ≤ Cbd * K.indicator (fun _ ↦ 1) z := fun n ↦ .of_forall fun z ↦ by
    by_cases hz : z ∈ K
    · simp [Set.indicator_of_mem hz, hF_bd n z hz]
    · simp [Set.indicator_of_notMem hz, hF_out n z hz]
  have ht := tendsto_integral_of_dominated_convergence
    (fun z ↦ Cbd * K.indicator (fun _ ↦ 1) z)
    (fun n ↦ (hint_n n).aestronglyMeasurable) (hK_int.const_mul Cbd) hbd_ae (.of_forall hF_tend)
  simpa only [fun n ↦ integral_prod_symm (F n) (hint_n n),
    integral_prod_symm f hint_lim] using ht

private lemma mollify_ibp_limit {N : ℕ}
    {φ w : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hφ_cd : ContDiff ℝ 2 (Function.uncurry φ)) (hφ_cpt : HasCompactSupport (Function.uncurry φ))
    (hw : CompactC21 w) :
    ∫ t, ∫ x, φ x t * deriv (w x) t * Δ (fun y ↦ w y t) x =
      -(∫ t, ∫ x, deriv (w x) t *
          ⟪gradient (fun y ↦ φ y t) x, gradient (fun y ↦ w y t) x⟫_ℝ) +
        (1 / 2 : ℝ) * ∫ t, ∫ x, deriv (φ x) t * ‖gradient (fun y ↦ w y t) x‖ ^ 2 := by
  let ρ : ℕ → ContDiffBump (0 : ℝ) := ContDiffBump.shrinking one_pos
  have hρ_lim : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking one_pos
  have hW_props := fun n ↦ time_mollify_ibp hφ_cd hφ_cpt hw ((ρ n).contDiff_normed (n := 1))
    ((ρ n).hasCompactSupport_normed (μ := volume))
  have hw_cpt := hw.cpt
  have hw_dt_cont := hw.dt_cont
  have hw_grad_cont := hw.grad_cont
  have hw_lap_cont := hw.lap_cont
  obtain ⟨Mdt, hMdt⟩ := (hasCompactSupport_of_vanish hw_cpt.isCompact fun z hz ↦
    deriv_φ_eq_zero_of_notMem z.1 z.2 hz).exists_bound_of_continuous hw_dt_cont
  obtain ⟨Mg, hMg⟩ := (hasCompactSupport_of_vanish hw_cpt.isCompact fun z hz ↦
    gradient_φ_eq_zero_of_notMem z.1 z.2 hz).exists_bound_of_continuous hw_grad_cont
  obtain ⟨MΔ, hMΔ⟩ := (hasCompactSupport_of_vanish hw_cpt.isCompact fun z hz ↦
    laplacian_φ_eq_zero_of_notMem z.1 z.2 hz).exists_bound_of_continuous hw_lap_cont
  have hW_dt_bd : ∀ n x t, |deriv (timeMollify ((ρ n).normed volume) w x) t| ≤ Mdt := fun n x t ↦ by
    rw [(hW_props n).2.2.1 x t]
    exact ContDiffBump.norm_normed_convolution_le (ρ n) (fun s ↦ hMdt (x, s)) t
  have hW_grad_bd : ∀ n x t,
      ‖gradient (fun y ↦ timeMollify ((ρ n).normed volume) w y t) x‖ ≤ Mg := fun n x t ↦ by
    rw [(hW_props n).1 t x]
    exact ContDiffBump.norm_normed_convolution_le (ρ n) (fun s ↦ hMg (x, s)) t
  have hW_lap_bd : ∀ n x t,
      |Δ (fun y ↦ timeMollify ((ρ n).normed volume) w y t) x| ≤ MΔ := fun n x t ↦ by
    rw [(hW_props n).2.1 t x]
    exact ContDiffBump.norm_normed_convolution_le (ρ n) (fun s ↦ hMΔ (x, s)) t
  have hS_w := hw_cpt.isCompact.image continuous_snd
  have hW_dt_tend : ∀ x t,
      Tendsto (fun n ↦ deriv (timeMollify ((ρ n).normed volume) w x) t)
        atTop (𝓝 (deriv (w x) t)) := fun x t ↦ by
    simp_rw [fun n ↦ (hW_props n).2.2.1 x t]
    have hc := hw_dt_cont.comp ((continuous_const (y := x)).prodMk continuous_id)
    dsimp only [Function.comp_def] at hc
    exact tendsto_conv_shrinking ρ hρ_lim hS_w (deriv (w x)) hc
      (fun s hs ↦ deriv_φ_eq_zero_of_notMem x s fun h ↦ hs ⟨(x, s), h, rfl⟩) t
  have hW_grad_tend : ∀ x t,
      Tendsto (fun n ↦ gradient (fun y ↦ timeMollify ((ρ n).normed volume) w y t) x) atTop
        (𝓝 (gradient (fun y ↦ w y t) x)) := fun x t ↦ by
    simp_rw [fun n ↦ (hW_props n).1 t x]
    have hc := hw_grad_cont.comp ((continuous_const (y := x)).prodMk continuous_id)
    dsimp only [Function.comp_def] at hc
    exact tendsto_conv_shrinking ρ hρ_lim hS_w (fun s ↦ gradient (fun y ↦ w y s) x) hc
      (fun s hs ↦ gradient_φ_eq_zero_of_notMem x s fun h ↦ hs ⟨(x, s), h, rfl⟩) t
  have hW_lap_tend : ∀ x t,
      Tendsto (fun n ↦ Δ (fun y ↦ timeMollify ((ρ n).normed volume) w y t) x) atTop
        (𝓝 (Δ (fun y ↦ w y t) x)) := fun x t ↦ by
    simp_rw [fun n ↦ (hW_props n).2.1 t x]
    have hc := hw_lap_cont.comp ((continuous_const (y := x)).prodMk continuous_id)
    dsimp only [Function.comp_def] at hc
    exact tendsto_conv_shrinking ρ hρ_lim hS_w (fun s ↦ Δ (fun y ↦ w y s) x) hc
      (fun s hs ↦ laplacian_φ_eq_zero_of_notMem x s fun h ↦ hs ⟨(x, s), h, rfl⟩) t
  obtain ⟨B0, hB0⟩ := hφ_cpt.exists_bound_of_continuous hφ_cd.continuous
  obtain ⟨B1, hB1⟩ := (hasCompactSupport_of_vanish hφ_cpt.isCompact fun z hz ↦
    gradient_φ_eq_zero_of_notMem z.1 z.2 hz).exists_bound_of_continuous
    (continuous_gradient_φ (hφ_cd.of_le (by norm_num)))
  obtain ⟨Bdt, hBdt⟩ := (hasCompactSupport_of_vanish hφ_cpt.isCompact fun z hz ↦
    deriv_φ_eq_zero_of_notMem z.1 z.2 hz).exists_bound_of_continuous
    (continuous_deriv_φ (hφ_cd.of_le (by norm_num)))
  have t1 : Tendsto (fun n ↦ ∫ t, ∫ x, φ x t *
        deriv (timeMollify ((ρ n).normed volume) w x) t *
        Δ (fun y ↦ timeMollify ((ρ n).normed volume) w y t) x)
      atTop (𝓝 (∫ t, ∫ x, φ x t * deriv (w x) t * Δ (fun y ↦ w y t) x)) := by
    refine tendsto_prod_compact hφ_cpt.isCompact
      (fun n z ↦ φ z.1 z.2 * deriv (timeMollify ((ρ n).normed volume) w z.1) z.2 *
        Δ (fun y ↦ timeMollify ((ρ n).normed volume) w y z.2) z.1)
      (fun z ↦ φ z.1 z.2 * deriv (w z.1) z.2 * Δ (fun y ↦ w y z.2) z.1)
      (max B0 0 * max Mdt 0 * max MΔ 0)
      (fun n ↦ (hφ_cd.continuous.mul (hW_props n).2.2.2.1).mul (hW_props n).2.2.2.2.2.1)
      ((hφ_cd.continuous.mul hw_dt_cont).mul hw_lap_cont) (by positivity)
      (fun n z _ ↦ by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul ((hB0 z).trans (le_max_left _ _))
          ((hW_dt_bd n z.1 z.2).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _))
          ((hW_lap_bd n z.1 z.2).trans (le_max_left _ _)) (abs_nonneg _) (by positivity))
      (fun n z hz ↦ by simp [φ_eq_zero_of_notMem z.1 z.2 hz])
      (fun z hz ↦ by simp [φ_eq_zero_of_notMem z.1 z.2 hz])
      fun z ↦ (tendsto_const_nhds.mul (hW_dt_tend z.1 z.2)).mul (hW_lap_tend z.1 z.2)
  have t2 : Tendsto (fun n ↦ ∫ t, ∫ x, deriv (timeMollify ((ρ n).normed volume) w x) t *
        ⟪gradient (fun y ↦ φ y t) x,
          gradient (fun y ↦ timeMollify ((ρ n).normed volume) w y t) x⟫_ℝ)
      atTop (𝓝 (∫ t, ∫ x, deriv (w x) t *
        ⟪gradient (fun y ↦ φ y t) x, gradient (fun y ↦ w y t) x⟫_ℝ)) := by
    refine tendsto_prod_compact hφ_cpt.isCompact
      (fun n z ↦ deriv (timeMollify ((ρ n).normed volume) w z.1) z.2 *
        ⟪gradient (fun y ↦ φ y z.2) z.1,
          gradient (fun y ↦ timeMollify ((ρ n).normed volume) w y z.2) z.1⟫_ℝ)
      (fun z ↦ deriv (w z.1) z.2 *
        ⟪gradient (fun y ↦ φ y z.2) z.1, gradient (fun y ↦ w y z.2) z.1⟫_ℝ)
      (max Mdt 0 * (max B1 0 * max Mg 0))
      (fun n ↦ (hW_props n).2.2.2.1.mul
        (((continuous_gradient_φ (hφ_cd.of_le (by norm_num)))).inner (hW_props n).2.2.2.2.1))
      (hw_dt_cont.mul ((continuous_gradient_φ (hφ_cd.of_le (by norm_num))).inner hw_grad_cont))
      (by positivity)
      (fun n z _ ↦ by
        rw [abs_mul]
        exact mul_le_mul ((hW_dt_bd n z.1 z.2).trans (le_max_left _ _))
          ((abs_real_inner_le_norm _ _).trans (mul_le_mul ((hB1 z).trans (le_max_left _ _))
            ((hW_grad_bd n z.1 z.2).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)))
          (abs_nonneg _) (le_max_right _ _))
      (fun n z hz ↦ by simp [gradient_φ_eq_zero_of_notMem z.1 z.2 hz])
      (fun z hz ↦ by simp [gradient_φ_eq_zero_of_notMem z.1 z.2 hz])
      fun z ↦ (hW_dt_tend z.1 z.2).mul (tendsto_const_nhds.inner (hW_grad_tend z.1 z.2))
  have t3 : Tendsto (fun n ↦ ∫ t, ∫ x,
        deriv (φ x) t * ‖gradient (fun y ↦ timeMollify ((ρ n).normed volume) w y t) x‖ ^ 2)
      atTop (𝓝 (∫ t, ∫ x, deriv (φ x) t * ‖gradient (fun y ↦ w y t) x‖ ^ 2)) := by
    refine tendsto_prod_compact hφ_cpt.isCompact
      (fun n z ↦ deriv (φ z.1) z.2 *
        ‖gradient (fun y ↦ timeMollify ((ρ n).normed volume) w y z.2) z.1‖ ^ 2)
      (fun z ↦ deriv (φ z.1) z.2 * ‖gradient (fun y ↦ w y z.2) z.1‖ ^ 2)
      (max Bdt 0 * (max Mg 0) ^ 2)
      (fun n ↦ (continuous_deriv_φ (hφ_cd.of_le (by norm_num))).mul
        ((hW_props n).2.2.2.2.1.norm.pow 2))
      ((continuous_deriv_φ (hφ_cd.of_le (by norm_num))).mul (hw_grad_cont.norm.pow 2))
      (by positivity)
      (fun n z _ ↦ by
        rw [abs_mul, abs_of_nonneg (sq_nonneg
          ‖gradient (fun y ↦ timeMollify ((ρ n).normed volume) w y z.2) z.1‖)]
        exact mul_le_mul ((hBdt z).trans (le_max_left _ _))
          (pow_le_pow_left₀ (norm_nonneg _) ((hW_grad_bd n z.1 z.2).trans (le_max_left _ _)) 2)
          (sq_nonneg _) (le_max_right _ _))
      (fun n z hz ↦ by simp [deriv_φ_eq_zero_of_notMem z.1 z.2 hz])
      (fun z hz ↦ by simp [deriv_φ_eq_zero_of_notMem z.1 z.2 hz])
      fun z ↦ tendsto_const_nhds.mul ((hW_grad_tend z.1 z.2).norm.pow 2)
  have t_rhs : Tendsto (fun n ↦
        -(∫ t, ∫ x, deriv (timeMollify ((ρ n).normed volume) w x) t *
            ⟪gradient (fun y ↦ φ y t) x,
              gradient (fun y ↦ timeMollify ((ρ n).normed volume) w y t) x⟫_ℝ) +
          (1 / 2 : ℝ) * ∫ t, ∫ x, deriv (φ x) t *
            ‖gradient (fun y ↦ timeMollify ((ρ n).normed volume) w y t) x‖ ^ 2)
      atTop (𝓝 (∫ t, ∫ x, φ x t * deriv (w x) t * Δ (fun y ↦ w y t) x)) := by
    simpa only [← fun n ↦ (hW_props n).2.2.2.2.2.2] using t1
  exact tendsto_nhds_unique t_rhs (t2.neg.add (t3.const_mul (1 / 2 : ℝ)))

/-- Mixed time-space gradient integration by parts on `Ω × I` for `C^{2,1}` functions `v` and
compactly supported `C²` test functions `φ` with `tsupport (uncurry φ) ⊆ Ω ×ˢ I`
(`\eqref{iint v_t}` and `\eqref{part-t-u}`, `main.tex:1023-1030`), proved via 1D time
mollification of `v`. -/
theorem setIntegral_mixed_time_space_ibp {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) {I : Set ℝ} (hI : IsOpen I)
    {φ v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hφ_cd : ContDiff ℝ 2 (Function.uncurry φ))
    (hφ_cpt : HasCompactSupport (Function.uncurry φ))
    (hφ_supp : tsupport (Function.uncurry φ) ⊆ Ω ×ˢ I)
    (hv : IsClassicalC21On Ω I v) :
    ∫ t in I, ∫ x in Ω, φ x t * deriv (v x) t * Δ (fun y ↦ v y t) x =
      -(∫ t in I, ∫ x in Ω,
          deriv (v x) t * ⟪gradient (fun y ↦ φ y t) x, gradient (fun y ↦ v y t) x⟫_ℝ) +
        (1 / 2 : ℝ) *
          ∫ t in I, ∫ x in Ω, deriv (φ x) t * ‖gradient (fun y ↦ v y t) x‖ ^ 2 := by
  obtain ⟨w, hw, hw_eq_K⟩ := exists_c21_compact_extension hΩ hI hφ_cpt.isCompact hφ_supp hv
  let K : Set (EuclideanSpace ℝ (Fin N) × ℝ) := tsupport (Function.uncurry φ)
  have heq (f g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
      (hf0 : ∀ x t, (x, t) ∉ K → f x t = 0) (hfg : ∀ x t, (x, t) ∈ K → f x t = g x t)
      (hg0 : ∀ x t, (x, t) ∉ K → g x t = 0) :
      ∫ t in I, ∫ x in Ω, f x t = ∫ t, ∫ x, g x t := by
    rw [setIntegral_time_space_eq_integral hφ_supp hf0]
    refine integral_congr_ae (.of_forall fun t ↦ integral_congr_ae (.of_forall fun x ↦ ?_))
    by_cases hmem : (x, t) ∈ K
    · exact hfg x t hmem
    · simp [hf0 x t hmem, hg0 x t hmem]
  have hs1 := heq (fun x t ↦ φ x t * deriv (v x) t * Δ (fun y ↦ v y t) x)
    (fun x t ↦ φ x t * deriv (w x) t * Δ (fun y ↦ w y t) x)
    (fun x t h ↦ by simp [φ_eq_zero_of_notMem x t h])
    (fun x t h ↦ by obtain ⟨_, hdt, _, hlap⟩ := hw_eq_K x t h; rw [hdt, hlap])
    (fun x t h ↦ by simp [φ_eq_zero_of_notMem x t h])
  have hs2 := heq
    (fun x t ↦ deriv (v x) t * ⟪gradient (fun y ↦ φ y t) x, gradient (fun y ↦ v y t) x⟫_ℝ)
    (fun x t ↦ deriv (w x) t * ⟪gradient (fun y ↦ φ y t) x, gradient (fun y ↦ w y t) x⟫_ℝ)
    (fun x t h ↦ by simp [gradient_φ_eq_zero_of_notMem x t h])
    (fun x t h ↦ by obtain ⟨_, hdt, hg, _⟩ := hw_eq_K x t h; rw [hdt, hg])
    (fun x t h ↦ by simp [gradient_φ_eq_zero_of_notMem x t h])
  have hs3 := heq (fun x t ↦ deriv (φ x) t * ‖gradient (fun y ↦ v y t) x‖ ^ 2)
    (fun x t ↦ deriv (φ x) t * ‖gradient (fun y ↦ w y t) x‖ ^ 2)
    (fun x t h ↦ by simp [deriv_φ_eq_zero_of_notMem x t h])
    (fun x t h ↦ by obtain ⟨_, _, hg, _⟩ := hw_eq_K x t h; rw [hg])
    (fun x t h ↦ by simp [deriv_φ_eq_zero_of_notMem x t h])
  rw [hs1, hs2, hs3]
  exact mollify_ibp_limit hφ_cd hφ_cpt hw

end SpaceTimeHelpers

section SpaceTimeAPI

theorem integrable_of_φ {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) {I : Set ℝ} (hI : IsOpen I)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hφ_cpt : HasCompactSupport (Function.uncurry φ))
    (hφ_supp : tsupport (Function.uncurry φ) ⊆ Ω ×ˢ I)
    {F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Ω ×ˢ I))
    (hF0 : ∀ x t, (x, t) ∉ tsupport (Function.uncurry φ) → F x t = 0) :
    Integrable (Function.uncurry F) (volume.prod volume) :=
  integrable_prod_of_continuousOn_compact hΩ hI hφ_cpt hφ_supp hF hF0

theorem setIntegral_time_space_eq_prod {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) {I : Set ℝ} (hI : IsOpen I)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hφ_cpt : HasCompactSupport (Function.uncurry φ))
    (hφ_supp : tsupport (Function.uncurry φ) ⊆ Ω ×ˢ I)
    {F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Ω ×ˢ I))
    (hF0 : ∀ x t, (x, t) ∉ tsupport (Function.uncurry φ) → F x t = 0) :
    (∫ t in I, ∫ x in Ω, F x t) = ∫ z, Function.uncurry F z := by
  rw [setIntegral_time_space_eq_integral hφ_supp hF0]
  exact (integral_prod_symm (Function.uncurry F)
    (integrable_prod_of_continuousOn_compact hΩ hI hφ_cpt hφ_supp hF hF0)).symm

theorem prod_integrable_of_φ {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) {I : Set ℝ} (hI : IsOpen I)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hφ_cpt : HasCompactSupport (Function.uncurry φ))
    (hφ_supp : tsupport (Function.uncurry φ) ⊆ Ω ×ˢ I)
    {F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Ω ×ˢ I))
    (hF0 : ∀ x t, (x, t) ∉ tsupport (Function.uncurry φ) → F x t = 0) :
    Integrable (fun t ↦ ∫ x in Ω, F x t) volume := by
  have hpi : Integrable (fun t ↦ ∫ x, F x t) volume :=
    (integrable_prod_of_continuousOn_compact hΩ hI hφ_cpt hφ_supp hF hF0).swap.integral_prod_left
  refine hpi.congr (.of_forall fun t ↦ ?_)
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
    hF0 x t fun h ↦ hx (hφ_supp h).1).symm

theorem setIntegral_time_space_mono {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) {I : Set ℝ} (hI : IsOpen I)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hφ_cpt : HasCompactSupport (Function.uncurry φ))
    (hφ_supp : tsupport (Function.uncurry φ) ⊆ Ω ×ˢ I)
    {F G : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Ω ×ˢ I))
    (hG : ContinuousOn (Function.uncurry G) (Ω ×ˢ I))
    (hF0 : ∀ x t, (x, t) ∉ tsupport (Function.uncurry φ) → F x t = 0)
    (hG0 : ∀ x t, (x, t) ∉ tsupport (Function.uncurry φ) → G x t = 0)
    (hFG : ∀ x ∈ Ω, ∀ t ∈ I, F x t ≤ G x t) :
    (∫ t in I, ∫ x in Ω, F x t) ≤ ∫ t in I, ∫ x in Ω, G x t := by
  rw [setIntegral_time_space_eq_prod hΩ hI hφ_cpt hφ_supp hF hF0,
    setIntegral_time_space_eq_prod hΩ hI hφ_cpt hφ_supp hG hG0]
  refine integral_mono (integrable_of_φ hΩ hI hφ_cpt hφ_supp hF hF0)
    (integrable_of_φ hΩ hI hφ_cpt hφ_supp hG hG0) fun ⟨x, t⟩ ↦ ?_
  by_cases h : (x, t) ∈ tsupport (Function.uncurry φ)
  · exact hFG x (hφ_supp h).1 t (hφ_supp h).2
  · simp [hF0 x t h, hG0 x t h]

theorem abs_setIntegral_time_space_le {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) {I : Set ℝ} (hI : IsOpen I)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hφ_cpt : HasCompactSupport (Function.uncurry φ))
    (hφ_supp : tsupport (Function.uncurry φ) ⊆ Ω ×ˢ I)
    {F G : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Ω ×ˢ I))
    (hG : ContinuousOn (Function.uncurry G) (Ω ×ˢ I))
    (hF0 : ∀ x t, (x, t) ∉ tsupport (Function.uncurry φ) → F x t = 0)
    (hG0 : ∀ x t, (x, t) ∉ tsupport (Function.uncurry φ) → G x t = 0)
    (hFG : ∀ x ∈ Ω, ∀ t ∈ I, |F x t| ≤ G x t) :
    |∫ t in I, ∫ x in Ω, F x t| ≤ ∫ t in I, ∫ x in Ω, G x t := by
  rw [setIntegral_time_space_eq_prod hΩ hI hφ_cpt hφ_supp hF hF0, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm (Function.uncurry F)).trans ?_
  rw [setIntegral_time_space_eq_prod hΩ hI hφ_cpt hφ_supp hG hG0]
  refine integral_mono (integrable_of_φ hΩ hI hφ_cpt hφ_supp hF hF0).norm
    (integrable_of_φ hΩ hI hφ_cpt hφ_supp hG hG0) fun ⟨x, t⟩ ↦ ?_
  by_cases h : (x, t) ∈ tsupport (Function.uncurry φ)
  · simpa [Real.norm_eq_abs] using hFG x (hφ_supp h).1 t (hφ_supp h).2
  · simp [hF0 x t h, hG0 x t h]

theorem gradient_add_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (g : E → ℝ) (c : ℝ) (x : E) :
    gradient (fun y ↦ g y + c) x = gradient g x := by
  rw [gradient, fderiv_add_const, ← gradient]

theorem laplacian_add_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (g : E → ℝ) (c : ℝ) (x : E) :
    Δ (fun y ↦ g y + c) x = Δ g x := by
  have hfn : fderiv ℝ (fun y ↦ g y + c) = fderiv ℝ g := funext fun y ↦ fderiv_add_const c
  rw [TauCeti.laplacian_eq_traceL, hfn, ← TauCeti.laplacian_eq_traceL]

theorem isClassicalC21On_add_const {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hu : IsClassicalC21On Ω I u) (c : ℝ) :
    IsClassicalC21On Ω I (fun x t ↦ u x t + c) := by
  rcases isClassicalC21On_def.mp hu with ⟨hΩ, hI, h2x, h1t, hc, hg, hf2, hdt⟩
  refine isClassicalC21On_def.mpr ⟨hΩ, hI, fun t ht ↦ (h2x t ht).add contDiffOn_const,
    fun x hx ↦ (h1t x hx).add contDiffOn_const, hc.add continuousOn_const,
    hg.congr fun z _ ↦ gradient_add_const (fun y ↦ u y z.2) c z.1,
    hf2.congr fun z _ ↦ by
      have hfn : fderiv ℝ (fun y ↦ u y z.2 + c) = fderiv ℝ (fun y ↦ u y z.2) :=
        funext fun y ↦ fderiv_add_const c
      rw [hfn],
    hdt.congr fun z _ ↦ deriv_add_const c⟩

end SpaceTimeAPI

end Papers.arxiv_2408_02893

