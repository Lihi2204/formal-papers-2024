module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hafida Massit, Mohamed Rossafi, and
   Choonkil Park, "Weaving continuous generalized frames for operators", arXiv:2401.00969 (v1),
   https://arxiv.org/abs/2401.00969v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00969.AtomicAndWeaving
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Analysis.Fredholm.Adjoint

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Approximate $L$-Duals, Operator Stability, Subset Erasure, and Perturbations

Formalization of Definition 2.9, Proposition 2.10, Theorem 2.11, Theorem 2.12,
Corollary 2.13(1)–(2), Proposition 2.14, Corollary 2.15, Definition 2.16, Theorem 2.17,
Corollary 2.18, and the joint infinite-dimensional non-vacuity witness for Hafida Massit,
Mohamed Rossafi, and Choonkil Park, *"Weaving continuous generalized frames for operators"*
(`arXiv:2401.00969v1`).

## Main declarations

- $L$-duals and approximate $L$-duals (`Papers.arxiv_2401_00969`):
  `IsContinuousLDual`, `isContinuousLDual_def`, `isContinuousLDual_iff`,
  `IsApproxContinuousLDualWithRate`, `IsApproxContinuousLDual`,
  `exists_isContinuousLDual_of_isApproxContinuousLDual` (Proposition 2.10),
  `isApproxContinuousLDual_of_perturbation` (Theorem 2.11, approximate $L$-dual case),
  `isApproxContinuousLDual_of_isContinuousLDual_perturbation` (Theorem 2.11, exact $L$-dual case).
- Operator compositions and closed-subspace embeddings (`Papers.arxiv_2401_00969`):
  `isWovenContinuousLGFrameWithBounds_comp_op` (Theorem 2.12 Part 1),
  `isWovenContinuousLGFrameWithBounds_comp_commute` (Theorem 2.12 Part 2),
  `isContinuousLGFrame_comp_isUnit` (Corollary 2.13(1)),
  `isContinuousLGFrame_postcomp_isUnit` (Corollary 2.13(2), ambient fiber),
  `isContinuousLGFrame_postcomp_isUnit_subspace` (Corollary 2.13(2), fiber subspaces).
- Subset erasure on `(μ.restrict Jᶜ)` and on the subtype `↥Jᶜ` (`Papers.arxiv_2401_00969`):
  `isWovenContinuousLGFrameWithBounds_restrict_compl` (Proposition 2.14, restricted measure),
  `isWovenContinuousLGFrameWithBounds_subtype_compl` (Proposition 2.14, subtype `↥Jᶜ`),
  `isContinuousLGFrameWithBounds_restrict_compl` (Corollary 2.15, restricted measure),
  `isContinuousLGFrameWithBounds_subtype_compl` (Corollary 2.15, subtype `↥Jᶜ`).
- Paley–Wiener and relative-min perturbations (`Papers.arxiv_2401_00969`):
  `IsPerturbationContinuousGFamily` (Definition 2.16),
  `isWovenContinuousLGFrameWithBounds_of_perturbation` (Theorem 2.17),
  `isWovenContinuousLGFrameWithBounds_of_norm_sub_le_min` (Corollary 2.18).
- Infinite-dimensional joint non-vacuity witness (`Papers.arxiv_2401_00969`):
  `exists_joint_nonvacuous_continuous_weaving_lp_Icc`.

## Source correspondence

From `main.tex` (`arXiv:2401.00969v1`):

- Definition 2.9 (lines 292–300): `Papers.arxiv_2401_00969.IsContinuousLDual`,
  `Papers.arxiv_2401_00969.IsApproxContinuousLDualWithRate`,
  `Papers.arxiv_2401_00969.IsApproxContinuousLDual`.
- Proposition 2.10 (lines 302–330):
  `Papers.arxiv_2401_00969.exists_isContinuousLDual_of_isApproxContinuousLDual`.
- Theorem 2.11 (lines 335–358):
  `Papers.arxiv_2401_00969.isApproxContinuousLDual_of_perturbation`,
  `Papers.arxiv_2401_00969.isApproxContinuousLDual_of_isContinuousLDual_perturbation`.
- Theorem 2.12 (lines 361–379):
  `Papers.arxiv_2401_00969.isWovenContinuousLGFrameWithBounds_comp_op`,
  `Papers.arxiv_2401_00969.isWovenContinuousLGFrameWithBounds_comp_commute`.
- Corollary 2.13(1)–(2) (lines 382–404):
  `Papers.arxiv_2401_00969.isContinuousLGFrame_comp_isUnit`,
  `Papers.arxiv_2401_00969.isContinuousLGFrame_postcomp_isUnit`,
  `Papers.arxiv_2401_00969.isContinuousLGFrame_postcomp_isUnit_subspace`.
- Proposition 2.14 (lines 407–423):
  `Papers.arxiv_2401_00969.isWovenContinuousLGFrameWithBounds_restrict_compl`,
  `Papers.arxiv_2401_00969.isWovenContinuousLGFrameWithBounds_subtype_compl`.
- Corollary 2.15 (lines 426–429):
  `Papers.arxiv_2401_00969.isContinuousLGFrameWithBounds_restrict_compl`,
  `Papers.arxiv_2401_00969.isContinuousLGFrameWithBounds_subtype_compl`.
- Definition 2.16 (lines 431–435):
  `Papers.arxiv_2401_00969.IsPerturbationContinuousGFamily`.
- Theorem 2.17 (lines 437–462):
  `Papers.arxiv_2401_00969.isWovenContinuousLGFrameWithBounds_of_perturbation`.
- Corollary 2.18 (lines 464–482):
  `Papers.arxiv_2401_00969.isWovenContinuousLGFrameWithBounds_of_norm_sub_le_min`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_2401_00969

/-! ### Definition 2.9, Proposition 2.10, and Theorem 2.11: $L$-duals and approximate $L$-duals -/

section DualsAndStability

variable {𝕜 H A : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [MeasurableSpace A] {K : A → Type*} [∀ ς, NormedAddCommGroup (K ς)]
  [∀ ς, InnerProductSpace 𝕜 (K ς)] [∀ ς, CompleteSpace (K ς)]
  {e : ℕ → ∀ ς : A, K ς}

/-- **Definition 2.9(1)**: Given `(e, μ)`-weakly measurable continuous $g$-Bessel families `χ` and
`ξ`, `ξ` is an **`L`-dual of `χ`** if `L f = contGMixedFrameCLM he μ ξ χ f` for every `f : H`
(whose weak integral is `⟪S_{ξ, χ} f, g⟫_𝕜 = ∫ ς, ⟪χ ς f, ξ ς g⟫_𝕜 ∂μ`, corresponding to
`∫ ς, ξ_ς^* (χ_ς f) dμ`). -/
def IsContinuousLDual (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A) (L : H →L[𝕜] H)
    (χ ξ : ∀ ς : A, H →L[𝕜] K ς) : Prop :=
  IsMeasurableGFamily e μ χ ∧ IsContinuousGBessel μ χ ∧
    IsMeasurableGFamily e μ ξ ∧ IsContinuousGBessel μ ξ ∧
    ∀ f : H, L f = contGMixedFrameCLM he μ ξ χ f

/-- Definitional equation for `Papers.arxiv_2401_00969.IsContinuousLDual`. -/
theorem isContinuousLDual_def (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A) (L : H →L[𝕜] H)
    (χ ξ : ∀ ς : A, H →L[𝕜] K ς) :
    IsContinuousLDual he μ L χ ξ =
      (IsMeasurableGFamily e μ χ ∧ IsContinuousGBessel μ χ ∧
        IsMeasurableGFamily e μ ξ ∧ IsContinuousGBessel μ ξ ∧
        ∀ f : H, L f = contGMixedFrameCLM he μ ξ χ f) := rfl

/-- Characterization of `Papers.arxiv_2401_00969.IsContinuousLDual`. -/
@[simp, grind =]
theorem isContinuousLDual_iff {he : IsMeasurableFiberSeq 𝕜 e} {μ : Measure A} {L : H →L[𝕜] H}
    {χ ξ : ∀ ς : A, H →L[𝕜] K ς} :
    IsContinuousLDual he μ L χ ξ ↔
      IsMeasurableGFamily e μ χ ∧ IsContinuousGBessel μ χ ∧
        IsMeasurableGFamily e μ ξ ∧ IsContinuousGBessel μ ξ ∧
        ∀ f : H, L f = contGMixedFrameCLM he μ ξ χ f := Iff.rfl

/-- **Definition 2.9(2)** (with explicit rate `t`): `ξ` is an **approximate `L`-dual of `χ` with
rate `t`** if both `χ` and `ξ` are `(e, μ)`-weakly measurable continuous $g$-Bessel families,
`0 < t < 1`, and `‖L f - contGMixedFrameCLM he μ ξ χ f‖ ≤ t * ‖L f‖` for all `f : H`. -/
def IsApproxContinuousLDualWithRate (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A)
    (L : H →L[𝕜] H) (χ ξ : ∀ ς : A, H →L[𝕜] K ς) (t : ℝ) : Prop :=
  IsMeasurableGFamily e μ χ ∧ IsContinuousGBessel μ χ ∧
    IsMeasurableGFamily e μ ξ ∧ IsContinuousGBessel μ ξ ∧
    0 < t ∧ t < 1 ∧ ∀ f : H, ‖L f - contGMixedFrameCLM he μ ξ χ f‖ ≤ t * ‖L f‖

/-- Definitional equation for `Papers.arxiv_2401_00969.IsApproxContinuousLDualWithRate`. -/
theorem isApproxContinuousLDualWithRate_def (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A)
    (L : H →L[𝕜] H) (χ ξ : ∀ ς : A, H →L[𝕜] K ς) (t : ℝ) :
    IsApproxContinuousLDualWithRate he μ L χ ξ t =
      (IsMeasurableGFamily e μ χ ∧ IsContinuousGBessel μ χ ∧
        IsMeasurableGFamily e μ ξ ∧ IsContinuousGBessel μ ξ ∧
        0 < t ∧ t < 1 ∧ ∀ f : H, ‖L f - contGMixedFrameCLM he μ ξ χ f‖ ≤ t * ‖L f‖) := rfl

/-- Characterization of `Papers.arxiv_2401_00969.IsApproxContinuousLDualWithRate`. -/
@[simp, grind =]
theorem isApproxContinuousLDualWithRate_iff {he : IsMeasurableFiberSeq 𝕜 e} {μ : Measure A}
    {L : H →L[𝕜] H} {χ ξ : ∀ ς : A, H →L[𝕜] K ς} {t : ℝ} :
    IsApproxContinuousLDualWithRate he μ L χ ξ t ↔
      IsMeasurableGFamily e μ χ ∧ IsContinuousGBessel μ χ ∧
        IsMeasurableGFamily e μ ξ ∧ IsContinuousGBessel μ ξ ∧
        0 < t ∧ t < 1 ∧ ∀ f : H, ‖L f - contGMixedFrameCLM he μ ξ χ f‖ ≤ t * ‖L f‖ := Iff.rfl

/-- **Definition 2.9(2)** (existential rate): `ξ` is an **approximate `L`-dual of `χ`** if it is an
approximate `L`-dual of `χ` with some rate `0 < t < 1`. -/
def IsApproxContinuousLDual (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A) (L : H →L[𝕜] H)
    (χ ξ : ∀ ς : A, H →L[𝕜] K ς) : Prop :=
  ∃ t, IsApproxContinuousLDualWithRate he μ L χ ξ t

/-- Definitional equation for `Papers.arxiv_2401_00969.IsApproxContinuousLDual`. -/
theorem isApproxContinuousLDual_def (he : IsMeasurableFiberSeq 𝕜 e) (μ : Measure A)
    (L : H →L[𝕜] H) (χ ξ : ∀ ς : A, H →L[𝕜] K ς) :
    IsApproxContinuousLDual he μ L χ ξ = ∃ t, IsApproxContinuousLDualWithRate he μ L χ ξ t := rfl

/-- Characterization of `Papers.arxiv_2401_00969.IsApproxContinuousLDual`. -/
@[simp, grind =]
theorem isApproxContinuousLDual_iff {he : IsMeasurableFiberSeq 𝕜 e} {μ : Measure A}
    {L : H →L[𝕜] H} {χ ξ : ∀ ς : A, H →L[𝕜] K ς} :
    IsApproxContinuousLDual he μ L χ ξ ↔
      ∃ t, IsApproxContinuousLDualWithRate he μ L χ ξ t := Iff.rfl

/-- **Proposition 2.10**: If `L : H →L[𝕜] H` has closed range (standing hypothesis of the paper)
and `ξ` is an approximate `L`-dual of `χ`, then there exists a bounded operator `U : H →L[𝕜] H`
such that `ς ↦ (ξ ς).comp U.adjoint` is an exact `L`-dual of `χ` and every `L f` in the range of
`L` is reconstructed as `L f = U (contGMixedFrameCLM he μ ξ χ f)`. -/
theorem exists_isContinuousLDual_of_isApproxContinuousLDual (he : IsMeasurableFiberSeq 𝕜 e)
    {μ : Measure A} {L : H →L[𝕜] H}
    (hL : IsClosed (LinearMap.range (L : H →ₗ[𝕜] H) : Set H))
    {χ ξ : ∀ ς : A, H →L[𝕜] K ς}
    (happrox : IsApproxContinuousLDual he μ L χ ξ) :
    ∃ U : H →L[𝕜] H,
      IsContinuousLDual he μ L χ (fun ς ↦ (ξ ς).comp U.adjoint) ∧
        ∀ f : H, L f = U (contGMixedFrameCLM he μ ξ χ f) := by
  obtain ⟨t, hχ_m, hχ_b, hξ_m, hξ_b, ht0, ht1, hrate⟩ := happrox
  set S : H →L[𝕜] H := contGMixedFrameCLM he μ ξ χ
  let R : Submodule 𝕜 H := LinearMap.range (L : H →ₗ[𝕜] H)
  have _ : CompleteSpace R := hL.completeSpace_coe
  have _ : R.HasOrthogonalProjection := inferInstance
  let eL := L.orthogonalKerEquivRange hL
  let r : R →L[𝕜] H :=
    (LinearMap.ker (L : H →ₗ[𝕜] H))ᗮ.subtypeL.comp eL.symm.toContinuousLinearMap
  have hr_apply (y : R) : L (r y) = (y : H) := L.orthogonalKerEquivRange_symm_apply hL y
  have hker_sub : ∀ x : H, L x = 0 → S x = 0 := fun x hx ↦ by
    have h := hrate x
    rw [hx, norm_zero, mul_zero, zero_sub, norm_neg] at h
    exact norm_le_zero_iff.mp h
  have hr_S (f : H) : S (r ⟨L f, ⟨f, rfl⟩⟩) = S f := by
    rw [← sub_eq_zero, ← map_sub]
    apply hker_sub
    rw [map_sub, hr_apply, sub_self]
  let P : H →L[𝕜] R := R.orthogonalProjectionOnto
  let D : R →L[𝕜] R := ContinuousLinearMap.id 𝕜 R - P.comp (S.comp r)
  have hD_norm : ‖D‖ ≤ t := by
    refine ContinuousLinearMap.opNorm_le_bound D ht0.le fun y ↦ ?_
    obtain ⟨f, hf⟩ := y.2
    have hy_norm : ‖L f‖ = ‖y‖ := by
      change ‖L f‖ = ‖(y : H)‖
      rw [← hf]
      rfl
    have hy_eq : y = ⟨L f, ⟨f, rfl⟩⟩ := Subtype.ext hf.symm
    have hDy : D y = P (L f - S f) := by
      rw [hy_eq]
      let yf : R := ⟨L f, ⟨f, rfl⟩⟩
      have h1 : (ContinuousLinearMap.id 𝕜 R) yf = P (L f) :=
        (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self yf).symm
      change (ContinuousLinearMap.id 𝕜 R) yf - P (S (r yf)) = _
      rw [h1, hr_S f, ← map_sub]
    rw [hDy]
    have hP_le : ‖P (L f - S f)‖ ≤ ‖L f - S f‖ := by
      calc ‖P (L f - S f)‖ ≤ ‖P‖ * ‖L f - S f‖ := P.le_opNorm _
        _ ≤ 1 * ‖L f - S f‖ :=
            mul_le_mul_of_nonneg_right R.orthogonalProjectionOnto_norm_le (norm_nonneg _)
        _ = ‖L f - S f‖ := one_mul _
    exact hP_le.trans ((hrate f).trans_eq (by rw [hy_norm]))
  have hunit : IsUnit (1 - D) := isUnit_one_sub_of_norm_lt_one (hD_norm.trans_lt ht1)
  have h1D : 1 - D = P.comp (S.comp r) := by
    ext y; simp [D]
  rw [h1D] at hunit
  let W : R →L[𝕜] R := Ring.inverse (P.comp (S.comp r))
  have hW_left : W.comp (P.comp (S.comp r)) = 1 := Ring.inverse_mul_cancel _ hunit
  let U : H →L[𝕜] H := R.subtypeL.comp (W.comp P)
  have hrec : ∀ f : H, L f = U (S f) := fun f ↦ by
    have hWS : W (P (S f)) = ⟨L f, ⟨f, rfl⟩⟩ := by
      rw [← hr_S f]
      exact DFunLike.congr_fun hW_left ⟨L f, ⟨f, rfl⟩⟩
    simp [U, hWS]
  obtain ⟨B_ξ, hB_ξ⟩ := hξ_b
  refine ⟨U, ⟨hχ_m, hχ_b, hξ_m.comp_right U.adjoint,
    (hB_ξ.comp_right U.adjoint).isContinuousGBessel, fun f ↦ ?_⟩, hrec⟩
  rw [← comp_contGMixedFrameCLM he hξ_m ⟨B_ξ, hB_ξ⟩ U, ContinuousLinearMap.comp_apply]
  exact hrec f

/-- **Theorem 2.11** (repaired approximate $L$-dual stability): Let `χ` be `(e, μ)`-weakly
measurable and continuous $g$-Bessel, let `Φ` be an approximate `L`-dual of `χ` with rate `t`
(`0 < t < 1`) and upper $g$-Bessel bound `D`, and let `ξ` be an `(e, μ)`-weakly measurable family
such that `ς ↦ ‖(χ ς - ξ ς) f‖ ^ 2` is `μ`-integrable with
`Real.sqrt (∫ ς, ‖(χ ς - ξ ς) f‖ ^ 2 ∂μ) ≤ G * ‖L f‖` (`0 ≤ G`) for every `f : H`. If
`Real.sqrt D * G < 1 - t` (repaired from `√(D * G) < 1 - t`; see `README.md#formalization-notes`),
then `Φ` is an
approximate `L`-dual of `ξ` with rate `t + Real.sqrt D * G`. -/
theorem isApproxContinuousLDual_of_perturbation (he : IsMeasurableFiberSeq 𝕜 e)
    {μ : Measure A} {L : H →L[𝕜] H} {χ Φ ξ : ∀ ς : A, H →L[𝕜] K ς}
    {t D G : ℝ}
    (happrox : IsApproxContinuousLDualWithRate he μ L χ Φ t)
    (hΦ_D : IsContinuousGBesselWithBound μ Φ D)
    (hξ_m : IsMeasurableGFamily e μ ξ)
    (hG0 : 0 ≤ G)
    (hdiff_int : ∀ f : H, Integrable (fun ς ↦ ‖(χ ς - ξ ς) f‖ ^ 2) μ)
    (hdiff_le : ∀ f : H, Real.sqrt (∫ ς, ‖(χ ς - ξ ς) f‖ ^ 2 ∂μ) ≤ G * ‖L f‖)
    (hsmall : Real.sqrt D * G < 1 - t) :
    IsApproxContinuousLDualWithRate he μ L ξ Φ (t + Real.sqrt D * G) := by
  obtain ⟨hχ_m, ⟨B, hB⟩, hΦ_m, _, ht0, _, hrate⟩ := happrox
  have hξ_b : IsContinuousGBesselWithBound μ ξ ((Real.sqrt B + G * ‖L‖) ^ 2) := by
    refine ⟨sq_nonneg _, fun f ↦ ?_⟩
    have hsub : (fun ς : A ↦ ξ ς f) = (fun ς ↦ χ ς f) - fun ς ↦ (χ ς - ξ ς) f := by
      ext ς; simp [sub_apply]
    have hs_χ : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ (fun ς ↦ χ ς f) :=
      hχ_m.isSquareIntegrableFiberSection_apply hB.isContinuousGBessel f
    have hs_d : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ (fun ς ↦ (χ ς - ξ ς) f) :=
      ⟨(hχ_m.sub hξ_m) f, hdiff_int f⟩
    have hs_ξ : IsSquareIntegrableFiberSection (𝕜 := 𝕜) e μ (fun ς ↦ ξ ς f) := by
      rw [hsub]; exact hs_χ.sub he hs_d
    refine ⟨hs_ξ.2, ?_⟩
    have htri : ‖FiberDirectIntegralL2.mk he μ (fun ς ↦ ξ ς f) hs_ξ‖ ≤
        ‖FiberDirectIntegralL2.mk he μ (fun ς ↦ χ ς f) hs_χ‖ +
          ‖FiberDirectIntegralL2.mk he μ (fun ς ↦ (χ ς - ξ ς) f) hs_d‖ := by
      have hmk_eq : FiberDirectIntegralL2.mk he μ (fun ς ↦ ξ ς f) hs_ξ =
          FiberDirectIntegralL2.mk he μ (fun ς ↦ χ ς f) hs_χ -
            FiberDirectIntegralL2.mk he μ (fun ς ↦ (χ ς - ξ ς) f) hs_d := by
        rw [FiberDirectIntegralL2.mk_sub he, FiberDirectIntegralL2.mk_eq_mk_iff]
        exact Eventually.of_forall fun ς ↦ by simp [sub_apply]
      rw [hmk_eq]
      exact norm_sub_le _ _
    rw [FiberDirectIntegralL2.norm_mk he, FiberDirectIntegralL2.norm_mk he,
      FiberDirectIntegralL2.norm_mk he] at htri
    have h1 : Real.sqrt (∫ ς, ‖χ ς f‖ ^ 2 ∂μ) ≤ Real.sqrt B * ‖f‖ := by
      rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg B) (norm_nonneg f)),
        mul_pow, Real.sq_sqrt hB.nonneg]
      exact Real.sqrt_le_sqrt (hB.integral_le f)
    have h2 : Real.sqrt (∫ ς, ‖(χ ς - ξ ς) f‖ ^ 2 ∂μ) ≤ G * ‖L‖ * ‖f‖ :=
      (hdiff_le f).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (L.le_opNorm f) hG0)
    have h3 : Real.sqrt (∫ ς, ‖ξ ς f‖ ^ 2 ∂μ) ≤ (Real.sqrt B + G * ‖L‖) * ‖f‖ := by
      calc Real.sqrt (∫ ς, ‖ξ ς f‖ ^ 2 ∂μ) ≤ Real.sqrt B * ‖f‖ + G * ‖L‖ * ‖f‖ :=
            htri.trans (add_le_add h1 h2)
        _ = (Real.sqrt B + G * ‖L‖) * ‖f‖ := by ring
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
    rwa [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), mul_pow] at hsq
  have ht'_pos : 0 < t + Real.sqrt D * G := by positivity
  have ht'_lt : t + Real.sqrt D * G < 1 := by linarith
  refine ⟨hξ_m, hξ_b.isContinuousGBessel, hΦ_m, hΦ_D.isContinuousGBessel, ht'_pos, ht'_lt,
    fun f ↦ ?_⟩
  have hdiff_S : contGMixedFrameCLM he μ Φ χ f - contGMixedFrameCLM he μ Φ ξ f =
      contGSynthesisCLM he μ Φ
        (contGAnalysisCLM he μ χ f - contGAnalysisCLM he μ ξ f) := by
    rw [contGMixedFrameCLM_apply, contGMixedFrameCLM_apply, ← map_sub]
  have han_norm : ‖contGAnalysisCLM he μ χ f - contGAnalysisCLM he μ ξ f‖ ≤ G * ‖L f‖ := by
    rw [contGAnalysisCLM_apply he hχ_m hB.isContinuousGBessel f,
      contGAnalysisCLM_apply he hξ_m hξ_b.isContinuousGBessel f,
      FiberDirectIntegralL2.mk_sub he, FiberDirectIntegralL2.norm_mk he]
    have hcongr : (∫ ς, ‖((fun ς ↦ χ ς f) - fun ς ↦ ξ ς f) ς‖ ^ 2 ∂μ) =
        ∫ ς, ‖(χ ς - ξ ς) f‖ ^ 2 ∂μ := rfl
    rw [hcongr]
    exact hdiff_le f
  have hS_diff_le :
      ‖contGMixedFrameCLM he μ Φ χ f - contGMixedFrameCLM he μ Φ ξ f‖ ≤
        Real.sqrt D * G * ‖L f‖ := by
    rw [hdiff_S]
    calc ‖contGSynthesisCLM he μ Φ (contGAnalysisCLM he μ χ f - contGAnalysisCLM he μ ξ f)‖
        ≤ ‖contGSynthesisCLM he μ Φ‖ *
            ‖contGAnalysisCLM he μ χ f - contGAnalysisCLM he μ ξ f‖ :=
          (contGSynthesisCLM he μ Φ).le_opNorm _
      _ ≤ Real.sqrt D * (G * ‖L f‖) :=
          mul_le_mul (hΦ_D.opNorm_contGSynthesisCLM_le he) han_norm
            (norm_nonneg _) (Real.sqrt_nonneg D)
      _ = Real.sqrt D * G * ‖L f‖ := by ring
  calc ‖L f - contGMixedFrameCLM he μ Φ ξ f‖
      = ‖(L f - contGMixedFrameCLM he μ Φ χ f) +
          (contGMixedFrameCLM he μ Φ χ f - contGMixedFrameCLM he μ Φ ξ f)‖ := by abel_nf
    _ ≤ ‖L f - contGMixedFrameCLM he μ Φ χ f‖ +
          ‖contGMixedFrameCLM he μ Φ χ f - contGMixedFrameCLM he μ Φ ξ f‖ := norm_add_le _ _
    _ ≤ t * ‖L f‖ + Real.sqrt D * G * ‖L f‖ := add_le_add (hrate f) hS_diff_le
    _ = (t + Real.sqrt D * G) * ‖L f‖ := by ring

/-- **Theorem 2.11** (repaired exact $L$-dual stability): If `Φ` is an exact `L`-dual of `χ` with
upper $g$-Bessel bound `D` and `Real.sqrt D * G < 1` (repaired from `D * G < 1`; see
`README.md#formalization-notes`),
then `Φ` is an approximate `L`-dual of `ξ`. -/
theorem isApproxContinuousLDual_of_isContinuousLDual_perturbation
    (he : IsMeasurableFiberSeq 𝕜 e) {μ : Measure A} {L : H →L[𝕜] H}
    {χ Φ ξ : ∀ ς : A, H →L[𝕜] K ς} {D G : ℝ}
    (hdual : IsContinuousLDual he μ L χ Φ)
    (hΦ_D : IsContinuousGBesselWithBound μ Φ D)
    (hξ_m : IsMeasurableGFamily e μ ξ)
    (hG0 : 0 ≤ G)
    (hdiff_int : ∀ f : H, Integrable (fun ς ↦ ‖(χ ς - ξ ς) f‖ ^ 2) μ)
    (hdiff_le : ∀ f : H, Real.sqrt (∫ ς, ‖(χ ς - ξ ς) f‖ ^ 2 ∂μ) ≤ G * ‖L f‖)
    (hsmall : Real.sqrt D * G < 1) :
    IsApproxContinuousLDual he μ L ξ Φ := by
  obtain ⟨hχ_m, hχ_b, hΦ_m, hΦ_b, hLf⟩ := hdual
  let t₀ : ℝ := (1 - Real.sqrt D * G) / 2
  have ht₀_pos : 0 < t₀ := by dsimp only [t₀]; linarith
  have ht₀_lt : t₀ < 1 := by
    have hnn : 0 ≤ Real.sqrt D * G := mul_nonneg (Real.sqrt_nonneg D) hG0
    dsimp only [t₀]; linarith
  have hsmall' : Real.sqrt D * G < 1 - t₀ := by dsimp only [t₀]; linarith
  have happrox0 : IsApproxContinuousLDualWithRate he μ L χ Φ t₀ := by
    refine ⟨hχ_m, hχ_b, hΦ_m, hΦ_b, ht₀_pos, ht₀_lt, fun f ↦ ?_⟩
    rw [← hLf f, sub_self, norm_zero]
    positivity
  exact ⟨t₀ + Real.sqrt D * G,
    isApproxContinuousLDual_of_perturbation he happrox0 hΦ_D hξ_m hG0 hdiff_int hdiff_le hsmall'⟩

end DualsAndStability

/-! ### Theorem 2.12 and Corollary 2.13: Operator compositions and closed-subspace embeddings -/

section OperatorPerturbations

variable {𝕜 H A : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [MeasurableSpace A] {K : A → Type*} [∀ ς, NormedAddCommGroup (K ς)]
  [∀ ς, InnerProductSpace 𝕜 (K ς)]

/-- **Theorem 2.12 (Part 1, repaired)**: Let `(χ, ξ)` be `(a, b)`-woven continuous `L`-$g$-frames,
let `T : H →L[𝕜] H`, and let `T₁, T₂ : ∀ ς : A, K ς →L[𝕜] K ς` be fiberwise operator families
satisfying two-sided uniform bounds `α * ‖v‖ ≤ ‖T₁ ς v‖ ≤ β * ‖v‖` and
`α * ‖v‖ ≤ ‖T₂ ς v‖ ≤ β * ‖v‖` with `0 < α ≤ β` (repaired from the printed one-sided bounds; see
`README.md#formalization-notes`), together with integrability of the composed fiberwise squared
norms (automatic under
bounded measurable fiber operator fields). Then `ς ↦ T₁ ς ∘ χ ς ∘ T` and `ς ↦ T₂ ς ∘ ξ ς ∘ T` are
woven continuous `(T.adjoint.comp L)`-$g$-frames with universal bounds `α ^ 2 * a` and
`max (β ^ 2 * b * ‖T‖ ^ 2) (α ^ 2 * a)`. -/
theorem isWovenContinuousLGFrameWithBounds_comp_op {μ : Measure A}
    {L T : H →L[𝕜] H} {χ ξ : ∀ ς : A, H →L[𝕜] K ς}
    {T₁ T₂ : ∀ ς : A, K ς →L[𝕜] K ς} {a b α β : ℝ}
    (hwoven : IsWovenContinuousLGFrameWithBounds μ L χ ξ a b)
    (hα : 0 < α)
    (hT₁_lo : ∀ ς (v : K ς), α * ‖v‖ ≤ ‖T₁ ς v‖)
    (hT₁_hi : ∀ ς (v : K ς), ‖T₁ ς v‖ ≤ β * ‖v‖)
    (hT₂_lo : ∀ ς (v : K ς), α * ‖v‖ ≤ ‖T₂ ς v‖)
    (hT₂_hi : ∀ ς (v : K ς), ‖T₂ ς v‖ ≤ β * ‖v‖)
    (hint₁ : ∀ f : H, Integrable (fun ς ↦ ‖T₁ ς (χ ς (T f))‖ ^ 2) μ)
    (hint₂ : ∀ f : H, Integrable (fun ς ↦ ‖T₂ ς (ξ ς (T f))‖ ^ 2) μ) :
    IsWovenContinuousLGFrameWithBounds μ (T.adjoint.comp L)
      (fun ς ↦ (T₁ ς).comp ((χ ς).comp T))
      (fun ς ↦ (T₂ ς).comp ((ξ ς).comp T))
      (α ^ 2 * a) (max (β ^ 2 * b * ‖T‖ ^ 2) (α ^ 2 * a)) := by
  obtain ⟨hχ_lg, hξ_lg, ha, hab, hweave⟩ := hwoven
  have hlo_pos : 0 < α ^ 2 * a := mul_pos (sq_pos_of_pos hα) ha
  refine IsWovenContinuousLGFrameWithBounds.of_universal_bounds hint₁ hint₂ hlo_pos
    (le_max_right _ _) fun J hJ f ↦ ⟨?_, ?_⟩
  · have hJ_lo : α ^ 2 * (∫ ς in J, ‖χ ς (T f)‖ ^ 2 ∂μ) ≤
        ∫ ς in J, ‖T₁ ς (χ ς (T f))‖ ^ 2 ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono_ae
        ((hχ_lg.isContinuousGBessel.integrable (T f)).integrableOn.const_mul (α ^ 2))
        (hint₁ f).integrableOn (Eventually.of_forall fun ς ↦ ?_)
      simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) (hT₁_lo ς (χ ς (T f))) 2
    have hJc_lo : α ^ 2 * (∫ ς in Jᶜ, ‖ξ ς (T f)‖ ^ 2 ∂μ) ≤
        ∫ ς in Jᶜ, ‖T₂ ς (ξ ς (T f))‖ ^ 2 ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono_ae
        ((hξ_lg.isContinuousGBessel.integrable (T f)).integrableOn.const_mul (α ^ 2))
        (hint₂ f).integrableOn (Eventually.of_forall fun ς ↦ ?_)
      simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) (hT₂_lo ς (ξ ς (T f))) 2
    have hadj : (T.adjoint.comp L).adjoint f = L.adjoint (T f) := by
      rw [ContinuousLinearMap.adjoint_comp, T.adjoint_adjoint, ContinuousLinearMap.comp_apply]
    have hw_lo := (hweave hJ (T f)).1
    calc α ^ 2 * a * ‖(T.adjoint.comp L).adjoint f‖ ^ 2
        = α ^ 2 * (a * ‖L.adjoint (T f)‖ ^ 2) := by rw [hadj]; ring
      _ ≤ α ^ 2 * ((∫ ς in J, ‖χ ς (T f)‖ ^ 2 ∂μ) + (∫ ς in Jᶜ, ‖ξ ς (T f)‖ ^ 2 ∂μ)) :=
          mul_le_mul_of_nonneg_left hw_lo (sq_nonneg α)
      _ = α ^ 2 * (∫ ς in J, ‖χ ς (T f)‖ ^ 2 ∂μ) + α ^ 2 * (∫ ς in Jᶜ, ‖ξ ς (T f)‖ ^ 2 ∂μ) :=
          mul_add _ _ _
      _ ≤ (∫ ς in J, ‖T₁ ς (χ ς (T f))‖ ^ 2 ∂μ) + (∫ ς in Jᶜ, ‖T₂ ς (ξ ς (T f))‖ ^ 2 ∂μ) :=
          add_le_add hJ_lo hJc_lo
  · have hJ_hi : (∫ ς in J, ‖T₁ ς (χ ς (T f))‖ ^ 2 ∂μ) ≤
        β ^ 2 * ∫ ς in J, ‖χ ς (T f)‖ ^ 2 ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono_ae (hint₁ f).integrableOn
        ((hχ_lg.isContinuousGBessel.integrable (T f)).integrableOn.const_mul (β ^ 2))
        (Eventually.of_forall fun ς ↦ ?_)
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hT₁_hi ς (χ ς (T f))) 2
    have hJc_hi : (∫ ς in Jᶜ, ‖T₂ ς (ξ ς (T f))‖ ^ 2 ∂μ) ≤
        β ^ 2 * ∫ ς in Jᶜ, ‖ξ ς (T f)‖ ^ 2 ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono_ae (hint₂ f).integrableOn
        ((hξ_lg.isContinuousGBessel.integrable (T f)).integrableOn.const_mul (β ^ 2))
        (Eventually.of_forall fun ς ↦ ?_)
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hT₂_hi ς (ξ ς (T f))) 2
    have hw_hi := (hweave hJ (T f)).2
    have hTf : ‖T f‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖f‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm f) 2
    have hb0 : 0 ≤ b := ha.le.trans hab
    calc (∫ ς in J, ‖T₁ ς (χ ς (T f))‖ ^ 2 ∂μ) + (∫ ς in Jᶜ, ‖T₂ ς (ξ ς (T f))‖ ^ 2 ∂μ)
        ≤ β ^ 2 * ((∫ ς in J, ‖χ ς (T f)‖ ^ 2 ∂μ) + (∫ ς in Jᶜ, ‖ξ ς (T f)‖ ^ 2 ∂μ)) := by
            linarith
      _ ≤ β ^ 2 * (b * ‖T f‖ ^ 2) := mul_le_mul_of_nonneg_left hw_hi (sq_nonneg β)
      _ ≤ β ^ 2 * (b * (‖T‖ ^ 2 * ‖f‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTf hb0) (sq_nonneg β)
      _ = (β ^ 2 * b * ‖T‖ ^ 2) * ‖f‖ ^ 2 := by ring
      _ ≤ max (β ^ 2 * b * ‖T‖ ^ 2) (α ^ 2 * a) * ‖f‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)

/-- **Theorem 2.12 (Part 2, repaired)**: If in addition `T.comp L.adjoint = L.adjoint.comp T` and
`α * ‖f‖ ≤ ‖T f‖` for all `f : H`, then `ς ↦ T₁ ς ∘ χ ς ∘ T` and `ς ↦ T₂ ς ∘ ξ ς ∘ T` are woven
continuous `L`-$g$-frames with universal bounds `α ^ 4 * a` and
`max (β ^ 2 * b * ‖T‖ ^ 2) (α ^ 4 * a)` (which equals `β ^ 2 * b * ‖T‖ ^ 2` whenever `L ≠ 0`). -/
theorem isWovenContinuousLGFrameWithBounds_comp_commute {μ : Measure A}
    {L T : H →L[𝕜] H} {χ ξ : ∀ ς : A, H →L[𝕜] K ς}
    {T₁ T₂ : ∀ ς : A, K ς →L[𝕜] K ς} {a b α β : ℝ}
    (hwoven : IsWovenContinuousLGFrameWithBounds μ L χ ξ a b)
    (hα : 0 < α)
    (hT₁_lo : ∀ ς (v : K ς), α * ‖v‖ ≤ ‖T₁ ς v‖)
    (hT₁_hi : ∀ ς (v : K ς), ‖T₁ ς v‖ ≤ β * ‖v‖)
    (hT₂_lo : ∀ ς (v : K ς), α * ‖v‖ ≤ ‖T₂ ς v‖)
    (hT₂_hi : ∀ ς (v : K ς), ‖T₂ ς v‖ ≤ β * ‖v‖)
    (hint₁ : ∀ f : H, Integrable (fun ς ↦ ‖T₁ ς (χ ς (T f))‖ ^ 2) μ)
    (hint₂ : ∀ f : H, Integrable (fun ς ↦ ‖T₂ ς (ξ ς (T f))‖ ^ 2) μ)
    (hcomm : T.comp L.adjoint = L.adjoint.comp T)
    (hT_lo : ∀ f : H, α * ‖f‖ ≤ ‖T f‖) :
    IsWovenContinuousLGFrameWithBounds μ L
      (fun ς ↦ (T₁ ς).comp ((χ ς).comp T))
      (fun ς ↦ (T₂ ς).comp ((ξ ς).comp T))
      (α ^ 4 * a) (max (β ^ 2 * b * ‖T‖ ^ 2) (α ^ 4 * a)) := by
  have hpart1 := isWovenContinuousLGFrameWithBounds_comp_op hwoven hα hT₁_lo hT₁_hi
    hT₂_lo hT₂_hi hint₁ hint₂
  obtain ⟨hχ_lg, hξ_lg, ha, hab, hweave⟩ := hwoven
  have hlo_pos : 0 < α ^ 4 * a := mul_pos (pow_pos hα 4) ha
  refine IsWovenContinuousLGFrameWithBounds.of_universal_bounds hint₁ hint₂ hlo_pos
    (le_max_right _ _) fun J hJ f ↦ ⟨?_, ?_⟩
  · have hTL : (T.adjoint.comp L).adjoint f = T (L.adjoint f) := by
      rw [ContinuousLinearMap.adjoint_comp, T.adjoint_adjoint, ← ContinuousLinearMap.comp_apply,
        ← hcomm, ContinuousLinearMap.comp_apply]
    have hsq : α ^ 2 * ‖L.adjoint f‖ ^ 2 ≤ ‖T (L.adjoint f)‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) (hT_lo (L.adjoint f)) 2
    have hw1 := (hpart1.2.2.2.2 hJ f).1
    calc α ^ 4 * a * ‖L.adjoint f‖ ^ 2
        = α ^ 2 * a * (α ^ 2 * ‖L.adjoint f‖ ^ 2) := by ring
      _ ≤ α ^ 2 * a * ‖T (L.adjoint f)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = α ^ 2 * a * ‖(T.adjoint.comp L).adjoint f‖ ^ 2 := by rw [hTL]
      _ ≤ (∫ ς in J, ‖T₁ ς (χ ς (T f))‖ ^ 2 ∂μ) + (∫ ς in Jᶜ, ‖T₂ ς (ξ ς (T f))‖ ^ 2 ∂μ) := hw1
  · have hJ_hi : (∫ ς in J, ‖T₁ ς (χ ς (T f))‖ ^ 2 ∂μ) ≤
        β ^ 2 * ∫ ς in J, ‖χ ς (T f)‖ ^ 2 ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono_ae (hint₁ f).integrableOn
        ((hχ_lg.isContinuousGBessel.integrable (T f)).integrableOn.const_mul (β ^ 2))
        (Eventually.of_forall fun ς ↦ ?_)
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hT₁_hi ς (χ ς (T f))) 2
    have hJc_hi : (∫ ς in Jᶜ, ‖T₂ ς (ξ ς (T f))‖ ^ 2 ∂μ) ≤
        β ^ 2 * ∫ ς in Jᶜ, ‖ξ ς (T f)‖ ^ 2 ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono_ae (hint₂ f).integrableOn
        ((hξ_lg.isContinuousGBessel.integrable (T f)).integrableOn.const_mul (β ^ 2))
        (Eventually.of_forall fun ς ↦ ?_)
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hT₂_hi ς (ξ ς (T f))) 2
    have hw_hi := (hweave hJ (T f)).2
    have hTf : ‖T f‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖f‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm f) 2
    have hb0 : 0 ≤ b := ha.le.trans hab
    calc (∫ ς in J, ‖T₁ ς (χ ς (T f))‖ ^ 2 ∂μ) + (∫ ς in Jᶜ, ‖T₂ ς (ξ ς (T f))‖ ^ 2 ∂μ)
        ≤ β ^ 2 * ((∫ ς in J, ‖χ ς (T f)‖ ^ 2 ∂μ) + (∫ ς in Jᶜ, ‖ξ ς (T f)‖ ^ 2 ∂μ)) := by
            linarith
      _ ≤ β ^ 2 * (b * ‖T f‖ ^ 2) := mul_le_mul_of_nonneg_left hw_hi (sq_nonneg β)
      _ ≤ β ^ 2 * (b * (‖T‖ ^ 2 * ‖f‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTf hb0) (sq_nonneg β)
      _ = (β ^ 2 * b * ‖T‖ ^ 2) * ‖f‖ ^ 2 := by ring
      _ ≤ max (β ^ 2 * b * ‖T‖ ^ 2) (α ^ 4 * a) * ‖f‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)

omit [CompleteSpace H] [MeasurableSpace A] in
private lemma exists_lower_bound_of_isUnit [Nontrivial H] {T : H →L[𝕜] H} (hT : IsUnit T) :
    ∃ c > 0, ∀ x : H, c * ‖x‖ ≤ ‖T x‖ := by
  obtain ⟨u, rfl⟩ := hT
  let uinv : H →L[𝕜] H := ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H)
  have huinv_pos : 0 < ‖uinv‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have h10 : (1 : H →L[𝕜] H) = 0 := by
      calc (1 : H →L[𝕜] H) = ((u * u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H) := by simp
        _ = (u : H →L[𝕜] H) * uinv := rfl
        _ = 0 := by rw [h0, mul_zero]
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    exact hx (by simpa using DFunLike.congr_fun h10 x)
  refine ⟨‖uinv‖⁻¹, inv_pos.mpr huinv_pos, fun x ↦ ?_⟩
  have hx_eq : x = uinv ((u : H →L[𝕜] H) x) := by
    have hm : uinv.comp (u : H →L[𝕜] H) = 1 := u.inv_val
    exact (DFunLike.congr_fun hm x).symm
  exact (inv_mul_le_iff₀ huinv_pos).mpr ((congr_arg norm hx_eq).trans_le (uinv.le_opNorm _))

/-- **Corollary 2.13(1)**: If `χ` is a continuous `L`-$g$-frame and `T : H →L[𝕜] H` is invertible
(`IsUnit T`) and commutes with `L.adjoint`, then `ς ↦ (χ ς).comp T` is a continuous
`L`-$g$-frame. -/
theorem isContinuousLGFrame_comp_isUnit {μ : Measure A} {L T : H →L[𝕜] H}
    {χ : ∀ ς : A, H →L[𝕜] K ς}
    (hχ : IsContinuousLGFrame μ L χ) (hT : IsUnit T)
    (hcomm : T.comp L.adjoint = L.adjoint.comp T) :
    IsContinuousLGFrame μ L (fun ς ↦ (χ ς).comp T) := by
  by_cases hH : Nontrivial H
  · obtain ⟨a, b, hab⟩ := hχ
    obtain ⟨c, hc_pos, hc_lo⟩ := exists_lower_bound_of_isUnit hT
    let b' : ℝ := max (b * ‖T‖ ^ 2) (c ^ 2 * a)
    refine ⟨c ^ 2 * a, b', mul_pos (sq_pos_of_pos hc_pos) hab.lower_pos, le_max_right _ _,
      fun f ↦ ⟨hab.integrable (T f), ?_, ?_⟩⟩
    · have hL_le : c * ‖L.adjoint f‖ ≤ ‖L.adjoint (T f)‖ := by
        have heq : T (L.adjoint f) = L.adjoint (T f) := DFunLike.congr_fun hcomm f
        simpa only [heq] using hc_lo (L.adjoint f)
      have hsq : c ^ 2 * ‖L.adjoint f‖ ^ 2 ≤ ‖L.adjoint (T f)‖ ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) hL_le 2
      calc c ^ 2 * a * ‖L.adjoint f‖ ^ 2
          = a * (c ^ 2 * ‖L.adjoint f‖ ^ 2) := by ring
        _ ≤ a * ‖L.adjoint (T f)‖ ^ 2 := mul_le_mul_of_nonneg_left hsq hab.lower_pos.le
        _ ≤ ∫ ς, ‖χ ς (T f)‖ ^ 2 ∂μ := hab.lower_le _
    · have huf_sq : ‖T f‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖f‖ ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm f) 2
      calc (∫ ς, ‖((χ ς).comp T) f‖ ^ 2 ∂μ)
          ≤ b * ‖T f‖ ^ 2 := hab.le_upper _
        _ ≤ b * (‖T‖ ^ 2 * ‖f‖ ^ 2) := mul_le_mul_of_nonneg_left huf_sq hab.upper_pos.le
        _ = (b * ‖T‖ ^ 2) * ‖f‖ ^ 2 := by ring
        _ ≤ b' * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · rw [not_nontrivial_iff_subsingleton] at hH
    refine ⟨1, 1, zero_lt_one, le_rfl, fun f ↦ ?_⟩
    rw [Subsingleton.elim f 0]
    simp

private lemma isContinuousLGFrame_postcomp_isUnit_of_isometry
    {μ : Measure A} {L T : H →L[𝕜] H} {χ : ∀ ς : A, H →L[𝕜] K ς}
    (ι : ∀ ς : A, K ς →L[𝕜] H)
    (hι_norm : ∀ ς (v : K ς), ‖ι ς v‖ = ‖v‖)
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun ς ↦ ι ς (χ ς f)) μ)
    (hχ : IsContinuousLGFrame μ L χ) (hT : IsUnit T) :
    IsContinuousLGFrame μ L (fun ς ↦ T.comp ((ι ς).comp (χ ς))) := by
  by_cases hH : Nontrivial H
  · obtain ⟨a, b, hab⟩ := hχ
    obtain ⟨c, hc_pos, hc_lo⟩ := exists_lower_bound_of_isUnit hT
    have hint : ∀ f : H, Integrable (fun ς ↦ ‖(T.comp ((ι ς).comp (χ ς))) f‖ ^ 2) μ := fun f ↦ by
      have hm_T : AEStronglyMeasurable (fun ς ↦ T (ι ς (χ ς f))) μ :=
        T.continuous.comp_aestronglyMeasurable (hmeas f)
      refine ((hab.integrable f).const_mul (‖T‖ ^ 2)).mono' (hm_T.norm.pow 2)
        (Eventually.of_forall fun ς ↦ ?_)
      dsimp only [ContinuousLinearMap.comp_apply]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hle := T.le_opNorm (ι ς (χ ς f))
      rw [hι_norm] at hle
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2
    let b' : ℝ := max (b * ‖T‖ ^ 2) (c ^ 2 * a)
    refine ⟨c ^ 2 * a, b', mul_pos (sq_pos_of_pos hc_pos) hab.lower_pos, le_max_right _ _,
      fun f ↦ ⟨hint f, ?_, ?_⟩⟩
    · have hlow_pt : ∀ ς : A, c ^ 2 * ‖χ ς f‖ ^ 2 ≤ ‖(T.comp ((ι ς).comp (χ ς))) f‖ ^ 2 :=
          fun ς ↦ by
        have hv_le : c * ‖χ ς f‖ ≤ ‖T (ι ς (χ ς f))‖ := by
          simpa only [hι_norm] using hc_lo (ι ς (χ ς f))
        simpa only [ContinuousLinearMap.comp_apply, mul_pow] using
          pow_le_pow_left₀ (by positivity) hv_le 2
      have hint_lo : c ^ 2 * (∫ ς, ‖χ ς f‖ ^ 2 ∂μ) ≤
          ∫ ς, ‖(T.comp ((ι ς).comp (χ ς))) f‖ ^ 2 ∂μ := by
        rw [← integral_const_mul]
        exact integral_mono_ae ((hab.integrable f).const_mul (c ^ 2)) (hint f)
          (Eventually.of_forall hlow_pt)
      calc c ^ 2 * a * ‖L.adjoint f‖ ^ 2
          = c ^ 2 * (a * ‖L.adjoint f‖ ^ 2) := by ring
        _ ≤ c ^ 2 * ∫ ς, ‖χ ς f‖ ^ 2 ∂μ :=
            mul_le_mul_of_nonneg_left (hab.lower_le f) (sq_nonneg c)
        _ ≤ ∫ ς, ‖(T.comp ((ι ς).comp (χ ς))) f‖ ^ 2 ∂μ := hint_lo
    · have hhi_pt : ∀ ς : A,
          ‖(T.comp ((ι ς).comp (χ ς))) f‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖χ ς f‖ ^ 2 := fun ς ↦ by
        have hle := T.le_opNorm (ι ς (χ ς f))
        rw [hι_norm] at hle
        simpa only [ContinuousLinearMap.comp_apply, mul_pow] using
          pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hint_hi : (∫ ς, ‖(T.comp ((ι ς).comp (χ ς))) f‖ ^ 2 ∂μ) ≤
          ‖T‖ ^ 2 * ∫ ς, ‖χ ς f‖ ^ 2 ∂μ := by
        rw [← integral_const_mul]
        exact integral_mono_ae (hint f) ((hab.integrable f).const_mul _)
          (Eventually.of_forall hhi_pt)
      calc (∫ ς, ‖(T.comp ((ι ς).comp (χ ς))) f‖ ^ 2 ∂μ)
          ≤ ‖T‖ ^ 2 * (b * ‖f‖ ^ 2) :=
            hint_hi.trans (mul_le_mul_of_nonneg_left (hab.le_upper f) (sq_nonneg _))
        _ = (b * ‖T‖ ^ 2) * ‖f‖ ^ 2 := by ring
        _ ≤ b' * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · rw [not_nontrivial_iff_subsingleton] at hH
    refine ⟨1, 1, zero_lt_one, le_rfl, fun f ↦ ?_⟩
    rw [Subsingleton.elim f 0]
    simp

/-- **Corollary 2.13(2)** (subspace fiber formulation): Let `H_sub : A → Submodule 𝕜 H` be a family
of subspaces `H_ς ⊆ H`, let `χ : ∀ ς : A, H →L[𝕜] H_sub ς` be a continuous `L`-$g$-frame on a
separable Hilbert space `H` whose ambient inclusion `ς ↦ (H_sub ς).subtypeL (χ ς f)` is
`μ`-a.e. strongly measurable, and let `T : H →L[𝕜] H` be invertible (`IsUnit T`). Then
`ς ↦ T.comp ((H_sub ς).subtypeL.comp (χ ς))` is a continuous `L`-$g$-frame into `H`. -/
theorem isContinuousLGFrame_postcomp_isUnit_subspace
    {H_sub : A → Submodule 𝕜 H} {μ : Measure A} {L T : H →L[𝕜] H}
    {χ : ∀ ς : A, H →L[𝕜] H_sub ς}
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun ς ↦ (H_sub ς).subtypeL (χ ς f)) μ)
    (hχ : IsContinuousLGFrame μ L χ) (hT : IsUnit T) :
    IsContinuousLGFrame μ L (fun ς ↦ T.comp ((H_sub ς).subtypeL.comp (χ ς))) :=
  isContinuousLGFrame_postcomp_isUnit_of_isometry (fun ς ↦ (H_sub ς).subtypeL) (fun _ _ ↦ rfl)
    hmeas hχ hT

/-- **Corollary 2.13(2)** (constant-fiber `H` specialization): On a separable Hilbert space `H`
with constant measurable fiber sequence `d`, if `χ : A → H →L[𝕜] H` is `(d, μ)`-weakly measurable
and a continuous `L`-$g$-frame and `T : H →L[𝕜] H` is invertible (`IsUnit T`), then
`ς ↦ T.comp (χ ς)` is a continuous `L`-$g$-frame. -/
theorem isContinuousLGFrame_postcomp_isUnit {d : ℕ → H}
    (hd : IsMeasurableFiberSeq 𝕜 (fun n (_ : A) ↦ d n))
    {μ : Measure A} {L T : H →L[𝕜] H} {χ : A → H →L[𝕜] H}
    (hχ_m : IsMeasurableGFamily (fun n (_ : A) ↦ d n) μ χ)
    (hχ : IsContinuousLGFrame μ L χ) (hT : IsUnit T) :
    IsContinuousLGFrame μ L (fun ς ↦ T.comp (χ ς)) := by
  have hmeas : ∀ f : H, AEStronglyMeasurable (fun ς ↦ ContinuousLinearMap.id 𝕜 H (χ ς f)) μ :=
    fun f ↦ (isAEMeasurableFiberSection_const_iff hd).mp (hχ_m f)
  simpa only [ContinuousLinearMap.id_comp] using
    isContinuousLGFrame_postcomp_isUnit_of_isometry (fun _ ↦ ContinuousLinearMap.id 𝕜 H)
      (fun _ _ ↦ rfl) hmeas hχ hT

end OperatorPerturbations

/-! ### Proposition 2.14 and Corollary 2.15: Subset erasure -/

section SubsetErasure

variable {𝕜 H A : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [MeasurableSpace A] {K : A → Type*} [∀ ς, NormedAddCommGroup (K ς)]
  [∀ ς, InnerProductSpace 𝕜 (K ς)]

/-- **Proposition 2.14** (restricted-measure formulation): Let `(χ, ξ)` be `(a, b)`-woven
continuous `L`-$g$-frames on `(A, μ)` and let `J ⊆ A` be measurable. If
`∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ ≤ c * ‖L.adjoint f‖ ^ 2` for all `f : H` with `0 < c < a`, then
`(χ, ξ)` are `(a - c, b)`-woven continuous `L`-$g$-frames on `(A, μ.restrict Jᶜ)`. -/
theorem isWovenContinuousLGFrameWithBounds_restrict_compl {μ : Measure A}
    {L : H →L[𝕜] H} {χ ξ : ∀ ς : A, H →L[𝕜] K ς} {J : Set A} (hJ : MeasurableSet J)
    {a b c : ℝ} (hwoven : IsWovenContinuousLGFrameWithBounds μ L χ ξ a b)
    (hc0 : 0 < c) (hca : c < a)
    (herase : ∀ f : H, (∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) ≤ c * ‖L.adjoint f‖ ^ 2) :
    IsWovenContinuousLGFrameWithBounds (μ.restrict Jᶜ) L χ ξ (a - c) b := by
  obtain ⟨hχ_lg, hξ_lg, _, hab, hweave⟩ := hwoven
  have hac_pos : 0 < a - c := sub_pos.mpr hca
  have hac_le : a - c ≤ b := by linarith
  have hχ_int : ∀ f : H, Integrable (fun ς ↦ ‖χ ς f‖ ^ 2) (μ.restrict Jᶜ) := fun f ↦
    (hχ_lg.isContinuousGBessel.integrable f).integrableOn
  have hξ_int : ∀ f : H, Integrable (fun ς ↦ ‖ξ ς f‖ ^ 2) (μ.restrict Jᶜ) := fun f ↦
    (hξ_lg.isContinuousGBessel.integrable f).integrableOn
  refine IsWovenContinuousLGFrameWithBounds.of_universal_bounds hχ_int hξ_int hac_pos hac_le
    fun E hE f ↦ ?_
  rw [Measure.restrict_restrict hE, Measure.restrict_restrict hE.compl]
  set E₀ : Set A := E ∩ Jᶜ
  have hE₀ : MeasurableSet E₀ := hE.inter hJ.compl
  have hdisj : Disjoint E₀ J := disjoint_left.mpr fun x hxE₀ hxJ ↦ hxE₀.2 hxJ
  have hcompl_eq : Eᶜ ∩ Jᶜ = (E₀ ∪ J)ᶜ := by
    ext x
    simp only [E₀, mem_inter_iff, mem_compl_iff, mem_union]
    tauto
  rw [hcompl_eq]
  have hunion_int : (∫ ς in E₀ ∪ J, ‖χ ς f‖ ^ 2 ∂μ) =
      (∫ ς in E₀, ‖χ ς f‖ ^ 2 ∂μ) + ∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ :=
    setIntegral_union hdisj hJ
      (hχ_lg.isContinuousGBessel.integrable f).integrableOn
      (hχ_lg.isContinuousGBessel.integrable f).integrableOn
  obtain ⟨hlo, hhi⟩ := hweave (hE₀.union hJ) f
  have hJ_nn : 0 ≤ ∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have her := herase f
  refine ⟨?_, ?_⟩
  · rw [sub_mul]
    linarith
  · linarith

/-- **Proposition 2.14** (subtype `↥Jᶜ` formulation): Under the same hypotheses, restricting the
index domain to the measurable subtype `↥Jᶜ` equipped with `Measure.comap Subtype.val μ` yields
`(a - c, b)`-woven continuous `L`-$g$-frames `ς ↦ χ ς` and `ς ↦ ξ ς` over `↥Jᶜ`. -/
theorem isWovenContinuousLGFrameWithBounds_subtype_compl {μ : Measure A}
    {L : H →L[𝕜] H} {χ ξ : ∀ ς : A, H →L[𝕜] K ς} {J : Set A} (hJ : MeasurableSet J)
    {a b c : ℝ} (hwoven : IsWovenContinuousLGFrameWithBounds μ L χ ξ a b)
    (hc0 : 0 < c) (hca : c < a)
    (herase : ∀ f : H, (∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) ≤ c * ‖L.adjoint f‖ ^ 2) :
    IsWovenContinuousLGFrameWithBounds (Measure.comap Subtype.val μ) L
      (fun ς : ↥Jᶜ ↦ χ ς.1) (fun ς : ↥Jᶜ ↦ ξ ς.1) (a - c) b := by
  have hres := isWovenContinuousLGFrameWithBounds_restrict_compl hJ hwoven hc0 hca herase
  obtain ⟨hχ_lg, hξ_lg, hac_pos, hac_le, hweave⟩ := hres
  have hJc : MeasurableSet Jᶜ := hJ.compl
  have hemb : MeasurableEmbedding (Subtype.val : ↥Jᶜ → A) := MeasurableEmbedding.subtype_coe hJc
  have hχ_int : ∀ f : H, Integrable (fun ς : ↥Jᶜ ↦ ‖χ ς.1 f‖ ^ 2)
      (Measure.comap Subtype.val μ) := fun f ↦
    (integrableOn_iff_comap_subtypeVal hJc).mp (hχ_lg.isContinuousGBessel.integrable f)
  have hξ_int : ∀ f : H, Integrable (fun ς : ↥Jᶜ ↦ ‖ξ ς.1 f‖ ^ 2)
      (Measure.comap Subtype.val μ) := fun f ↦
    (integrableOn_iff_comap_subtypeVal hJc).mp (hξ_lg.isContinuousGBessel.integrable f)
  refine IsWovenContinuousLGFrameWithBounds.of_universal_bounds hχ_int hξ_int hac_pos hac_le
    fun E hE f ↦ ?_
  have himg_E : MeasurableSet ((Subtype.val : ↥Jᶜ → A) '' E) :=
    hemb.measurableSet_image.mpr hE
  have h_eq1 : (∫ ς in E, ‖χ ς.1 f‖ ^ 2 ∂Measure.comap Subtype.val μ) =
      ∫ x in (Subtype.val '' E), ‖χ x f‖ ^ 2 ∂(μ.restrict Jᶜ) := by
    have hsub : (Subtype.val : ↥Jᶜ → A) '' E ⊆ Jᶜ := by
      rintro _ ⟨y, _, rfl⟩; exact y.2
    rw [hemb.restrict_comap μ E, integral_subtype_comap hJc (fun x ↦ ‖χ x f‖ ^ 2),
      Measure.restrict_restrict hJc, Measure.restrict_restrict himg_E,
      inter_eq_self_of_subset_right hsub, inter_eq_self_of_subset_left hsub]
  have h_eq2 : (∫ ς in Eᶜ, ‖ξ ς.1 f‖ ^ 2 ∂Measure.comap Subtype.val μ) =
      ∫ x in ((Subtype.val '' E)ᶜ), ‖ξ x f‖ ^ 2 ∂(μ.restrict Jᶜ) := by
    have himg_compl : (Subtype.val : ↥Jᶜ → A) '' Eᶜ = ((Subtype.val '' E)ᶜ) ∩ Jᶜ := by
      ext x
      constructor
      · rintro ⟨⟨y, hyJc⟩, hyEc, rfl⟩
        refine ⟨?_, hyJc⟩
        rintro ⟨⟨z, hzJc⟩, hzE, hzx⟩
        cases hzx
        exact hyEc hzE
      · rintro ⟨hxnot, hxJc⟩
        refine ⟨⟨x, hxJc⟩, fun hmem ↦ hxnot ⟨⟨x, hxJc⟩, hmem, rfl⟩, rfl⟩
    have hinter_eq : Jᶜ ∩ (((Subtype.val : ↥Jᶜ → A) '' E)ᶜ ∩ Jᶜ) =
        ((Subtype.val : ↥Jᶜ → A) '' E)ᶜ ∩ Jᶜ := by
      ext x; simp only [mem_inter_iff]; tauto
    rw [hemb.restrict_comap μ Eᶜ, integral_subtype_comap hJc (fun x ↦ ‖ξ x f‖ ^ 2),
      Measure.restrict_restrict hJc, himg_compl, hinter_eq,
      ← Measure.restrict_restrict himg_E.compl]
  rw [h_eq1, h_eq2]
  exact hweave himg_E f

/-- **Corollary 2.15** (restricted-measure formulation): If `χ` is a continuous
`(a, b)`-`L`-$g$-frame and `∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ ≤ c * ‖L.adjoint f‖ ^ 2` for some measurable
`J ⊆ A` and `0 < c < a`, then `χ` is a continuous `(a - c, b)`-`L`-$g$-frame on
`(A, μ.restrict Jᶜ)`. -/
theorem isContinuousLGFrameWithBounds_restrict_compl {μ : Measure A}
    {L : H →L[𝕜] H} {χ : ∀ ς : A, H →L[𝕜] K ς} {J : Set A} (hJ : MeasurableSet J)
    {a b c : ℝ} (hχ : IsContinuousLGFrameWithBounds μ L χ a b)
    (hc0 : 0 < c) (hca : c < a)
    (herase : ∀ f : H, (∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) ≤ c * ‖L.adjoint f‖ ^ 2) :
    IsContinuousLGFrameWithBounds (μ.restrict Jᶜ) L χ (a - c) b := by
  rw [← isWovenContinuousLGFrameWithBounds_self_iff] at hχ ⊢
  exact isWovenContinuousLGFrameWithBounds_restrict_compl hJ hχ hc0 hca herase

/-- **Corollary 2.15** (subtype `↥Jᶜ` formulation): Under the same hypotheses, `ς ↦ χ ς.1` is a
continuous `(a - c, b)`-`L`-$g$-frame on `(↥Jᶜ, Measure.comap Subtype.val μ)`. -/
theorem isContinuousLGFrameWithBounds_subtype_compl {μ : Measure A}
    {L : H →L[𝕜] H} {χ : ∀ ς : A, H →L[𝕜] K ς} {J : Set A} (hJ : MeasurableSet J)
    {a b c : ℝ} (hχ : IsContinuousLGFrameWithBounds μ L χ a b)
    (hc0 : 0 < c) (hca : c < a)
    (herase : ∀ f : H, (∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) ≤ c * ‖L.adjoint f‖ ^ 2) :
    IsContinuousLGFrameWithBounds (Measure.comap Subtype.val μ) L
      (fun ς : ↥Jᶜ ↦ χ ς.1) (a - c) b := by
  rw [← isWovenContinuousLGFrameWithBounds_self_iff] at hχ ⊢
  exact isWovenContinuousLGFrameWithBounds_subtype_compl hJ hχ hc0 hca herase

end SubsetErasure

/-! ### Definition 2.16, Theorem 2.17, and Corollary 2.18: Pointwise norm perturbations -/

section PointwisePerturbation

variable {𝕜 H A : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [MeasurableSpace A] {K : A → Type*} [∀ ς, NormedAddCommGroup (K ς)]
  [∀ ς, InnerProductSpace 𝕜 (K ς)]

/-- **Definition 2.16**: Given `0 ≤ α₁ < 1` and `0 ≤ α₂ < 1`, an operator family `ξ` is an
**`(α₁, α₂)`-perturbation** of `χ` if
`‖χ ς f - ξ ς f‖ ≤ α₁ * ‖χ ς f‖ + α₂ * ‖ξ ς f‖` for every `ς : A` and `f : H`. -/
def IsPerturbationContinuousGFamily (χ ξ : ∀ ς : A, H →L[𝕜] K ς) (α₁ α₂ : ℝ) : Prop :=
  0 ≤ α₁ ∧ α₁ < 1 ∧ 0 ≤ α₂ ∧ α₂ < 1 ∧
    ∀ (ς : A) (f : H), ‖χ ς f - ξ ς f‖ ≤ α₁ * ‖χ ς f‖ + α₂ * ‖ξ ς f‖

omit [CompleteSpace H] [MeasurableSpace A] in
/-- Definitional equation for `Papers.arxiv_2401_00969.IsPerturbationContinuousGFamily`. -/
theorem isPerturbationContinuousGFamily_def (χ ξ : ∀ ς : A, H →L[𝕜] K ς) (α₁ α₂ : ℝ) :
    IsPerturbationContinuousGFamily χ ξ α₁ α₂ =
      (0 ≤ α₁ ∧ α₁ < 1 ∧ 0 ≤ α₂ ∧ α₂ < 1 ∧
        ∀ (ς : A) (f : H), ‖χ ς f - ξ ς f‖ ≤ α₁ * ‖χ ς f‖ + α₂ * ‖ξ ς f‖) := rfl

omit [CompleteSpace H] [MeasurableSpace A] in
/-- Characterization of `Papers.arxiv_2401_00969.IsPerturbationContinuousGFamily`. -/
@[simp, grind =]
theorem isPerturbationContinuousGFamily_iff {χ ξ : ∀ ς : A, H →L[𝕜] K ς} {α₁ α₂ : ℝ} :
    IsPerturbationContinuousGFamily χ ξ α₁ α₂ ↔
      0 ≤ α₁ ∧ α₁ < 1 ∧ 0 ≤ α₂ ∧ α₂ < 1 ∧
        ∀ (ς : A) (f : H), ‖χ ς f - ξ ς f‖ ≤ α₁ * ‖χ ς f‖ + α₂ * ‖ξ ς f‖ := Iff.rfl

omit [CompleteSpace H] [MeasurableSpace A] in
/-- Two-sided fiberwise norm comparison derived from an `(α₁, α₂)`-perturbation. -/
theorem IsPerturbationContinuousGFamily.norm_bounds {χ χ' : ∀ ς : A, H →L[𝕜] K ς}
    {α₁ α₂ : ℝ} (hp : IsPerturbationContinuousGFamily χ χ' α₁ α₂) (ς : A) (f : H) :
    (1 - α₁) / (1 + α₂) * ‖χ ς f‖ ≤ ‖χ' ς f‖ ∧
      ‖χ' ς f‖ ≤ (1 + α₁) / (1 - α₂) * ‖χ ς f‖ := by
  obtain ⟨hα₁0, _, hα₂0, hα₂1, hpert⟩ := hp
  have hd1 : 0 < 1 + α₂ := by linarith
  have hd2 : 0 < 1 - α₂ := by linarith
  have h1 : ‖χ ς f‖ - ‖χ' ς f‖ ≤ α₁ * ‖χ ς f‖ + α₂ * ‖χ' ς f‖ :=
    (norm_sub_norm_le (χ ς f) (χ' ς f)).trans (hpert ς f)
  have h2 : ‖χ' ς f‖ - ‖χ ς f‖ ≤ α₁ * ‖χ ς f‖ + α₂ * ‖χ' ς f‖ := by
    have hr := norm_sub_norm_le (χ' ς f) (χ ς f)
    rw [norm_sub_rev] at hr
    exact hr.trans (hpert ς f)
  refine ⟨?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ hd1]
    linarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ hd2]
    linarith

private lemma isWovenContinuousLGFrameWithBounds_of_fiber_norm_bounds
    {e : ℕ → ∀ ς : A, K ς} (he : IsMeasurableFiberSeq 𝕜 e)
    {μ : Measure A} {L : H →L[𝕜] H} {χ ξ χ' ξ' : ∀ ς : A, H →L[𝕜] K ς}
    {a b l₁ u₁ l₂ u₂ : ℝ}
    (hwoven : IsWovenContinuousLGFrameWithBounds μ L χ ξ a b)
    (hχ'_m : IsMeasurableGFamily e μ χ') (hξ'_m : IsMeasurableGFamily e μ ξ')
    (hl₁_pos : 0 < l₁) (hl₂_pos : 0 < l₂) (hl₁_le_u₁ : l₁ ≤ u₁)
    (hχ_bds : ∀ (ς : A) (f : H), l₁ * ‖χ ς f‖ ≤ ‖χ' ς f‖ ∧ ‖χ' ς f‖ ≤ u₁ * ‖χ ς f‖)
    (hξ_bds : ∀ (ς : A) (f : H), l₂ * ‖ξ ς f‖ ≤ ‖ξ' ς f‖ ∧ ‖ξ' ς f‖ ≤ u₂ * ‖ξ ς f‖) :
    IsWovenContinuousLGFrameWithBounds μ L χ' ξ'
      (min (l₁ ^ 2) (l₂ ^ 2) * a) (max (u₁ ^ 2) (u₂ ^ 2) * b) := by
  obtain ⟨hχ_lg, hξ_lg, ha, hab, hweave⟩ := hwoven
  have hχ'_int : ∀ f : H, Integrable (fun ς ↦ ‖χ' ς f‖ ^ 2) μ := fun f ↦ by
    refine ((hχ_lg.isContinuousGBessel.integrable f).const_mul (u₁ ^ 2)).mono'
      (he.aestronglyMeasurable_norm_sq (hχ'_m f)) (Eventually.of_forall fun ς ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hχ_bds ς f).2 2
  have hξ'_int : ∀ f : H, Integrable (fun ς ↦ ‖ξ' ς f‖ ^ 2) μ := fun f ↦ by
    refine ((hξ_lg.isContinuousGBessel.integrable f).const_mul (u₂ ^ 2)).mono'
      (he.aestronglyMeasurable_norm_sq (hξ'_m f)) (Eventually.of_forall fun ς ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hξ_bds ς f).2 2
  let c_lo : ℝ := min (l₁ ^ 2) (l₂ ^ 2)
  let c_hi : ℝ := max (u₁ ^ 2) (u₂ ^ 2)
  have hlo_pos : 0 < c_lo * a :=
    mul_pos (lt_min (sq_pos_of_pos hl₁_pos) (sq_pos_of_pos hl₂_pos)) ha
  have hlo_le_hi : c_lo * a ≤ c_hi * b := by
    have hc_le : c_lo ≤ c_hi :=
      (min_le_left _ _).trans ((pow_le_pow_left₀ hl₁_pos.le hl₁_le_u₁ 2).trans (le_max_left _ _))
    exact mul_le_mul hc_le hab ha.le (le_trans (sq_nonneg u₁) (le_max_left _ _))
  refine IsWovenContinuousLGFrameWithBounds.of_universal_bounds hχ'_int hξ'_int hlo_pos hlo_le_hi
    fun J hJ f ↦ ?_
  have hJ_lo : c_lo * (∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) ≤ ∫ ς in J, ‖χ' ς f‖ ^ 2 ∂μ := by
    calc c_lo * (∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ)
        ≤ l₁ ^ 2 * (∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (integral_nonneg fun _ ↦ sq_nonneg _)
      _ = ∫ ς in J, l₁ ^ 2 * ‖χ ς f‖ ^ 2 ∂μ := (integral_const_mul _ _).symm
      _ ≤ ∫ ς in J, ‖χ' ς f‖ ^ 2 ∂μ :=
          integral_mono_ae ((hχ_lg.isContinuousGBessel.integrable f).integrableOn.const_mul _)
            (hχ'_int f).integrableOn (Eventually.of_forall fun ς ↦ by
              simpa only [mul_pow] using
                pow_le_pow_left₀ (by positivity) (hχ_bds ς f).1 2)
  have hJc_lo : c_lo * (∫ ς in Jᶜ, ‖ξ ς f‖ ^ 2 ∂μ) ≤ ∫ ς in Jᶜ, ‖ξ' ς f‖ ^ 2 ∂μ := by
    calc c_lo * (∫ ς in Jᶜ, ‖ξ ς f‖ ^ 2 ∂μ)
        ≤ l₂ ^ 2 * (∫ ς in Jᶜ, ‖ξ ς f‖ ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (integral_nonneg fun _ ↦ sq_nonneg _)
      _ = ∫ ς in Jᶜ, l₂ ^ 2 * ‖ξ ς f‖ ^ 2 ∂μ := (integral_const_mul _ _).symm
      _ ≤ ∫ ς in Jᶜ, ‖ξ' ς f‖ ^ 2 ∂μ :=
          integral_mono_ae ((hξ_lg.isContinuousGBessel.integrable f).integrableOn.const_mul _)
            (hξ'_int f).integrableOn (Eventually.of_forall fun ς ↦ by
              simpa only [mul_pow] using
                pow_le_pow_left₀ (by positivity) (hξ_bds ς f).1 2)
  have hJ_hi : (∫ ς in J, ‖χ' ς f‖ ^ 2 ∂μ) ≤ c_hi * ∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ := by
    calc (∫ ς in J, ‖χ' ς f‖ ^ 2 ∂μ)
        ≤ ∫ ς in J, u₁ ^ 2 * ‖χ ς f‖ ^ 2 ∂μ :=
          integral_mono_ae (hχ'_int f).integrableOn
            ((hχ_lg.isContinuousGBessel.integrable f).integrableOn.const_mul _)
            (Eventually.of_forall fun ς ↦ by
              simpa only [mul_pow] using
                pow_le_pow_left₀ (norm_nonneg _) (hχ_bds ς f).2 2)
      _ = u₁ ^ 2 * ∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ := integral_const_mul _ _
      _ ≤ c_hi * ∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hJc_hi : (∫ ς in Jᶜ, ‖ξ' ς f‖ ^ 2 ∂μ) ≤ c_hi * ∫ ς in Jᶜ, ‖ξ ς f‖ ^ 2 ∂μ := by
    calc (∫ ς in Jᶜ, ‖ξ' ς f‖ ^ 2 ∂μ)
        ≤ ∫ ς in Jᶜ, u₂ ^ 2 * ‖ξ ς f‖ ^ 2 ∂μ :=
          integral_mono_ae (hξ'_int f).integrableOn
            ((hξ_lg.isContinuousGBessel.integrable f).integrableOn.const_mul _)
            (Eventually.of_forall fun ς ↦ by
              simpa only [mul_pow] using
                pow_le_pow_left₀ (norm_nonneg _) (hξ_bds ς f).2 2)
      _ = u₂ ^ 2 * ∫ ς in Jᶜ, ‖ξ ς f‖ ^ 2 ∂μ := integral_const_mul _ _
      _ ≤ c_hi * ∫ ς in Jᶜ, ‖ξ ς f‖ ^ 2 ∂μ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (integral_nonneg fun _ ↦ sq_nonneg _)
  obtain ⟨hw_lo, hw_hi⟩ := hweave hJ f
  have hc_lo_nn : 0 ≤ c_lo := le_min (sq_nonneg _) (sq_nonneg _)
  have hc_hi_nn : 0 ≤ c_hi := le_trans (sq_nonneg u₁) (le_max_left _ _)
  refine ⟨?_, ?_⟩
  · calc c_lo * a * ‖L.adjoint f‖ ^ 2
        = c_lo * (a * ‖L.adjoint f‖ ^ 2) := by ring
      _ ≤ c_lo * ((∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) + (∫ ς in Jᶜ, ‖ξ ς f‖ ^ 2 ∂μ)) :=
          mul_le_mul_of_nonneg_left hw_lo hc_lo_nn
      _ = c_lo * (∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) + c_lo * (∫ ς in Jᶜ, ‖ξ ς f‖ ^ 2 ∂μ) := mul_add _ _ _
      _ ≤ (∫ ς in J, ‖χ' ς f‖ ^ 2 ∂μ) + (∫ ς in Jᶜ, ‖ξ' ς f‖ ^ 2 ∂μ) := add_le_add hJ_lo hJc_lo
  · calc (∫ ς in J, ‖χ' ς f‖ ^ 2 ∂μ) + (∫ ς in Jᶜ, ‖ξ' ς f‖ ^ 2 ∂μ)
        ≤ c_hi * ((∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) + (∫ ς in Jᶜ, ‖ξ ς f‖ ^ 2 ∂μ)) := by linarith
      _ ≤ c_hi * (b * ‖f‖ ^ 2) := mul_le_mul_of_nonneg_left hw_hi hc_hi_nn
      _ = c_hi * b * ‖f‖ ^ 2 := by ring

/-- **Theorem 2.17**: Let `(χ, ξ)` be `(a, b)`-woven continuous `L`-$g$-frames on `(A, μ)` and let
`χ', ξ'` be `(α₁, α₂)`- and `(β₁, β₂)`-perturbations of `χ` and `ξ` with `(e, μ)`-weak
measurability (ensuring `μ`-measurability of `‖χ' ς f‖ ^ 2` and `‖ξ' ς f‖ ^ 2`). Then `(χ', ξ')`
are woven continuous `L`-$g$-frames with universal bounds
`min (((1 - α₁) / (1 + α₂)) ^ 2) (((1 - β₁) / (1 + β₂)) ^ 2) * a` and
`max (((1 + α₁) / (1 - α₂)) ^ 2) (((1 + β₁) / (1 - β₂)) ^ 2) * b`. -/
theorem isWovenContinuousLGFrameWithBounds_of_perturbation
    {e : ℕ → ∀ ς : A, K ς} (he : IsMeasurableFiberSeq 𝕜 e)
    {μ : Measure A} {L : H →L[𝕜] H} {χ ξ χ' ξ' : ∀ ς : A, H →L[𝕜] K ς}
    {a b α₁ α₂ β₁ β₂ : ℝ}
    (hwoven : IsWovenContinuousLGFrameWithBounds μ L χ ξ a b)
    (hχ'_m : IsMeasurableGFamily e μ χ') (hξ'_m : IsMeasurableGFamily e μ ξ')
    (hp_χ : IsPerturbationContinuousGFamily χ χ' α₁ α₂)
    (hp_ξ : IsPerturbationContinuousGFamily ξ ξ' β₁ β₂) :
    IsWovenContinuousLGFrameWithBounds μ L χ' ξ'
      (min (((1 - α₁) / (1 + α₂)) ^ 2) (((1 - β₁) / (1 + β₂)) ^ 2) * a)
      (max (((1 + α₁) / (1 - α₂)) ^ 2) (((1 + β₁) / (1 - β₂)) ^ 2) * b) := by
  have hl₁_pos : 0 < (1 - α₁) / (1 + α₂) :=
    div_pos (by linarith [hp_χ.2.1]) (by linarith [hp_χ.2.2.1])
  have hl₂_pos : 0 < (1 - β₁) / (1 + β₂) :=
    div_pos (by linarith [hp_ξ.2.1]) (by linarith [hp_ξ.2.2.1])
  have hl₁_le_u₁ : (1 - α₁) / (1 + α₂) ≤ (1 + α₁) / (1 - α₂) := by
    have hd1 : 0 < 1 + α₂ := by linarith [hp_χ.2.2.1]
    have hd2 : 0 < 1 - α₂ := by linarith [hp_χ.2.2.2.1]
    rw [div_le_div_iff₀ hd1 hd2]
    nlinarith [hp_χ.1, hp_χ.2.1, hp_χ.2.2.1, hp_χ.2.2.2.1]
  exact isWovenContinuousLGFrameWithBounds_of_fiber_norm_bounds he hwoven hχ'_m hξ'_m
    hl₁_pos hl₂_pos hl₁_le_u₁ hp_χ.norm_bounds hp_ξ.norm_bounds

private lemma norm_bounds_of_sub_le_min {E : Type*} [SeminormedAddCommGroup E]
    {u v : E} {m : ℝ} (hm : 0 ≤ m) (h : ‖u - v‖ ≤ m * min ‖u‖ ‖v‖) :
    (1 / (1 + m)) * ‖u‖ ≤ ‖v‖ ∧ ‖v‖ ≤ (1 + m) * ‖u‖ := by
  have hm1 : 0 < 1 + m := by linarith
  have h1 : ‖u‖ - ‖v‖ ≤ m * ‖v‖ :=
    (norm_sub_norm_le u v).trans (h.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hm))
  have h2 : ‖v‖ - ‖u‖ ≤ m * ‖u‖ := by
    have hr := norm_sub_norm_le v u
    rw [norm_sub_rev] at hr
    exact hr.trans (h.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hm))
  refine ⟨?_, by linarith⟩
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hm1]
  linarith

/-- **Corollary 2.18**: If `(χ, ξ)` are `(a, b)`-woven continuous `L`-$g$-frames, `χ', ξ'` are
`(e, μ)`-weakly measurable, `0 ≤ m₁`, `0 ≤ m₂`, and for all `ς : A` and `f : H`,
`‖χ ς f - χ' ς f‖ ≤ m₁ * min ‖χ ς f‖ ‖χ' ς f‖` and
`‖ξ ς f - ξ' ς f‖ ≤ m₂ * min ‖ξ ς f‖ ‖ξ' ς f‖`, then `(χ', ξ')` are woven continuous `L`-$g$-frames
with universal bounds `min ((1 / (1 + m₁)) ^ 2) ((1 / (1 + m₂)) ^ 2) * a` and
`max ((1 + m₁) ^ 2) ((1 + m₂) ^ 2) * b`. -/
theorem isWovenContinuousLGFrameWithBounds_of_norm_sub_le_min
    {e : ℕ → ∀ ς : A, K ς} (he : IsMeasurableFiberSeq 𝕜 e)
    {μ : Measure A} {L : H →L[𝕜] H} {χ ξ χ' ξ' : ∀ ς : A, H →L[𝕜] K ς}
    {a b m₁ m₂ : ℝ}
    (hwoven : IsWovenContinuousLGFrameWithBounds μ L χ ξ a b)
    (hχ'_m : IsMeasurableGFamily e μ χ') (hξ'_m : IsMeasurableGFamily e μ ξ')
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (hb_χ : ∀ (ς : A) (f : H), ‖χ ς f - χ' ς f‖ ≤ m₁ * min ‖χ ς f‖ ‖χ' ς f‖)
    (hb_ξ : ∀ (ς : A) (f : H), ‖ξ ς f - ξ' ς f‖ ≤ m₂ * min ‖ξ ς f‖ ‖ξ' ς f‖) :
    IsWovenContinuousLGFrameWithBounds μ L χ' ξ'
      (min ((1 / (1 + m₁)) ^ 2) ((1 / (1 + m₂)) ^ 2) * a)
      (max ((1 + m₁) ^ 2) ((1 + m₂) ^ 2) * b) := by
  have hm1_pos : 0 < 1 + m₁ := by linarith
  have hm2_pos : 0 < 1 + m₂ := by linarith
  have hl₁_le_u₁ : 1 / (1 + m₁) ≤ 1 + m₁ := by
    rw [div_le_iff₀ hm1_pos]
    nlinarith
  exact isWovenContinuousLGFrameWithBounds_of_fiber_norm_bounds he hwoven hχ'_m hξ'_m
    (div_pos one_pos hm1_pos) (div_pos one_pos hm2_pos) hl₁_le_u₁
    (fun ς f ↦ norm_bounds_of_sub_le_min hm₁ (hb_χ ς f))
    (fun ς f ↦ norm_bounds_of_sub_le_min hm₂ (hb_ξ ς f))

end PointwisePerturbation

/-! ### Joint infinite-dimensional intended-domain non-vacuity witness -/

section NonVacuityWitness

private noncomputable def unitIntervalMeasure : Measure ℝ :=
  (MeasureTheory.volume : Measure ℝ).restrict (Icc 0 1)

private lemma unitIntervalMeasure_real_univ :
    unitIntervalMeasure.real univ = 1 := by
  rw [unitIntervalMeasure, measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private lemma unitIntervalMeasure_restrict_quarter_real_univ :
    (unitIntervalMeasure.restrict (Icc (0 : ℝ) (1 / 4))).real univ = 1 / 4 := by
  have hsub : Icc (0 : ℝ) (1 / 4) ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (by norm_num)
  rw [measureReal_def, Measure.restrict_apply_univ, unitIntervalMeasure,
    Measure.restrict_apply measurableSet_Icc, inter_eq_self_of_subset_left hsub, Real.volume_Icc]
  norm_num

private lemma ae_mem_Icc_unitIntervalMeasure (S : Set ℝ) :
    ∀ᵐ ς ∂(unitIntervalMeasure.restrict S), ς ∈ Icc (0 : ℝ) 1 :=
  (ae_restrict_mem measurableSet_Icc).filter_mono (ae_mono Measure.restrict_le_self)

private lemma aestronglyMeasurable_inv_one_add_Icc :
    AEStronglyMeasurable ((Icc (0 : ℝ) 1).indicator fun ς ↦ (1 + ς)⁻¹) unitIntervalMeasure := by
  have hc : ContinuousOn (fun ς : ℝ ↦ (1 + ς)⁻¹) (Icc 0 1) :=
    (continuousOn_const.add continuousOn_id).inv₀ fun x hx ↦ by
      dsimp only [Pi.add_apply, id_eq]
      linarith [hx.1]
  exact (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
    (hc.aestronglyMeasurable measurableSet_Icc)

private lemma aestronglyMeasurable_inv_two_sub_Icc :
    AEStronglyMeasurable ((Icc (0 : ℝ) 1).indicator fun ς ↦ (2 - ς)⁻¹) unitIntervalMeasure := by
  have hc : ContinuousOn (fun ς : ℝ ↦ (2 - ς)⁻¹) (Icc 0 1) :=
    (continuousOn_const.sub continuousOn_id).inv₀ fun x hx ↦ by
      dsimp only [Pi.sub_apply, id_eq]
      linarith [hx.2]
  exact (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
    (hc.aestronglyMeasurable measurableSet_Icc)

private lemma integral_two_thirds_one_add_unitIntervalMeasure :
    (∫ ς, (2 / 3 : ℝ) * (1 + ς) ∂unitIntervalMeasure) = 1 := by
  change (∫ ς in Icc (0 : ℝ) 1, (2 / 3 : ℝ) * (1 + ς)) = 1
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun x : ℝ ↦ x) volume 0 1 :=
    continuous_id.intervalIntegrable 0 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const, integral_id]
  norm_num

private noncomputable def witnessChi (ς : ℝ) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  (1 + ς) • (lpTailProj ℝ).adjoint

private noncomputable def witnessXi (ς : ℝ) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  (2 - ς) • (lpTailProj ℝ).adjoint

private noncomputable def witnessPhi (_ : ℝ) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  (2 / 3 : ℝ) • (lpTailProj ℝ).adjoint

private lemma witnessChi_ne_witnessXi : witnessChi ≠ witnessXi := by
  intro h
  have h0 := DFunLike.congr_fun (congr_fun h 0) (lp.single 2 1 (1 : ℝ))
  have hact : (lpTailProj ℝ).adjoint (lp.single 2 1 (1 : ℝ)) = lp.single 2 1 (1 : ℝ) := by
    rw [adjoint_lpTailProj]
    ext n
    cases n <;> simp [lpTailProj_def]
  simp only [witnessChi, witnessXi, smul_apply, hact, add_zero, sub_zero, one_smul] at h0
  have hnorm := congr_arg norm h0
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hnorm
  have hpos : 0 < ‖(lp.single 2 1 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)‖ := by
    refine norm_pos_iff.mpr fun hz ↦ ?_
    have hc := congr_arg (fun c : lp (fun _ : ℕ ↦ ℝ) 2 ↦ c 1) hz
    simp only [lp.single_apply_self, lp.coeFn_zero, Pi.zero_apply] at hc
    exact one_ne_zero hc
  linarith

private lemma isMeasurableGFamily_scalar_lpTailProj (φ : ℝ → ℝ) (hφ : Continuous φ) :
    IsMeasurableGFamily (fun (n : ℕ) (_ : ℝ) ↦ (lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2))
      unitIntervalMeasure (fun ς ↦ φ ς • (lpTailProj ℝ).adjoint) := fun f n ↦ by
  have hfun : (fun ς : ℝ ↦ ⟪lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1,
      (φ ς • (lpTailProj ℝ).adjoint) f⟫_ℝ) =
      fun ς ↦ φ ς * ⟪lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1, (lpTailProj ℝ).adjoint f⟫_ℝ := by
    ext ς; simp [inner_smul_right]
  rw [hfun]
  exact (hφ.mul continuous_const).aestronglyMeasurable

private lemma integrable_unitIntervalMeasure_const :
    Integrable (fun _ : ℝ ↦ (1 : ℝ)) unitIntervalMeasure :=
  integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

private lemma integrable_witnessChi_sq (f : lp (fun _ : ℕ ↦ ℝ) 2) :
    Integrable (fun ς ↦ ‖witnessChi ς f‖ ^ 2) unitIntervalMeasure := by
  have hw : Integrable (fun ς : ℝ ↦ (1 + ς) ^ 2) unitIntervalMeasure :=
    ((continuous_const.add continuous_id).pow 2).continuousOn.integrableOn_Icc
  have heq : (fun ς : ℝ ↦ ‖witnessChi ς f‖ ^ 2) =
      fun ς ↦ (1 + ς) ^ 2 * ‖(lpTailProj ℝ).adjoint f‖ ^ 2 := by
    ext ς; rw [witnessChi, smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [heq]; exact hw.mul_const _

private lemma integrable_witnessXi_sq (f : lp (fun _ : ℕ ↦ ℝ) 2) :
    Integrable (fun ς ↦ ‖witnessXi ς f‖ ^ 2) unitIntervalMeasure := by
  have hw : Integrable (fun ς : ℝ ↦ (2 - ς) ^ 2) unitIntervalMeasure :=
    ((continuous_const.sub continuous_id).pow 2).continuousOn.integrableOn_Icc
  have heq : (fun ς : ℝ ↦ ‖witnessXi ς f‖ ^ 2) =
      fun ς ↦ (2 - ς) ^ 2 * ‖(lpTailProj ℝ).adjoint f‖ ^ 2 := by
    ext ς; rw [witnessXi, smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [heq]; exact hw.mul_const _

private lemma isContinuousGBesselWithBound_witnessPhi :
    IsContinuousGBesselWithBound unitIntervalMeasure witnessPhi 1 := by
  refine ⟨zero_le_one, fun f ↦ ?_⟩
  have heq : (fun ς : ℝ ↦ ‖witnessPhi ς f‖ ^ 2) =
      fun _ ↦ (4 / 9 : ℝ) * (1 * ‖(lpTailProj ℝ).adjoint f‖ ^ 2) := by
    ext ς
    simp only [witnessPhi, smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  rw [heq]
  refine ⟨(integrable_unitIntervalMeasure_const.mul_const _).const_mul _, ?_⟩
  rw [integral_const_mul, integral_const, smul_eq_mul, unitIntervalMeasure_real_univ, one_mul,
    one_mul, adjoint_lpTailProj]
  calc (4 / 9 : ℝ) * ‖lpTailProj ℝ f‖ ^ 2 ≤ 1 * ‖lpTailProj ℝ f‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    _ ≤ 1 * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_lpTailProj_apply_le f) 2) zero_le_one

private lemma isWovenContinuousLGFrameWithBounds_witness :
    IsWovenContinuousLGFrameWithBounds unitIntervalMeasure (lpTailProj ℝ)
      witnessChi witnessXi 1 4 := by
  refine IsWovenContinuousLGFrameWithBounds.of_universal_bounds
    integrable_witnessChi_sq integrable_witnessXi_sq zero_lt_one (by norm_num) fun K_set hK f ↦ ?_
  have hint1 := integrable_unitIntervalMeasure_const.mul_const (‖(lpTailProj ℝ).adjoint f‖ ^ 2)
  have hlo_K : (∫ ς in K_set, (1 : ℝ) * ‖(lpTailProj ℝ).adjoint f‖ ^ 2 ∂unitIntervalMeasure) ≤
      ∫ ς in K_set, ‖witnessChi ς f‖ ^ 2 ∂unitIntervalMeasure := by
    refine integral_mono_ae hint1.integrableOn (integrable_witnessChi_sq f).integrableOn ?_
    filter_upwards [ae_mem_Icc_unitIntervalMeasure K_set] with ς hς
    rw [witnessChi, smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [hς.1, hς.2]
  have hlo_Kc : (∫ ς in K_setᶜ, (1 : ℝ) * ‖(lpTailProj ℝ).adjoint f‖ ^ 2 ∂unitIntervalMeasure) ≤
      ∫ ς in K_setᶜ, ‖witnessXi ς f‖ ^ 2 ∂unitIntervalMeasure := by
    refine integral_mono_ae hint1.integrableOn (integrable_witnessXi_sq f).integrableOn ?_
    filter_upwards [ae_mem_Icc_unitIntervalMeasure K_setᶜ] with ς hς
    rw [witnessXi, smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [hς.1, hς.2]
  have hhi_K : (∫ ς in K_set, ‖witnessChi ς f‖ ^ 2 ∂unitIntervalMeasure) ≤
      ∫ ς in K_set, (4 : ℝ) * (1 * ‖(lpTailProj ℝ).adjoint f‖ ^ 2) ∂unitIntervalMeasure := by
    refine integral_mono_ae (integrable_witnessChi_sq f).integrableOn
      (hint1.const_mul 4).integrableOn ?_
    filter_upwards [ae_mem_Icc_unitIntervalMeasure K_set] with ς hς
    rw [witnessChi, smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, one_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hle2 : 1 + ς ≤ 2 := by linarith [hς.2]
    have h0 : 0 ≤ 1 + ς := by linarith [hς.1]
    calc (1 + ς) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ h0 hle2 2
      _ = 4 := by norm_num
  have hhi_Kc : (∫ ς in K_setᶜ, ‖witnessXi ς f‖ ^ 2 ∂unitIntervalMeasure) ≤
      ∫ ς in K_setᶜ, (4 : ℝ) * (1 * ‖(lpTailProj ℝ).adjoint f‖ ^ 2) ∂unitIntervalMeasure := by
    refine integral_mono_ae (integrable_witnessXi_sq f).integrableOn
      (hint1.const_mul 4).integrableOn ?_
    filter_upwards [ae_mem_Icc_unitIntervalMeasure K_setᶜ] with ς hς
    rw [witnessXi, smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, one_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hle2 : 2 - ς ≤ 2 := by linarith [hς.1]
    have h0 : 0 ≤ 2 - ς := by linarith [hς.2]
    calc (2 - ς) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ h0 hle2 2
      _ = 4 := by norm_num
  have hsum1 :
      (∫ ς in K_set, (1 : ℝ) * ‖(lpTailProj ℝ).adjoint f‖ ^ 2 ∂unitIntervalMeasure) +
        (∫ ς in K_setᶜ, (1 : ℝ) * ‖(lpTailProj ℝ).adjoint f‖ ^ 2 ∂unitIntervalMeasure) =
        1 * ‖(lpTailProj ℝ).adjoint f‖ ^ 2 := by
    rw [integral_add_compl hK hint1, integral_const, smul_eq_mul, unitIntervalMeasure_real_univ,
      one_mul]
  have hsum4 :
      (∫ ς in K_set, (4 : ℝ) * (1 * ‖(lpTailProj ℝ).adjoint f‖ ^ 2) ∂unitIntervalMeasure) +
        (∫ ς in K_setᶜ, (4 : ℝ) * (1 * ‖(lpTailProj ℝ).adjoint f‖ ^ 2) ∂unitIntervalMeasure) ≤
        4 * ‖f‖ ^ 2 := by
    rw [integral_add_compl hK (hint1.const_mul 4), integral_const_mul, integral_const, smul_eq_mul,
      unitIntervalMeasure_real_univ, one_mul, one_mul, adjoint_lpTailProj]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_lpTailProj_apply_le f) 2) (by positivity)
  exact ⟨by linarith, by linarith⟩

private lemma isSquareIntegrable_inv_weight_lpTailProj
    (he : IsMeasurableFiberSeq ℝ
      (fun (n : ℕ) (_ : ℝ) ↦ (lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)))
    (φ : ℝ → ℝ) (hφ_m : AEStronglyMeasurable φ unitIntervalMeasure)
    (hφ_le : ∀ ς : ℝ, |φ ς| ≤ 1) (f : lp (fun _ : ℕ ↦ ℝ) 2) :
    IsSquareIntegrableFiberSection (𝕜 := ℝ)
      (fun (n : ℕ) (_ : ℝ) ↦ (lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2))
      unitIntervalMeasure (fun ς ↦ φ ς • lpTailProj ℝ f) ∧
      (∫ ς, ‖φ ς • lpTailProj ℝ f‖ ^ 2 ∂unitIntervalMeasure) ≤ ‖f‖ ^ 2 := by
  have hconst : IsAEMeasurableFiberSection ℝ _ unitIntervalMeasure
      (fun _ : ℝ ↦ lpTailProj ℝ f) :=
    (isAEMeasurableFiberSection_const_iff he).mpr aestronglyMeasurable_const
  have hm := hconst.smul hφ_m
  have hint_dom := integrable_unitIntervalMeasure_const.mul_const (‖lpTailProj ℝ f‖ ^ 2)
  have hpt : ∀ ς : ℝ, ‖φ ς • lpTailProj ℝ f‖ ^ 2 ≤ 1 * ‖lpTailProj ℝ f‖ ^ 2 := fun ς ↦ by
    rw [norm_smul, mul_pow, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (by simpa using pow_le_pow_left₀ (abs_nonneg _) (hφ_le ς) 2) (sq_nonneg _)
  have hint_sq : Integrable (fun ς ↦ ‖φ ς • lpTailProj ℝ f‖ ^ 2) unitIntervalMeasure := by
    refine hint_dom.mono' (he.aestronglyMeasurable_norm_sq hm) (Eventually.of_forall fun ς ↦ ?_)
    change ‖‖φ ς • lpTailProj ℝ f‖ ^ 2‖ ≤ 1 * ‖lpTailProj ℝ f‖ ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt ς
  refine ⟨⟨hm, hint_sq⟩, ?_⟩
  have hle : (∫ ς, ‖φ ς • lpTailProj ℝ f‖ ^ 2 ∂unitIntervalMeasure) ≤
      ∫ _ : ℝ, (1 : ℝ) * ‖lpTailProj ℝ f‖ ^ 2 ∂unitIntervalMeasure :=
    integral_mono_ae hint_sq hint_dom (Eventually.of_forall hpt)
  rw [integral_const, smul_eq_mul, unitIntervalMeasure_real_univ, one_mul, one_mul] at hle
  exact hle.trans (pow_le_pow_left₀ (norm_nonneg _) (norm_lpTailProj_apply_le f) 2)

private lemma lpTailProj_idem_apply (f : lp (fun _ : ℕ ↦ ℝ) 2) :
    lpTailProj ℝ (lpTailProj ℝ f) = lpTailProj ℝ f :=
  DFunLike.congr_fun lpTailProj_comp_self f

private lemma isWovenAtomicGFamily_witness
    (he : IsMeasurableFiberSeq ℝ
      (fun (n : ℕ) (_ : ℝ) ↦ (lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2))) :
    IsWovenAtomicGFamily he unitIntervalMeasure (lpTailProj ℝ) witnessChi witnessXi := by
  have hweave := isWovenContinuousLGFrameWithBounds_witness
  have hχ_m : IsMeasurableGFamily _ unitIntervalMeasure witnessChi :=
    isMeasurableGFamily_scalar_lpTailProj _ (continuous_const.add continuous_id)
  have hξ_m : IsMeasurableGFamily _ unitIntervalMeasure witnessXi :=
    isMeasurableGFamily_scalar_lpTailProj _ (continuous_const.sub continuous_id)
  refine ⟨hχ_m, hweave.1.isContinuousGBessel, hξ_m, hweave.2.1.isContinuousGBessel,
    1, zero_le_one, 1, zero_le_one, fun f K_set hK ↦ ?_⟩
  let φ₁ : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator fun ς ↦ (1 + ς)⁻¹
  let φ₂ : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator fun ς ↦ (2 - ς)⁻¹
  have hφ1_le (ς : ℝ) : |φ₁ ς| ≤ 1 := by
    by_cases hς : ς ∈ Icc (0 : ℝ) 1
    · simp only [φ₁, indicator_of_mem hς]
      rw [abs_of_pos (inv_pos.mpr (by linarith [hς.1]))]
      exact inv_le_one_of_one_le₀ (by linarith [hς.1])
    · simp [φ₁, indicator_of_notMem hς]
  have hφ2_le (ς : ℝ) : |φ₂ ς| ≤ 1 := by
    by_cases hς : ς ∈ Icc (0 : ℝ) 1
    · simp only [φ₂, indicator_of_mem hς]
      rw [abs_of_pos (inv_pos.mpr (by linarith [hς.2]))]
      exact inv_le_one_of_one_le₀ (by linarith [hς.2])
    · simp [φ₂, indicator_of_notMem hς]
  obtain ⟨hs1, hle1⟩ := isSquareIntegrable_inv_weight_lpTailProj he φ₁
    aestronglyMeasurable_inv_one_add_Icc hφ1_le f
  obtain ⟨hs2, hle2⟩ := isSquareIntegrable_inv_weight_lpTailProj he φ₂
    aestronglyMeasurable_inv_two_sub_Icc hφ2_le f
  refine ⟨FiberDirectIntegralL2.mk he unitIntervalMeasure (fun ς ↦ φ₁ ς • lpTailProj ℝ f) hs1,
    FiberDirectIntegralL2.mk he unitIntervalMeasure (fun ς ↦ φ₂ ς • lpTailProj ℝ f) hs2,
    ?_, ?_, ?_⟩
  · refine ext_inner_left ℝ fun g ↦ ?_
    rw [inner_add_right, FiberDirectIntegralL2.restrictCLM_mk,
      FiberDirectIntegralL2.restrictCLM_mk,
      inner_contGSynthesisCLM_mk he hχ_m hweave.1.isContinuousGBessel,
      inner_contGSynthesisCLM_mk he hξ_m hweave.2.1.isContinuousGBessel]
    have hlg : ⟪(lpTailProj ℝ).adjoint g, lpTailProj ℝ f⟫_ℝ = ⟪lpTailProj ℝ f, g⟫_ℝ := by
      rw [adjoint_lpTailProj, ← (lpTailProj ℝ).adjoint_inner_right g (lpTailProj ℝ f),
        adjoint_lpTailProj, lpTailProj_idem_apply f, real_inner_comm]
    have hint1_eq :
        (∫ ς, ⟪witnessChi ς g, fiberTrunc K_set (fun ς ↦ φ₁ ς • lpTailProj ℝ f) ς⟫_ℝ
          ∂unitIntervalMeasure) =
          ∫ ς in K_set, (1 : ℝ) * ⟪lpTailProj ℝ f, g⟫_ℝ ∂unitIntervalMeasure := by
      rw [← integral_indicator hK]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with ς hς
      by_cases hmem : ς ∈ K_set
      · simp only [fiberTrunc_of_mem hmem, indicator_of_mem hmem, φ₁, indicator_of_mem hς,
          witnessChi, smul_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        have hne1 : 1 + ς ≠ 0 := by linarith [hς.1]
        rw [hlg, ← mul_assoc, inv_mul_cancel₀ hne1]
      · simp [fiberTrunc_of_notMem hmem, indicator_of_notMem hmem]
    have hint2_eq :
        (∫ ς, ⟪witnessXi ς g, fiberTrunc K_setᶜ (fun ς ↦ φ₂ ς • lpTailProj ℝ f) ς⟫_ℝ
          ∂unitIntervalMeasure) =
          ∫ ς in K_setᶜ, (1 : ℝ) * ⟪lpTailProj ℝ f, g⟫_ℝ ∂unitIntervalMeasure := by
      rw [← integral_indicator hK.compl]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with ς hς
      by_cases hmem : ς ∈ K_setᶜ
      · simp only [fiberTrunc_of_mem hmem, indicator_of_mem hmem, φ₂, indicator_of_mem hς,
          witnessXi, smul_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        have hne2 : 2 - ς ≠ 0 := by linarith [hς.2]
        rw [hlg, ← mul_assoc, inv_mul_cancel₀ hne2]
      · simp [fiberTrunc_of_notMem hmem, indicator_of_notMem hmem]
    rw [hint1_eq, hint2_eq,
      integral_add_compl hK (integrable_unitIntervalMeasure_const.mul_const _),
      integral_const, smul_eq_mul, unitIntervalMeasure_real_univ, one_mul, one_mul,
      real_inner_comm]
  · rw [FiberDirectIntegralL2.norm_mk he, one_mul, ← Real.sqrt_sq (norm_nonneg f)]
    exact Real.sqrt_le_sqrt hle1
  · rw [FiberDirectIntegralL2.norm_mk he, one_mul, ← Real.sqrt_sq (norm_nonneg f)]
    exact Real.sqrt_le_sqrt hle2

/-- **Joint Intended-Domain Non-Vacuity Witness**: On the infinite-dimensional Hilbert space
`H = lp (fun _ : ℕ ↦ ℝ) 2` over `[0, 1]` with Lebesgue measure `μ = volume.restrict (Icc 0 1)`
and the non-invertible closed-range projection `L = lpTailProj ℝ`, the position-varying families
`χ ς = (1 + ς) • L.adjoint` and `ξ ς = (2 - ς) • L.adjoint` (`χ ≠ ξ`) jointly inhabit closed-range
non-unit `L`, `IsMeasurableFiberSeq`, `IsWovenAtomicGFamily`, `IsWovenContinuousLGFrameWithBounds`,
`IsApproxContinuousLDualWithRate`, `IsContinuousLDual`, subset-erased weaving on `J = Icc 0 (1 / 4)`
(`μ J > 0`), and `IsPerturbationContinuousGFamily`. -/
theorem exists_joint_nonvacuous_continuous_weaving_lp_Icc :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let μ := (MeasureTheory.volume : Measure ℝ).restrict (Icc 0 1)
    let L := lpTailProj ℝ
    let e : ℕ → ℝ → H := fun n _ ↦ lp.single 2 n (1 : ℝ)
    let χ : ℝ → H →L[ℝ] H := fun ς ↦ (1 + ς) • L.adjoint
    let ξ : ℝ → H →L[ℝ] H := fun ς ↦ (2 - ς) • L.adjoint
    let Φ : ℝ → H →L[ℝ] H := fun _ ↦ (2 / 3 : ℝ) • L.adjoint
    let χ' : ℝ → H →L[ℝ] H := fun ς ↦ (9 / 10 : ℝ) • χ ς
    let J : Set ℝ := Icc 0 (1 / 4)
    IsClosed (LinearMap.range (L : H →ₗ[ℝ] H) : Set H) ∧ ¬ IsUnit L ∧ χ ≠ ξ ∧ 0 < μ J ∧
      ∃ he : IsMeasurableFiberSeq ℝ e,
        IsWovenAtomicGFamily he μ L χ ξ ∧
        IsWovenContinuousLGFrameWithBounds μ L χ ξ 1 4 ∧
        IsApproxContinuousLDualWithRate he μ L χ Φ (1 / 2) ∧
        (∃ U : H →L[ℝ] H, IsContinuousLDual he μ L χ (fun ς ↦ (Φ ς).comp U.adjoint)) ∧
        IsWovenContinuousLGFrameWithBounds (μ.restrict Jᶜ) L χ ξ (5 / 32) 4 ∧
        IsPerturbationContinuousGFamily χ χ' (1 / 10) 0 := by
  intro H μ L e χ ξ Φ χ' J
  have hμ_eq : μ = unitIntervalMeasure := rfl
  have hclosed : IsClosed (LinearMap.range (L : H →ₗ[ℝ] H) : Set H) := isClosed_range_lpTailProj
  have hsubJ : J ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl (by norm_num)
  have hμJ : 0 < μ J := by
    rw [Measure.restrict_apply (measurableSet_Icc : MeasurableSet J),
      inter_eq_self_of_subset_left hsubJ, Real.volume_Icc]
    norm_num
  have he : IsMeasurableFiberSeq ℝ e := isMeasurableFiberSeq_lp_single
  have hweave : IsWovenContinuousLGFrameWithBounds μ L χ ξ 1 4 :=
    isWovenContinuousLGFrameWithBounds_witness
  have hχ_m : IsMeasurableGFamily e μ χ :=
    isMeasurableGFamily_scalar_lpTailProj _ (continuous_const.add continuous_id)
  have hΦ_m : IsMeasurableGFamily e μ Φ := isMeasurableGFamily_scalar_lpTailProj _ continuous_const
  have hΦ_bess : IsContinuousGBesselWithBound μ Φ 1 := isContinuousGBesselWithBound_witnessPhi
  have happrox : IsApproxContinuousLDualWithRate he μ L χ Φ (1 / 2) := by
    refine ⟨hχ_m, hweave.1.isContinuousGBessel, hΦ_m, hΦ_bess.isContinuousGBessel,
      by norm_num, by norm_num, fun f ↦ ?_⟩
    have hS_eq : contGMixedFrameCLM he μ Φ χ f = L f := by
      refine ext_inner_right ℝ fun g ↦ ?_
      rw [inner_contGMixedFrameCLM_left he hΦ_m hΦ_bess.isContinuousGBessel hχ_m
        hweave.1.isContinuousGBessel f g]
      have hpt : (fun ς : ℝ ↦ ⟪χ ς f, Φ ς g⟫_ℝ) =
          fun ς ↦ ((2 / 3 : ℝ) * (1 + ς)) * ⟪L f, g⟫_ℝ := by
        ext ς
        simp only [χ, Φ, smul_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        have hlg : ⟪L.adjoint f, L.adjoint g⟫_ℝ = ⟪L f, g⟫_ℝ := by
          change ⟪(lpTailProj ℝ).adjoint f, (lpTailProj ℝ).adjoint g⟫_ℝ = ⟪lpTailProj ℝ f, g⟫_ℝ
          rw [adjoint_lpTailProj, ← (lpTailProj ℝ).adjoint_inner_left g (lpTailProj ℝ f),
            adjoint_lpTailProj, lpTailProj_idem_apply f]
        rw [hlg]; ring
      rw [hpt, integral_mul_const, hμ_eq, integral_two_thirds_one_add_unitIntervalMeasure, one_mul]
    rw [hS_eq, sub_self, norm_zero]; positivity
  obtain ⟨U, hU_dual, _⟩ := exists_isContinuousLDual_of_isApproxContinuousLDual he hclosed
    ⟨1 / 2, happrox⟩
  have herase_weave : IsWovenContinuousLGFrameWithBounds (μ.restrict Jᶜ) L χ ξ (5 / 32) 4 := by
    have herase_bound : ∀ f : H, (∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) ≤ (27 / 32 : ℝ) * ‖L.adjoint f‖ ^ 2 :=
        fun f ↦ by
      have hint1 := integrable_unitIntervalMeasure_const.mul_const (‖L.adjoint f‖ ^ 2)
      have hle_pt : (∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ) ≤
          ∫ _ in J, ((5 / 4 : ℝ) ^ 2) * (1 * ‖L.adjoint f‖ ^ 2) ∂μ := by
        refine integral_mono_ae (integrable_witnessChi_sq f).integrableOn
          (hint1.const_mul _).integrableOn ?_
        filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet J)] with ς hς
        rw [smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, one_mul]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by linarith [hς.1]) (by linarith [hς.2]) 2) (sq_nonneg _)
      rw [integral_const_mul, integral_const, smul_eq_mul, hμ_eq,
        unitIntervalMeasure_restrict_quarter_real_univ] at hle_pt
      calc (∫ ς in J, ‖χ ς f‖ ^ 2 ∂μ)
          ≤ (5 / 4 : ℝ) ^ 2 * ((1 / 4 : ℝ) * (1 * ‖L.adjoint f‖ ^ 2)) := hle_pt
        _ = (25 / 64 : ℝ) * ‖L.adjoint f‖ ^ 2 := by ring
        _ ≤ (27 / 32 : ℝ) * ‖L.adjoint f‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    have hsub_eq : (1 : ℝ) - 27 / 32 = 5 / 32 := by norm_num
    rw [← hsub_eq]
    exact isWovenContinuousLGFrameWithBounds_restrict_compl measurableSet_Icc hweave
      (by norm_num) (by norm_num) herase_bound
  have hpert : IsPerturbationContinuousGFamily χ χ' (1 / 10) 0 := by
    refine ⟨by norm_num, by norm_num, le_rfl, zero_lt_one, fun ς f ↦ ?_⟩
    set v : H := χ ς f
    have hχ'_eq : χ' ς f = (9 / 10 : ℝ) • v := rfl
    have hdiff : v - (9 / 10 : ℝ) • v = (1 / 10 : ℝ) • v := by
      calc v - (9 / 10 : ℝ) • v = (1 : ℝ) • v - (9 / 10 : ℝ) • v := by rw [one_smul]
        _ = ((1 : ℝ) - 9 / 10) • v := (sub_smul (1 : ℝ) (9 / 10 : ℝ) v).symm
        _ = (1 / 10 : ℝ) • v := by norm_num
    rw [hχ'_eq, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10),
      zero_mul, add_zero]
  exact ⟨hclosed, not_isUnit_lpTailProj, witnessChi_ne_witnessXi, hμJ, he,
    isWovenAtomicGFamily_witness he, hweave, happrox, ⟨U, hU_dual⟩, herase_weave, hpert⟩

end NonVacuityWitness

end Papers.arxiv_2401_00969
