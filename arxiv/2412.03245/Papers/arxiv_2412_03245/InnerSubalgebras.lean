module

/- Source paper attribution (adapted work):
   Adapted from Kanha Behera, Rahul Maurya, P. Muthukumar (https://arxiv.org/abs/2412.03245v2);
   copyright (c) 2025 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2412_03245/README.md.
-/

/-
Source paper attribution (adapted work):
Title: Automorphisms of subalgebras of bounded analytic functions
Authors: Kanha Behera, Rahul Maurya, P. Muthukumar
Source: arXiv:2412.03245 (v2), https://arxiv.org/abs/2412.03245v2
Journal / DOI: J. Math. Anal. Appl. (2025), https://doi.org/10.1016/j.jmaa.2025.129804
Copyright © 2024–2025 Kanha Behera, Rahul Maurya, P. Muthukumar (retained under CC BY 4.0).
Source paper license: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/
(legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
Disclaimer of warranties: provided without warranties per Section 5 of CC BY 4.0.
Adaptation notice: this Lean 4 module is an AI-generated formalization adapted from the source
paper above; no endorsement by the original authors is implied.
-/
public import Papers.arxiv_2412_03245.BoundaryPolynomials

import PaperLib.Analysis.Complex.InnerFunction.Radial

open scoped NonUnitalAlgEquiv

/-!
# Inner Functions, Elliptic Rigidity, and Singular Inner Principal Subalgebras

This module formalizes the inner-function preservation results, unimodular-eigenvalue rigidity,
Denjoy–Wolff elliptic rigidity, and the complete automorphism classifications for atomic and
two-atom singular inner principal subalgebras from Sections 2, 4, and 6 of Behera, Maurya, and
Muthukumar (`arXiv:2412.03245v2`).

## Main declarations

* `isInnerElement_hInftyCompAut_iff`, `isInnerElement_hInfty_aut_iff`,
  `isInnerElement_hInfty_nonUnitalAut_iff`: inner preservation on $H^\infty(\mathbb{D})$.
* `isInnerElement_hInftyPrincipalSubalgebra_aut_iff`,
  `existsUnique_circle_smul_of_isInnerElement_aut`,
  `bijOn_hInftyCompAut_of_isInnerElement_iff`: inner rigidity on $\psi H^\infty$.
* `existsUnique_elliptic_discAut_of_continuous_inner_aut`,
  `existsUnique_elliptic_discAut_of_diskAlgebra_inner_aut`: Denjoy–Wolff elliptic rigidity.
* `atomicSingularHInfty`, `rotatedAtomicSingularHInfty`,
  `parabolicOneDiscAut`, `bijOn_hInftyCompAut_atomicSingularHInfty_iff`,
  `bijOn_hInftyCompAut_rotatedAtomicSingularHInfty_iff_deriv`: parabolic classifications
  for $\exp(\alpha \frac{z + w}{z - w}) H^\infty$.
* `twoAtomSingularHInfty`, `rotatedTwoAtomSingularHInfty`,
  `bijOn_hInftyCompAut_twoAtomSingularHInfty_iff`,
  `bijOn_hInftyCompAut_rotatedTwoAtomSingularHInfty_iff`: classifications for
  $\exp(\frac{z + w}{z - w}) \exp(\frac{z - w}{z + w}) H^\infty$.

## Source correspondence

* `KRM_JMAA_Final.tex` (`arXiv:2412.03245v2`):
  - Proposition 2.1 (`\label{inner1}`, lines 232–239): `isInnerElement_hInftyCompAut_iff`,
    `isInnerElement_of_hInfty_aut`, `isInnerElement_hInfty_aut_iff`,
    `isInnerElement_of_hInfty_nonUnitalAut`,
    `isInnerElement_hInfty_nonUnitalAut_iff`.
  - Corollary 4.7 (`\label{inner2}`, lines 627–629):
    `isInnerElement_of_hInftyPrincipalSubalgebra_aut`,
    `isInnerElement_hInftyPrincipalSubalgebra_aut_iff`.
  - Corollary 4.8 (`\label{inner3}`, lines 634–640):
    `exists_circle_smul_of_isInnerElement_aut`,
    `existsUnique_circle_smul_of_isInnerElement_aut`,
    `bijOn_hInftyCompAut_of_isInnerElement_iff`.
  - Proposition 4.11 (`\label{elliptic}`, lines 666–674):
    `existsUnique_elliptic_discAut_of_continuous_inner_aut`,
    `existsUnique_elliptic_discAut_of_diskAlgebra_inner_hInfty_aut`,
    `existsUnique_elliptic_discAut_of_diskAlgebra_inner_aut`.
  - Theorem 6.1 (`\label{thm58}`, lines 845–889): `atomicSingularHInfty`,
    `isInnerElement_atomicSingularHInfty`,
    `bijOn_hInftyCompAut_atomicSingularHInfty_iff_deriv_one`.
  - Unlabelled Corollary after Theorem 6.1 (lines 893–897): `parabolicOneDiscAut`,
    `discAutMap_parabolicOneDiscAut_of_mem_closedBall`,
    `discAutMap_one_and_deriv_one_iff_exists_parabolicOneDiscAut`,
    `bijOn_hInftyCompAut_atomicSingularHInfty_iff`,
    `existsUnique_parabolicOneDiscAut_of_atomicSingularHInfty_aut`,
    `exists_nonUnitalAlgEquiv_atomicSingularHInfty_iff`.
  - Unlabelled Corollary after Remark 6.3 (lines 903–912): `rotatedAtomicSingularHInfty`,
    `isInnerElement_rotatedAtomicSingularHInfty`,
    `bijOn_hInftyCompAut_rotatedAtomicSingularHInfty_iff_deriv`,
    `bijOn_hInftyCompAut_rotatedAtomicSingularHInfty_iff`,
    `bijOn_hInftyCompAut_rotatedAtomicSingularHInfty_iff_eqOn_ball`,
    `existsUnique_real_of_rotatedAtomicSingularHInfty_aut`,
    `exists_nonUnitalAlgEquiv_rotatedAtomicSingularHInfty_iff`.
  - Proposition 6.5 (`\label{twoatomsing1min1}`, lines 914–945): `twoAtomSingularHInfty`,
    `isInnerElement_twoAtomSingularHInfty`,
    `bijOn_hInftyCompAut_twoAtomSingularHInfty_iff`,
    `exists_discAut_of_twoAtomSingularHInfty_aut`,
    `exists_nonUnitalAlgEquiv_twoAtomSingularHInfty_iff`.
  - Unlabelled Corollary after Proposition 6.5 (lines 947–949):
    `rotatedTwoAtomSingularHInfty`, `isInnerElement_rotatedTwoAtomSingularHInfty`,
    `bijOn_hInftyCompAut_rotatedTwoAtomSingularHInfty_iff`,
    `exists_discAut_of_rotatedTwoAtomSingularHInfty_aut`,
    `exists_nonUnitalAlgEquiv_rotatedTwoAtomSingularHInfty_iff`.

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2412_03245
open Complex Set Metric Filter MeasureTheory
open scoped ComplexConjugate Topology

/-! ### 1. Inner-function preservation and unimodular rigidity -/
section InnerPreservationAndRigidity
private lemma isInnerFunction_discAutMap (φ : TauCeti.unitDiscAut) :
    IsInnerFunction (discAutMap φ) :=
  isInnerFunction_of_continuousOn_closedBall (differentiableOn_discAutMap_ball φ)
    (mapsTo_discAutMap_ball φ) (continuousOn_discAutMap_closedBall φ)
    (by simpa [unitCircleSet_def] using mapsTo_discAutMap_sphere φ)
private lemma mapsTo_ball_or_eq_algebraMap_of_isInnerElement
    {ψ : HInftyBanachAlg (ball (0 : ℂ) 1)} (hψ : IsInnerElement ψ) :
    MapsTo (bcfZeroExtend ψ.1) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∨
      ∃ c : ℂ, ‖c‖ = 1 ∧ ψ = algebraMap ℂ _ c := by
  by_cases hmaps : MapsTo (bcfZeroExtend ψ.1) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
  · exact Or.inl hmaps
  · right; rw [MapsTo] at hmaps; push Not at hmaps
    obtain ⟨z₀, hz₀, hnot_ball⟩ := hmaps
    have heq1 : ‖bcfZeroExtend ψ.1 z₀‖ = 1 :=
      le_antisymm ((norm_bcfZeroExtend_le_norm ψ z₀).trans hψ.norm_le_one)
        (not_lt.mp (mt mem_ball_zero_iff.mpr hnot_ball))
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball ψ.2 hz₀ fun w _ ↦ by
        change ‖bcfZeroExtend ψ.1 w‖ ≤ ‖bcfZeroExtend ψ.1 z₀‖
        rw [heq1]; exact (norm_bcfZeroExtend_le_norm ψ w).trans hψ.norm_le_one
    refine ⟨bcfZeroExtend ψ.1 z₀, heq1, Subtype.ext <| BoundedContinuousFunction.ext fun w ↦ ?_⟩
    have hw := hconst w.2; rw [bcfZeroExtend_of_mem ψ.1 w.2] at hw
    simpa [Algebra.algebraMap_eq_smul_one] using hw
private lemma isInnerElement_hInftyCompAut (φ : TauCeti.unitDiscAut)
    {ψ : HInftyBanachAlg (ball (0 : ℂ) 1)} (hψ : IsInnerElement ψ) :
    IsInnerElement (hInftyCompAut φ ψ) := by
  rcases mapsTo_ball_or_eq_algebraMap_of_isInnerElement hψ with hmaps | ⟨c, hc, rfl⟩
  · exact ((isInnerFunction_bcfZeroExtend_iff _).mp <|
      (((isInnerFunction_bcfZeroExtend_iff ψ).mpr ⟨hψ, hmaps⟩).comp
        (isInnerFunction_discAutMap φ)).congr_ball fun z hz ↦
          (bcfZeroExtend_hInftyCompAut_of_mem φ ψ hz).symm).1
  · rw [AlgEquiv.commutes]; exact isInnerElement_algebraMap hc

/-- Precomposing with a unit-disc automorphism $\varphi \in \mathrm{Aut}(\mathbb{D})$ preserves
inner elements of $H^\infty(\mathbb{D})$ in both directions. -/
@[grind =]
theorem isInnerElement_hInftyCompAut_iff (φ : TauCeti.unitDiscAut)
    (ψ : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    IsInnerElement (hInftyCompAut φ ψ) ↔ IsInnerElement ψ :=
  ⟨fun h ↦ by simpa [← hInftyCompAut_symm] using isInnerElement_hInftyCompAut φ⁻¹ h,
   isInnerElement_hInftyCompAut φ⟩

/-- Every unital $\mathbb{C}$-algebra automorphism of $H^\infty(\mathbb{D})$ maps inner elements to
inner elements. -/
theorem isInnerElement_of_hInfty_aut
    (T : HInftyBanachAlg (ball (0 : ℂ) 1) ≃ₐ[ℂ] HInftyBanachAlg (ball (0 : ℂ) 1))
    {ψ : HInftyBanachAlg (ball (0 : ℂ) 1)} (hψ : IsInnerElement ψ) :
    IsInnerElement (T ψ) := by
  obtain ⟨φ, rfl, -⟩ := existsUnique_discAut_of_hInfty_aut T
  exact (isInnerElement_hInftyCompAut_iff φ ψ).mpr hψ

/-- Unital $\mathbb{C}$-algebra automorphisms of $H^\infty(\mathbb{D})$ preserve innerness in both
directions. -/
theorem isInnerElement_hInfty_aut_iff
    (T : HInftyBanachAlg (ball (0 : ℂ) 1) ≃ₐ[ℂ] HInftyBanachAlg (ball (0 : ℂ) 1))
    (ψ : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    IsInnerElement (T ψ) ↔ IsInnerElement ψ :=
  ⟨fun h ↦ T.symm_apply_apply ψ ▸ isInnerElement_of_hInfty_aut T.symm h,
   isInnerElement_of_hInfty_aut T⟩

/-- Every algebra automorphism $T$ of $H^\infty(\mathbb{D})$ preserves inner elements. -/
theorem isInnerElement_of_hInfty_nonUnitalAut
    (T : HInftyBanachAlg (ball (0 : ℂ) 1) ≃ₙₐ[ℂ] HInftyBanachAlg (ball (0 : ℂ) 1))
    {ψ : HInftyBanachAlg (ball (0 : ℂ) 1)} (hψ : IsInnerElement ψ) :
    IsInnerElement (T ψ) :=
  isInnerElement_of_hInfty_aut (toAlgEquivOfUnital T) hψ

/-- Algebra automorphisms $T \in H^\infty(\mathbb{D}) \simeq_{\mathrm{na}} H^\infty(\mathbb{D})$
preserve innerness in both directions. -/
theorem isInnerElement_hInfty_nonUnitalAut_iff
    (T : HInftyBanachAlg (ball (0 : ℂ) 1) ≃ₙₐ[ℂ] HInftyBanachAlg (ball (0 : ℂ) 1))
    (ψ : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    IsInnerElement (T ψ) ↔ IsInnerElement ψ :=
  isInnerElement_hInfty_aut_iff (toAlgEquivOfUnital T) ψ

/-- Every algebra automorphism of a principal subalgebra $\psi H^\infty$ maps inner elements in
$\psi H^\infty$ to inner elements. -/
theorem isInnerElement_of_hInftyPrincipalSubalgebra_aut
    (ψ : HInftyBanachAlg (ball (0 : ℂ) 1))
    (T : hInftyPrincipalSubalgebra ψ ≃ₙₐ[ℂ] hInftyPrincipalSubalgebra ψ)
    {f : hInftyPrincipalSubalgebra ψ} (hf : IsInnerElement f.1) :
    IsInnerElement (T f).1 := by
  obtain ⟨φ, -, hφ⟩ := exists_discAut_of_hInftyPrincipalSubalgebra_aut ψ T
  exact hφ f ▸ (isInnerElement_hInftyCompAut_iff φ f.1).mpr hf

/-- Algebra automorphisms of $\psi H^\infty$ preserve innerness in both directions. -/
@[grind =]
theorem isInnerElement_hInftyPrincipalSubalgebra_aut_iff
    (ψ : HInftyBanachAlg (ball (0 : ℂ) 1))
    (T : hInftyPrincipalSubalgebra ψ ≃ₙₐ[ℂ] hInftyPrincipalSubalgebra ψ)
    (f : hInftyPrincipalSubalgebra ψ) :
    IsInnerElement (T f).1 ↔ IsInnerElement f.1 :=
  ⟨fun h ↦ by simpa using isInnerElement_of_hInftyPrincipalSubalgebra_aut ψ T.symm h,
   isInnerElement_of_hInftyPrincipalSubalgebra_aut ψ T⟩
private lemma norm_le_one_of_ae_radial_limit_norm_le_one
    {g : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hae : ∀ᵐ t : UnitAddCircle ∂volume, ∃ L : ℂ, HasRadialBoundaryLimitAt g t L ∧ ‖L‖ ≤ 1) :
    ‖g‖ ≤ 1 := by
  have hae_circle : ∀ᵐ ξ ∂unitCircleMeasure, ‖innerRadialMap (bcfZeroExtend g.1) ξ‖ ≤ 1 := by
    have hae' : ∀ᵐ ξ ∂unitCircleMeasure,
        ∃ L : ℂ, Tendsto (fun r : ℝ ↦ bcfZeroExtend g.1 ((r : ℂ) * ξ)) (𝓝[<] (1 : ℝ)) (𝓝 L) ∧
          ‖L‖ ≤ 1 := by
      rw [ae_unitCircleMeasure_iff_ae_unitAddCircle]
      exact hae.mono fun t ⟨L, hL, hn⟩ ↦ ⟨L, hasRadialBoundaryLimitAt_iff.mp hL, hn⟩
    filter_upwards [ae_mem_unitCircleSet, hae'] with ξ hξ ⟨L, hL, hn⟩
    rwa [innerRadialMap_eq_of_tendsto hξ hL]
  have hmeas_S : MeasurableSet {ξ : ℂ | ¬ ‖innerRadialMap (bcfZeroExtend g.1) ξ‖ ≤ 1} :=
    (measurableSet_le (measurable_innerRadialMap g.2.continuousOn).norm measurable_const).compl
  refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun z ↦ ?_
  have : IsProbabilityMeasure (diskHarmonicMeasure z.1) :=
    isProbabilityMeasure_diskHarmonicMeasure z.2
  have hae_harm : ∀ᵐ ξ ∂diskHarmonicMeasure z.1, ‖innerRadialMap (bcfZeroExtend g.1) ξ‖ ≤ 1 :=
    ae_iff.mpr ((diskHarmonicMeasure_eq_zero_iff z.2 hmeas_S).mpr (ae_iff.mp hae_circle))
  have hrep := (eq_integral_poissonKernel_innerRadialMap_of_isBoundedHolomorphicOn
    (isBoundedHolomorphicOn_bcfZeroExtend g) z.2).trans
    (integral_diskHarmonicMeasure_eq z.2 (innerRadialMap (bcfZeroExtend g.1))).symm
  rw [bcfZeroExtend_of_mem g.1 z.2, Subtype.eta] at hrep; change ‖g.1 z‖ ≤ 1
  rw [hrep]; simpa using norm_integral_le_of_norm_le_const hae_harm
private lemma ae_hasRadialBoundaryLimitAt_hInfty (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ∀ᵐ t : UnitAddCircle ∂volume, ∃ L : ℂ, HasRadialBoundaryLimitAt f t L := by
  have hrad := ae_exists_radial_limit_of_isBoundedHolomorphicOn
    (isBoundedHolomorphicOn_bcfZeroExtend f)
  rw [ae_unitCircleMeasure_iff_ae_unitAddCircle] at hrad
  exact hrad.mono fun t ht ↦ ⟨_, hasRadialBoundaryLimitAt_iff.mpr ht⟩
private lemma eq_circle_algebraMap_of_isUnit_of_isInnerElement_mul
    {ψ g : HInftyBanachAlg (ball (0 : ℂ) 1)} (hψ : IsInnerElement ψ) (hg : IsUnit g)
    (hψg : IsInnerElement (ψ * g)) :
    ∃ α : Circle, g = algebraMap ℂ _ (α : ℂ) := by
  rcases hg with ⟨u, rfl⟩
  let g₀ : HInftyBanachAlg (ball (0 : ℂ) 1) := u; let v₀ : HInftyBanachAlg (ball (0 : ℂ) 1) := ↑u⁻¹
  have hrad_both : (∀ᵐ t : UnitAddCircle ∂volume,
      ∃ L : ℂ, HasRadialBoundaryLimitAt g₀ t L ∧ ‖L‖ ≤ 1) ∧
    (∀ᵐ t : UnitAddCircle ∂volume,
      ∃ L : ℂ, HasRadialBoundaryLimitAt v₀ t L ∧ ‖L‖ ≤ 1) := by
    rw [← Filter.eventually_and]
    filter_upwards [hψ.2, hψg.2, ae_hasRadialBoundaryLimitAt_hInfty g₀,
      ae_hasRadialBoundaryLimitAt_hInfty v₀]
      with t ⟨Lψ, hLψ, hnψ⟩ ⟨Lψg, hLψg, hnψg⟩ ⟨Lg, hLg⟩ ⟨Lv, hLv⟩
    have hnLg : ‖Lg‖ = 1 := by
      have h1 : ‖Lψ‖ * ‖Lg‖ = 1 := by rw [← norm_mul, (hLψ.mul hLg).unique hLψg, hnψg]
      rwa [hnψ, one_mul] at h1
    have hmul2 : Lg * Lv = 1 := (hLg.mul hLv).unique
      (by simpa only [g₀, v₀, Units.mul_inv] using hasRadialBoundaryLimitAt_one t)
    have hnLv : ‖Lv‖ = 1 := by
      have h2 : ‖Lg‖ * ‖Lv‖ = 1 := by rw [← norm_mul, hmul2, norm_one]
      rwa [hnLg, one_mul] at h2
    exact ⟨⟨Lg, hLg, hnLg.le⟩, ⟨Lv, hLv, hnLv.le⟩⟩
  have hg_le := norm_le_one_of_ae_radial_limit_norm_le_one hrad_both.1
  have hv_le := norm_le_one_of_ae_radial_limit_norm_le_one hrad_both.2
  have hnorm_one : ∀ z : ball (0 : ℂ) 1, ‖g₀.1 z‖ = 1 := fun z ↦ by
    have hprod : ‖g₀.1 z‖ * ‖v₀.1 z‖ = 1 := by
      rw [← norm_mul]
      have h1 := congrArg (fun F : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ F.1 z) u.mul_inv
      change g₀.1 z * v₀.1 z = 1 at h1; rw [h1, norm_one]
    nlinarith [(BoundedContinuousFunction.norm_coe_le_norm g₀.1 z).trans hg_le,
      (BoundedContinuousFunction.norm_coe_le_norm v₀.1 z).trans hv_le,
      norm_nonneg (g₀.1 z), norm_nonneg (v₀.1 z)]
  let z₀ : ball (0 : ℂ) 1 := ⟨0, mem_ball_self zero_lt_one⟩
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball g₀.2 z₀.2 fun w hw ↦ by
      change ‖bcfZeroExtend g₀.1 w‖ ≤ ‖bcfZeroExtend g₀.1 0‖
      rw [bcfZeroExtend_of_mem g₀.1 hw, bcfZeroExtend_of_mem g₀.1 z₀.2,
        hnorm_one ⟨w, hw⟩, hnorm_one z₀]
  refine ⟨⟨g₀.1 z₀, mem_sphere_zero_iff_norm.mpr (hnorm_one z₀)⟩,
    Subtype.ext <| BoundedContinuousFunction.ext fun w ↦ ?_⟩
  have hw := hconst w.2; rw [bcfZeroExtend_of_mem g₀.1 w.2, bcfZeroExtend_of_mem g₀.1 z₀.2] at hw
  simpa [Algebra.algebraMap_eq_smul_one] using hw

/-- If $\psi \in H^\infty(\mathbb{D})$ is an inner element and $T$ is an algebra automorphism of
$\psi H^\infty$, then $T(\psi) = \alpha \psi$ for some unimodular constant
$\alpha \in \mathbb{T}$. -/
theorem exists_circle_smul_of_isInnerElement_aut
    {ψ : HInftyBanachAlg (ball (0 : ℂ) 1)} (hψ : IsInnerElement ψ)
    (T : hInftyPrincipalSubalgebra ψ ≃ₙₐ[ℂ] hInftyPrincipalSubalgebra ψ) :
    ∃ α : Circle,
      (T ⟨ψ, self_mem_hInftyPrincipalSubalgebra ψ⟩ :
        HInftyBanachAlg (ball (0 : ℂ) 1)) = (α : ℂ) • ψ := by
  obtain ⟨g, hg, hTψ⟩ := exists_isUnit_of_hInftyPrincipalSubalgebra_aut ψ T
  obtain ⟨α, rfl⟩ := eq_circle_algebraMap_of_isUnit_of_isInnerElement_mul hψ hg
    (hTψ ▸ isInnerElement_of_hInftyPrincipalSubalgebra_aut ψ T hψ)
  exact ⟨α, by rw [hTψ, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]⟩

/-- Uniqueness refinement of unimodular-eigenvalue rigidity: for an inner element $\psi$ and any
automorphism $T$ of $\psi H^\infty$, there exists a unique $\alpha \in \mathbb{T}$ with
$T(\psi) = \alpha \psi$. -/
theorem existsUnique_circle_smul_of_isInnerElement_aut
    {ψ : HInftyBanachAlg (ball (0 : ℂ) 1)} (hψ : IsInnerElement ψ)
    (T : hInftyPrincipalSubalgebra ψ ≃ₙₐ[ℂ] hInftyPrincipalSubalgebra ψ) :
    ∃! α : Circle,
      (T ⟨ψ, self_mem_hInftyPrincipalSubalgebra ψ⟩ :
        HInftyBanachAlg (ball (0 : ℂ) 1)) = (α : ℂ) • ψ := by
  have hψ0 : ψ ≠ 0 := fun h0 ↦ not_isInnerElement_zero (h0 ▸ hψ)
  obtain ⟨α, hα⟩ := exists_circle_smul_of_isInnerElement_aut hψ T
  refine ⟨α, hα, fun β hβ ↦ Circle.ext ?_⟩
  have hsub : ((β : ℂ) - (α : ℂ)) • ψ = 0 := by rw [sub_smul, ← hβ, ← hα, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hψ0)

/-- For an inner element $\psi \in H^\infty(\mathbb{D})$ and $\varphi \in \mathrm{Aut}(\mathbb{D})$,
$C_\varphi$ restricts to an automorphism of $\psi H^\infty$ if and only if
$\psi \circ \varphi = \alpha \psi$ for some $\alpha \in \mathbb{T}$. -/
theorem bijOn_hInftyCompAut_of_isInnerElement_iff
    {ψ : HInftyBanachAlg (ball (0 : ℂ) 1)} (hψ : IsInnerElement ψ) (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ) (hInftyPrincipalSubalgebra ψ) (hInftyPrincipalSubalgebra ψ) ↔
      ∃ α : Circle, hInftyCompAut φ ψ = (α : ℂ) • ψ :=
  ⟨fun hBij ↦ exists_circle_smul_of_isInnerElement_aut hψ (equivOfBijOn hBij),
   fun ⟨α, hα⟩ ↦ bijOn_hInftyCompAut_hInftyPrincipalSubalgebra_of_exists_isUnit ψ φ
     ⟨algebraMap ℂ _ (α : ℂ), (isUnit_iff_ne_zero.mpr α.coe_ne_zero).map (algebraMap ℂ _),
       by rw [hα, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]⟩⟩
end InnerPreservationAndRigidity

/-! ### 2. Denjoy–Wolff elliptic rigidity for continuous inner functions -/
section EllipticRigidity
private lemma exists_sq_eq_complex (w : ℂ) : ∃ s : ℂ, s ^ 2 = w := by
  by_cases hw : w = 0
  · exact ⟨0, by simp [hw]⟩
  · exact ⟨Complex.exp (Complex.log w / 2), by rw [sq, ← Complex.exp_add, add_halves, exp_log hw]⟩
private lemma tendsto_moebius_of_ratio_tendsto_zero {f : ℕ → ℂ} {z₁ z₂ : ℂ}
    (hf : ∀ n, f n ≠ z₂) (hrat : Tendsto (fun n : ℕ ↦ (f n - z₁) / (f n - z₂)) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 z₁) := by
  let q : ℕ → ℂ := fun n ↦ (f n - z₁) / (f n - z₂)
  have hnum : Tendsto (fun n : ℕ ↦ z₁ - q n * z₂) atTop (𝓝 (z₁ - 0 * z₂)) :=
    tendsto_const_nhds.sub (hrat.mul_const z₂)
  have hden : Tendsto (fun n : ℕ ↦ 1 - q n) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hrat
  have hlim : Tendsto (fun n : ℕ ↦ (z₁ - q n * z₂) / (1 - q n)) atTop (𝓝 z₁) :=
    (by simpa using hnum.div hden (by norm_num) :
      Tendsto ((fun n ↦ z₁ - q n * z₂) / fun n ↦ 1 - q n) atTop (𝓝 z₁)).congr fun _ ↦ rfl
  refine hlim.congr' ?_
  filter_upwards [hrat.eventually_ne zero_ne_one] with n hqn1
  have hrel : f n - z₁ = q n * (f n - z₂) := (div_mul_cancel₀ _ (sub_ne_zero.mpr (hf n))).symm
  rw [div_eq_iff (sub_ne_zero.mpr (Ne.symm hqn1))]; linear_combination -hrel
private lemma exists_sphere_tendsto_iterate_discAutMap_of_no_fixedPt
    {φ : TauCeti.unitDiscAut} (hnofix : ∀ z ∈ ball (0 : ℂ) 1, discAutMap φ z ≠ z) :
    ∃ p ∈ sphere (0 : ℂ) 1, ∀ z ∈ ball (0 : ℂ) 1,
      Tendsto (fun n : ℕ ↦ (discAutMap φ)^[n] z) atTop (𝓝 p) := by
  let par := TauCeti.unitDiscAutEquivProd φ
  let u : ℂ := (par.1 : ℂ); let a : ℂ := (par.2 : ℂ); let ca : ℂ := starRingEnd ℂ a
  have hu_norm : ‖u‖ = 1 := par.1.norm_coe
  have hu_ne : u ≠ 0 := par.1.coe_ne_zero
  have ha_lt : ‖a‖ < 1 := par.2.norm_lt_one
  have ha_ne : a ≠ 0 := fun ha0 ↦ hnofix 0 (mem_ball_self zero_lt_one) (by
    rw [discAutMap_def]; change u * ((0 - a) / (1 - ca * 0)) = 0; simp [ha0])
  have hca_ne : ca ≠ 0 := map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _) |>.mpr ha_ne
  let b : ℂ := (u - 1) / ca; let c : ℂ := -u * a / ca
  obtain ⟨s, hs⟩ := exists_sq_eq_complex (b ^ 2 - 4 * c)
  let z₁ : ℂ := (-b + s) / 2; let z₂ : ℂ := (-b - s) / 2
  have hz_sum : z₁ + z₂ = -b := by dsimp only [z₁, z₂]; ring
  have hz_mul : z₁ * z₂ = c := by dsimp only [z₁, z₂]; linear_combination -hs / 4
  have hcab : ca * b = u - 1 := mul_div_cancel₀ _ hca_ne
  have hcac : ca * c = -u * a := mul_div_cancel₀ _ hca_ne
  have hquad : ∀ z : ℂ, ca * (z - z₁) * (z - z₂) = u * (z - a) - z * (1 - ca * z) := fun z ↦ by
    calc ca * (z - z₁) * (z - z₂)
        = ca * z ^ 2 - ca * (z₁ + z₂) * z + ca * (z₁ * z₂) := by ring
      _ = ca * z ^ 2 + (ca * b) * z + ca * c := by rw [hz_sum, hz_mul]; ring
      _ = u * (z - a) - z * (1 - ca * z) := by rw [hcab, hcac]; ring
  have hnot_lt_one : ∀ w : ℂ, (w - z₁) * (w - z₂) = 0 → 1 ≤ ‖w‖ := fun w hw0 ↦ by
    by_contra! hw_lt
    have hden := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw_lt.le ha_lt
    have hq := hquad w; rw [mul_assoc, hw0, mul_zero] at hq
    refine hnofix w (mem_ball_zero_iff.mpr hw_lt) ?_
    rw [discAutMap_def]; change u * ((w - a) / (1 - ca * w)) = w
    rw [mul_div_assoc', div_eq_iff hden]; linear_combination -hq
  have hz_prod_norm : ‖z₁‖ * ‖z₂‖ = 1 := by
    rw [← norm_mul, hz_mul]; dsimp only [c, ca]
    rw [norm_div, norm_mul, norm_neg, hu_norm, one_mul, norm_conj,
      div_self (norm_ne_zero_iff.mpr ha_ne)]
  have hz₁_ge : 1 ≤ ‖z₁‖ := hnot_lt_one z₁ (by ring)
  have hz₂_ge : 1 ≤ ‖z₂‖ := hnot_lt_one z₂ (by ring)
  have hz₁_norm : ‖z₁‖ = 1 := le_antisymm (by nlinarith [hz_prod_norm, hz₁_ge, hz₂_ge]) hz₁_ge
  have hz₂_norm : ‖z₂‖ = 1 := le_antisymm (by nlinarith [hz_prod_norm, hz₁_ge, hz₂_ge]) hz₂_ge
  have hsub_gen : ∀ {r s : ℂ}, r + s = z₁ + z₂ → r * s = z₁ * z₂ →
      ∀ z ∈ ball (0 : ℂ) 1, discAutMap φ z - r = (z - r) * ((1 - ca * s) / (1 - ca * z)) :=
    fun {r s} hrs_sum hrs_mul z hz ↦ by
      have hden := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (mem_ball_zero_iff.mp hz).le ha_lt
      rw [discAutMap_def]
      change u * ((z - a) / (1 - ca * z)) - r = (z - r) * ((1 - ca * s) / (1 - ca * z))
      rw [mul_div_assoc', sub_eq_iff_eq_add, div_eq_iff hden, add_mul,
        ← mul_div_assoc, div_mul_cancel₀ _ hden]
      calc u * (z - a) = ca * (z - z₁) * (z - z₂) + z * (1 - ca * z) := by rw [hquad z]; ring
        _ = ca * (z ^ 2 - (z₁ + z₂) * z + z₁ * z₂) + z * (1 - ca * z) := by ring
        _ = ca * (z ^ 2 - (r + s) * z + r * s) + z * (1 - ca * z) := by rw [← hrs_sum, ← hrs_mul]
        _ = (z - r) * (1 - ca * s) + r * (1 - ca * z) := by ring
  have hsub₁ := hsub_gen rfl rfl
  have hsub₂ := hsub_gen (add_comm z₂ z₁) (mul_comm z₂ z₁)
  have hd₁_ne : 1 - ca * z₁ ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz₁_norm.le ha_lt
  by_cases heq12 : z₁ = z₂
  · refine ⟨z₁, mem_sphere_zero_iff_norm.mpr hz₁_norm, fun z hz ↦ ?_⟩
    let β : ℂ := -ca / (1 - ca * z₁)
    have hβ_pos : 0 < ‖β‖ := norm_pos_iff.mpr (div_ne_zero (neg_ne_zero.mpr hca_ne) hd₁_ne)
    have hit_inv : ∀ n : ℕ, ((discAutMap φ)^[n] z - z₁)⁻¹ = (z - z₁)⁻¹ + (n : ℂ) * β := by
      intro n; induction n with
      | zero => simp
      | succ k ih =>
        have hw := (mapsTo_discAutMap_ball φ).iterate k hz
        have hw_ne : (discAutMap φ)^[k] z - z₁ ≠ 0 := sub_ne_zero.mpr fun h ↦
          (mem_ball_zero_iff.mp hw).ne (h ▸ hz₁_norm)
        rw [Function.iterate_succ_apply', hsub₁ _ hw, ← heq12, ← mul_div_assoc, inv_div]
        have hstep : (1 - ca * (discAutMap φ)^[k] z) / (((discAutMap φ)^[k] z - z₁) *
            (1 - ca * z₁)) = ((discAutMap φ)^[k] z - z₁)⁻¹ + β := by
          dsimp only [β]
          rw [inv_eq_one_div (_ - z₁), div_add_div _ _ hw_ne hd₁_ne]; congr 1; ring
        rw [hstep, ih]; push_cast; ring
    have hnorm_atTop : Tendsto (fun n : ℕ ↦ ‖(z - z₁)⁻¹ + (n : ℂ) * β‖) atTop atTop := by
      rw [Filter.tendsto_atTop]; intro B
      obtain ⟨N, hN⟩ := exists_nat_gt ((B + ‖(z - z₁)⁻¹‖) / ‖β‖)
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn_mul : B + ‖(z - z₁)⁻¹‖ ≤ (n : ℝ) * ‖β‖ :=
        ((div_lt_iff₀ hβ_pos).mp (hN.trans_le (Nat.cast_le.mpr hn))).le
      have htri := norm_sub_norm_le ((n : ℂ) * β) (-(z - z₁)⁻¹)
      rw [sub_neg_eq_add, add_comm ((n : ℂ) * β), norm_neg, norm_mul, Complex.norm_natCast] at htri
      linarith
    have hinv_zero : Tendsto (fun n : ℕ ↦ ((z - z₁)⁻¹ + (n : ℂ) * β)⁻¹) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        ((tendsto_inv_atTop_zero.comp hnorm_atTop).congr fun _ ↦ (norm_inv _).symm)
    refine ((by simpa using tendsto_const_nhds.add hinv_zero :
      Tendsto (fun n : ℕ ↦ z₁ + ((z - z₁)⁻¹ + (n : ℂ) * β)⁻¹) atTop (𝓝 z₁))).congr fun n ↦ ?_
    rw [← hit_inv n, inv_inv, add_sub_cancel]
  · let d₁ : ℂ := 1 - ca * z₁; let d₂ : ℂ := 1 - ca * z₂
    have hd_prod : d₁ * d₂ = u * (1 - (‖a‖ : ℂ) ^ 2) := by
      calc d₁ * d₂ = 1 - ca * (z₁ + z₂) + ca * (ca * (z₁ * z₂)) := by dsimp only [d₁, d₂]; ring
        _ = 1 + (ca * b) + ca * (ca * c) := by rw [hz_sum, hz_mul]; ring
        _ = u - u * (ca * a) := by rw [hcab, hcac]; ring
        _ = u * (1 - (‖a‖ : ℂ) ^ 2) := by dsimp only [ca]; rw [Complex.conj_mul' a]; ring
    have hu_conj_d₁ : u * starRingEnd ℂ d₁ = d₁ := by
      have hz₁_ne : z₁ ≠ 0 := norm_ne_zero_iff.mp (hz₁_norm ▸ one_ne_zero)
      have hz₁_conj : starRingEnd ℂ z₁ * z₁ = 1 := by
        rw [Complex.conj_mul', hz₁_norm, ofReal_one, one_pow]
      apply mul_right_cancel₀ hz₁_ne
      have hq₁ := hquad z₁; rw [sub_self, mul_zero, zero_mul] at hq₁
      calc (u * starRingEnd ℂ d₁) * z₁
          = u * ((1 - a * starRingEnd ℂ z₁) * z₁) := by
            dsimp only [d₁, ca]; rw [map_sub, map_one, map_mul, Complex.conj_conj, mul_assoc]
        _ = u * z₁ - u * a * (starRingEnd ℂ z₁ * z₁) := by ring
        _ = u * (z₁ - a) := by rw [hz₁_conj]; ring
        _ = d₁ * z₁ := by dsimp only [d₁]; linear_combination -hq₁
    have hd₁_conj_d₂ : starRingEnd ℂ d₁ * d₂ = 1 - (‖a‖ : ℂ) ^ 2 :=
      mul_left_cancel₀ hu_ne (by rw [← mul_assoc, hu_conj_d₁, hd_prod])
    let lam : ℝ := (1 - ‖a‖ ^ 2) / ‖d₁‖ ^ 2
    have hlam_pos : 0 < lam := div_pos (by nlinarith [ha_lt, norm_nonneg a])
      (sq_pos_of_pos (norm_pos_iff.mpr hd₁_ne))
    have hlam_coe : (lam : ℂ) = d₂ / d₁ := by
      dsimp only [lam]; push_cast
      rw [← hd₁_conj_d₂, ← Complex.conj_mul' d₁,
        mul_div_mul_left _ _ (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _) |>.mpr hd₁_ne)]
    have hlam_ne_one : lam ≠ 1 := fun h1 ↦ heq12 <| by
      have hd_eq : d₂ = d₁ := (div_eq_one_iff_eq hd₁_ne).mp (hlam_coe.symm.trans (by simp [h1]))
      exact mul_left_cancel₀ hca_ne (by dsimp only [d₁, d₂] at hd_eq; linear_combination hd_eq)
    have hrat_it : ∀ (z : ℂ) (_ : z ∈ ball (0 : ℂ) 1) (n : ℕ),
        ((discAutMap φ)^[n] z - z₁) / ((discAutMap φ)^[n] z - z₂) =
          (lam : ℂ) ^ n * ((z - z₁) / (z - z₂)) := by
      intro z hz n; induction n with
      | zero => simp
      | succ k ih =>
        have hw := (mapsTo_discAutMap_ball φ).iterate k hz
        have hden := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
          (mem_ball_zero_iff.mp hw).le ha_lt
        rw [Function.iterate_succ_apply', hsub₁ _ hw, hsub₂ _ hw]
        change (((discAutMap φ)^[k] z - z₁) * (d₂ / (1 - ca * (discAutMap φ)^[k] z))) /
          (((discAutMap φ)^[k] z - z₂) * (d₁ / (1 - ca * (discAutMap φ)^[k] z))) = _
        rw [← mul_div_assoc, ← mul_div_assoc, div_div_div_cancel_right₀ hden,
          mul_div_mul_comm, ← hlam_coe, mul_comm _ (lam : ℂ), ih, pow_succ', mul_assoc]
    rcases lt_or_gt_of_ne hlam_ne_one with hlam_lt | hlam_gt
    · refine ⟨z₁, mem_sphere_zero_iff_norm.mpr hz₁_norm, fun z hz ↦
        tendsto_moebius_of_ratio_tendsto_zero (z₂ := z₂)
          (fun n h ↦ (mem_ball_zero_iff.mp ((mapsTo_discAutMap_ball φ).iterate n hz)).ne
            (h ▸ hz₂_norm)) ?_⟩
      have hpow0 : Tendsto (fun n : ℕ ↦ (lam : ℂ) ^ n) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr (by
          simpa only [norm_pow, Complex.norm_of_nonneg hlam_pos.le] using
            tendsto_pow_atTop_nhds_zero_of_lt_one hlam_pos.le hlam_lt)
      simpa only [zero_mul] using (hpow0.mul_const ((z - z₁) / (z - z₂))).congr fun n ↦
        (hrat_it z hz n).symm
    · refine ⟨z₂, mem_sphere_zero_iff_norm.mpr hz₂_norm, fun z hz ↦
        tendsto_moebius_of_ratio_tendsto_zero (z₂ := z₁)
          (fun n h ↦ (mem_ball_zero_iff.mp ((mapsTo_discAutMap_ball φ).iterate n hz)).ne
            (h ▸ hz₁_norm)) ?_⟩
      have hinv_pos : 0 ≤ lam⁻¹ := inv_nonneg.mpr hlam_pos.le
      have hpow0 : Tendsto (fun n : ℕ ↦ ((lam⁻¹ : ℝ) : ℂ) ^ n) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr (by
          simpa only [norm_pow, Complex.norm_of_nonneg hinv_pos] using
            tendsto_pow_atTop_nhds_zero_of_lt_one hinv_pos (inv_lt_one_of_one_lt₀ hlam_gt))
      refine ((hpow0.mul_const ((z - z₂) / (z - z₁))).congr fun n ↦ ?_).trans_eq (by rw [zero_mul])
      have h := (congrArg Inv.inv (hrat_it z hz n)).symm
      rwa [inv_div, mul_inv, inv_div, ← inv_pow, ← ofReal_inv] at h
private lemma hInfty_apply_iterate_discAutMap_of_smul
    {ψ : HInftyBanachAlg (ball (0 : ℂ) 1)} {φ : TauCeti.unitDiscAut} {α : Circle}
    (hα : hInftyCompAut φ ψ = (α : ℂ) • ψ) :
    ∀ (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1),
      ψ.1 ⟨(discAutMap φ)^[n] z, (mapsTo_discAutMap_ball φ).iterate n hz⟩ =
        (α : ℂ) ^ n * ψ.1 ⟨z, hz⟩
  | 0, z, hz => by simp
  | n + 1, z, hz => by
      have hstep : ∀ w : ball (0 : ℂ) 1,
          ψ.1 ⟨discAutMap φ w.1, mapsTo_discAutMap_ball φ w.2⟩ = (α : ℂ) * ψ.1 w := fun w ↦ by
        have h := congrArg (fun G : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ G.1 w) hα
        simpa using h
      have ih := hInfty_apply_iterate_discAutMap_of_smul hα n (mapsTo_discAutMap_ball φ hz)
      simp only [Function.iterate_succ_apply]
      rw [ih, hstep ⟨z, hz⟩, pow_succ, mul_assoc]
private lemma exists_fixedPt_ball_of_continuous_inner_smul
    {ψ : HInftyBanachAlg (ball (0 : ℂ) 1)} (hnc : ¬ ∃ c : ℂ, ψ = algebraMap ℂ _ c)
    (hcont : ∃ F : ℂ → ℂ, ContinuousOn F (closedBall (0 : ℂ) 1) ∧
      ∀ z : ball (0 : ℂ) 1, ψ.1 z = F z.1)
    {φ : TauCeti.unitDiscAut} {α : Circle} (hα : hInftyCompAut φ ψ = (α : ℂ) • ψ) :
    φ = 1 ∨ (φ ≠ 1 ∧ ∃ z ∈ ball (0 : ℂ) 1, discAutMap φ z = z) := by
  by_cases h1 : φ = 1
  · exact Or.inl h1
  · refine Or.inr ⟨h1, ?_⟩
    by_contra hnofix; push Not at hnofix
    obtain ⟨p, hp_sph, hconv⟩ := exists_sphere_tendsto_iterate_discAutMap_of_no_fixedPt hnofix
    rcases hcont with ⟨F, hF_cont, hF_eq⟩
    have hnorm_eq : ∀ z : ball (0 : ℂ) 1, ‖ψ.1 z‖ = ‖F p‖ := fun z ↦ by
      have hpath : Tendsto (fun n : ℕ ↦ (discAutMap φ)^[n] z.1) atTop
          (𝓝[closedBall (0 : ℂ) 1] p) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hconv z.1 z.2)
          (Eventually.of_forall fun n ↦
            ball_subset_closedBall ((mapsTo_discAutMap_ball φ).iterate n z.2))
      have hF_lim : Tendsto (fun n : ℕ ↦ ‖F ((discAutMap φ)^[n] z.1)‖) atTop (𝓝 ‖F p‖) :=
        ((hF_cont p (sphere_subset_closedBall hp_sph)).tendsto.comp hpath).norm
      have hconst_seq : (fun n : ℕ ↦ ‖F ((discAutMap φ)^[n] z.1)‖) = fun _ ↦ ‖ψ.1 z‖ := by
        funext n
        rw [← hF_eq ⟨(discAutMap φ)^[n] z.1, (mapsTo_discAutMap_ball φ).iterate n z.2⟩,
          hInfty_apply_iterate_discAutMap_of_smul hα n z.2, norm_mul, norm_pow,
          Circle.norm_coe, one_pow, one_mul]
      rw [hconst_seq] at hF_lim
      exact (tendsto_nhds_unique hF_lim tendsto_const_nhds).symm
    let z₀ : ball (0 : ℂ) 1 := ⟨0, mem_ball_self zero_lt_one⟩
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball ψ.2 z₀.2 fun w hw ↦ by
        change ‖bcfZeroExtend ψ.1 w‖ ≤ ‖bcfZeroExtend ψ.1 0‖
        rw [bcfZeroExtend_of_mem ψ.1 hw, bcfZeroExtend_of_mem ψ.1 z₀.2,
          hnorm_eq ⟨w, hw⟩, hnorm_eq z₀]
    refine hnc ⟨ψ.1 z₀, Subtype.ext <| BoundedContinuousFunction.ext fun w ↦ ?_⟩
    have hw := hconst w.2
    rw [bcfZeroExtend_of_mem ψ.1 w.2, bcfZeroExtend_of_mem ψ.1 z₀.2] at hw
    simpa [Algebra.algebraMap_eq_smul_one] using hw

/-- **Denjoy–Wolff elliptic rigidity for continuous inner functions**: if
$\psi \in H^\infty(\mathbb{D})$ is a nonconstant inner element that extends continuously to the
closed unit disc $\overline{B(0, 1)}$, then every algebra automorphism $T$ of $\psi H^\infty$ is
induced by a unique $\varphi \in \mathrm{Aut}(\mathbb{D})$, and $\varphi$ is either the identity or
an elliptic automorphism of $\mathbb{D}$ (having a fixed point in $B(0, 1)$). -/
theorem existsUnique_elliptic_discAut_of_continuous_inner_aut
    {ψ : HInftyBanachAlg (ball (0 : ℂ) 1)} (hψ : IsInnerElement ψ)
    (hnc : ¬ ∃ c : ℂ, ψ = algebraMap ℂ _ c)
    (hcont : ∃ F : ℂ → ℂ, ContinuousOn F (closedBall (0 : ℂ) 1) ∧
      ∀ z : ball (0 : ℂ) 1, ψ.1 z = F z.1)
    (T : hInftyPrincipalSubalgebra ψ ≃ₙₐ[ℂ] hInftyPrincipalSubalgebra ψ) :
    ∃! φ : TauCeti.unitDiscAut,
      (∀ f : hInftyPrincipalSubalgebra ψ,
        (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) = hInftyCompAut φ f.1) ∧
      (φ = 1 ∨ (φ ≠ 1 ∧ ∃ z ∈ ball (0 : ℂ) 1, discAutMap φ z = z)) := by
  have hψ0 : ψ ≠ 0 := fun h0 ↦ not_isInnerElement_zero (h0 ▸ hψ)
  obtain ⟨φ, hφ, huniq⟩ := existsUnique_discAut_of_hInftyPrincipalSubalgebra_aut hψ0 T
  obtain ⟨α, hα⟩ := exists_circle_smul_of_isInnerElement_aut hψ T
  rw [hφ ⟨ψ, self_mem_hInftyPrincipalSubalgebra ψ⟩] at hα
  exact ⟨φ, ⟨hφ, exists_fixedPt_ball_of_continuous_inner_smul hnc hcont hα⟩,
    fun η ⟨hη, _⟩ ↦ huniq η hη⟩

/-- Specialization of Denjoy–Wolff elliptic rigidity to $\psi H^\infty$ where $\psi$ is the
$H^\infty(\mathbb{D})$ restriction of a nonconstant inner element of the disc algebra
$A(\mathbb{D})$. -/
theorem existsUnique_elliptic_discAut_of_diskAlgebra_inner_hInfty_aut
    {ψ : DiskAlgebra} (hψ : IsInnerElement (diskAlgebraToHInfty ψ))
    (hnc : ¬ ∃ c : ℂ, ψ = algebraMap ℂ _ c)
    (T : hInftyPrincipalSubalgebra (diskAlgebraToHInfty ψ) ≃ₙₐ[ℂ]
      hInftyPrincipalSubalgebra (diskAlgebraToHInfty ψ)) :
    ∃! φ : TauCeti.unitDiscAut,
      (∀ f : hInftyPrincipalSubalgebra (diskAlgebraToHInfty ψ),
        (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) = hInftyCompAut φ f.1) ∧
      (φ = 1 ∨ (φ ≠ 1 ∧ ∃ z ∈ ball (0 : ℂ) 1, discAutMap φ z = z)) := by
  refine existsUnique_elliptic_discAut_of_continuous_inner_aut hψ
    (fun ⟨c, hc⟩ ↦ hnc ⟨c, diskAlgebraToHInfty_injective (hc.trans (AlgHom.commutes _ c).symm)⟩)
    ⟨diskZeroExtend ψ.1, continuousOn_diskZeroExtend ψ.1, fun z ↦ ?_⟩ T
  rw [coe_diskAlgebraToHInfty_apply, diskZeroExtend_of_mem ψ.1 (ball_subset_closedBall z.2)]

/-- Disc-algebra counterpart of Denjoy–Wolff elliptic rigidity on $\psi A(\mathbb{D})$: if
$\psi \in A(\mathbb{D})$ is nonconstant and inner in $H^\infty(\mathbb{D})$, then every algebra
automorphism $T$ of $\psi A(\mathbb{D})$ is induced by a unique $\varphi \in
\mathrm{Aut}(\mathbb{D})$ equal to $1$ or an elliptic automorphism of $\mathbb{D}$. -/
theorem existsUnique_elliptic_discAut_of_diskAlgebra_inner_aut
    {ψ : DiskAlgebra} (hψ : IsInnerElement (diskAlgebraToHInfty ψ))
    (hnc : ¬ ∃ c : ℂ, ψ = algebraMap ℂ _ c)
    (T : diskAlgebraPrincipalSubalgebra ψ ≃ₙₐ[ℂ] diskAlgebraPrincipalSubalgebra ψ) :
    ∃! φ : TauCeti.unitDiscAut,
      (∀ f : diskAlgebraPrincipalSubalgebra ψ,
        (T f : DiskAlgebra) = diskAlgebraCompAut φ f.1) ∧
      (φ = 1 ∨ (φ ≠ 1 ∧ ∃ z ∈ ball (0 : ℂ) 1, discAutMap φ z = z)) := by
  have hψ0 : ψ ≠ 0 := fun h0 ↦ not_isInnerElement_zero (by simpa [h0] using hψ)
  obtain ⟨φ, hφ, huniq⟩ := existsUnique_discAut_of_diskAlgebraPrincipalSubalgebra_aut hψ0 T
  obtain ⟨g, hg, hψφ⟩ := exists_isUnit_of_diskAlgebraPrincipalSubalgebra_aut ψ T
  rw [hφ ⟨ψ, self_mem_diskAlgebraPrincipalSubalgebra ψ⟩] at hψφ
  have hψφ_h : hInftyCompAut φ (diskAlgebraToHInfty ψ) =
      diskAlgebraToHInfty ψ * diskAlgebraToHInfty g := by
    rw [← diskAlgebraToHInfty_diskAlgebraCompAut, hψφ, map_mul]
  have hg_unit : IsUnit (diskAlgebraToHInfty g) := hg.map diskAlgebraToHInfty.toRingHom.toMonoidHom
  obtain ⟨α, hα_g⟩ := eq_circle_algebraMap_of_isUnit_of_isInnerElement_mul hψ hg_unit
    (hψφ_h ▸ (isInnerElement_hInftyCompAut_iff φ _).mpr hψ)
  have hα : hInftyCompAut φ (diskAlgebraToHInfty ψ) = (α : ℂ) • diskAlgebraToHInfty ψ := by
    rw [hψφ_h, hα_g, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  exact ⟨φ, ⟨hφ, exists_fixedPt_ball_of_continuous_inner_smul
    (fun ⟨c, hc⟩ ↦ hnc ⟨c, diskAlgebraToHInfty_injective (hc.trans (AlgHom.commutes _ c).symm)⟩)
    ⟨diskZeroExtend ψ.1, continuousOn_diskZeroExtend ψ.1, fun z ↦ by
      rw [coe_diskAlgebraToHInfty_apply, diskZeroExtend_of_mem ψ.1 (ball_subset_closedBall z.2)]⟩
    hα⟩, fun η ⟨hη, _⟩ ↦ huniq η hη⟩
end EllipticRigidity
/-! ### 3. Atomic singular inner subalgebras -/
section AtomicSingularInner
private lemma exists_nonUnitalAlgEquiv_hInftyPrincipal_iff_bijOn
    (ψ : HInftyBanachAlg (ball (0 : ℂ) 1))
    (T : hInftyPrincipalSubalgebra ψ → hInftyPrincipalSubalgebra ψ) :
    (∃ e : hInftyPrincipalSubalgebra ψ ≃ₙₐ[ℂ] hInftyPrincipalSubalgebra ψ, ⇑e = T) ↔
      ∃ φ : TauCeti.unitDiscAut,
        BijOn (hInftyCompAut φ) (hInftyPrincipalSubalgebra ψ) (hInftyPrincipalSubalgebra ψ) ∧
          ∀ f : hInftyPrincipalSubalgebra ψ,
            (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) = hInftyCompAut φ f.1 := by
  rw [exists_nonUnitalAlgEquiv_hInftyPrincipalSubalgebra_eq_iff]
  exact exists_congr fun φ ↦ and_congr_left fun _ ↦
    (bijOn_hInftyCompAut_hInftyPrincipalSubalgebra_iff ψ φ).symm
private lemma re_add_div_sub_eq_normSq_sub (z w : ℂ) :
    ((z + w) / (z - w)).re =
      (Complex.normSq z - Complex.normSq w) / Complex.normSq (z - w) := by
  rw [Complex.div_re, ← add_div]; congr 1
  simp only [Complex.normSq_apply, add_re, add_im, sub_re, sub_im]; ring
private lemma discRotation_one' : discRotation 1 = 1 :=
  discAutMap_eqOn_ball_iff.mp fun _ _ ↦ by simp
private lemma discRotation_mul' (u v : Circle) :
    discRotation (u * v) = discRotation u * discRotation v :=
  discAutMap_eqOn_ball_iff.mp fun _ hz ↦ by
    rw [discAutMap_mul_of_mem_ball _ _ hz, discAutMap_discRotation, discAutMap_discRotation,
      discAutMap_discRotation, Circle.coe_mul, mul_assoc]
private lemma discRotation_inv' (u : Circle) : (discRotation u)⁻¹ = discRotation u⁻¹ :=
  mul_left_cancel (a := discRotation u) <| by
    rw [mul_inv_cancel, ← discRotation_mul', mul_inv_cancel, discRotation_one']
private lemma ae_toCircle_ne {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) :
    ∀ᵐ t : UnitAddCircle ∂(volume : Measure UnitAddCircle), (AddCircle.toCircle t : ℂ) ≠ w := by
  let e := AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)
  let t₀ : UnitAddCircle := e.symm ⟨w, hw⟩
  have hnull : (volume : Measure UnitAddCircle) (closedBall t₀ 0) = 0 := by
    rw [AddCircle.volume_closedBall]; simp
  refine ae_iff.mpr (measure_mono_null (fun t ht ↦ ?_) hnull)
  have heq : e t = ⟨w, hw⟩ := by
    dsimp only [e]; rw [AddCircle.homeomorphCircle_apply]; exact Subtype.ext (not_not.mp ht)
  have ht0 : t = t₀ := by dsimp only [t₀]; rw [← heq, e.symm_apply_apply]
  simp [ht0]
private lemma norm_exp_mul_cayley_le_one {α : ℝ} (hα : 0 < α) {w z : ℂ}
    (hw_norm : ‖w‖ = 1) (hz : z ∈ ball (0 : ℂ) 1) :
    ‖Complex.exp ((α : ℂ) * ((z + w) / (z - w)))‖ ≤ 1 := by
  rw [Complex.norm_exp, Complex.re_ofReal_mul, re_add_div_sub_eq_normSq_sub,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hw_norm, one_pow, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonneg_of_nonpos hα.le (div_nonpos_of_nonpos_of_nonneg
    (by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]) (Complex.normSq_nonneg _))

/-- For $\alpha > 0$ and $w \in \partial B(0, 1)$, the atomic singular inner function
$z \mapsto \exp(\alpha \frac{z + w}{z - w})$ is bounded and holomorphic on $B(0, 1)$. -/
theorem isBoundedHolomorphicOn_rotatedAtomicSingular {α : ℝ} (hα : 0 < α) {w : ℂ}
    (hw : w ∈ sphere (0 : ℂ) 1) :
    IsBoundedHolomorphicOn (ball (0 : ℂ) 1)
      (fun z ↦ Complex.exp ((α : ℂ) * ((z + w) / (z - w)))) := by
  have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  exact ⟨(((differentiableOn_id.add (differentiableOn_const w)).div
      (differentiableOn_id.sub (differentiableOn_const w)) fun z hz ↦
        sub_ne_zero.mpr fun h : z = w ↦ (mem_ball_zero_iff.mp hz).ne (by rw [h, hw_norm])).const_mul
          (α : ℂ)).cexp,
    1, zero_le_one, fun _ hz ↦ norm_exp_mul_cayley_le_one hα hw_norm hz⟩

/-- Bundled atomic singular inner element $\psi_{\alpha, w}(z) = \exp(\alpha \frac{z + w}{z - w})$
in $H^\infty(\mathbb{D})$ for $\alpha > 0$ and $w \in \partial B(0, 1)$. -/
noncomputable def rotatedAtomicSingularHInfty (α : ℝ) (hα : 0 < α) {w : ℂ}
    (hw : w ∈ sphere (0 : ℂ) 1) : HInftyBanachAlg (ball (0 : ℂ) 1) :=
  toHInftyBanachAlg (isBoundedHolomorphicOn_rotatedAtomicSingular hα hw)
/-- Definitional unfolding of `rotatedAtomicSingularHInfty`. -/
theorem rotatedAtomicSingularHInfty_def (α : ℝ) (hα : 0 < α) {w : ℂ}
    (hw : w ∈ sphere (0 : ℂ) 1) : rotatedAtomicSingularHInfty α hα hw =
      toHInftyBanachAlg (isBoundedHolomorphicOn_rotatedAtomicSingular hα hw) := rfl
@[simp, grind =]
theorem coe_rotatedAtomicSingularHInfty_apply (α : ℝ) (hα : 0 < α) {w : ℂ}
    (hw : w ∈ sphere (0 : ℂ) 1) (z : ball (0 : ℂ) 1) :
    (rotatedAtomicSingularHInfty α hα hw).1 z =
      Complex.exp ((α : ℂ) * ((z.1 + w) / (z.1 - w))) := rfl

/-- Every atomic singular function $\exp(\alpha \frac{z + w}{z - w})$ ($\alpha > 0$,
$w \in \partial B(0, 1)$) is an inner element of $H^\infty(\mathbb{D})$. -/
theorem isInnerElement_rotatedAtomicSingularHInfty (α : ℝ) (hα : 0 < α) {w : ℂ}
    (hw : w ∈ sphere (0 : ℂ) 1) : IsInnerElement (rotatedAtomicSingularHInfty α hα hw) := by
  have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  refine ⟨(BoundedContinuousFunction.norm_le zero_le_one).mpr fun z ↦
      norm_exp_mul_cayley_le_one hα hw_norm z.2, ?_⟩
  filter_upwards [ae_toCircle_ne hw] with t hne
  refine ⟨_, hasRadialBoundaryLimitAt_toHInftyBanachAlg_of_continuousAt
      (isBoundedHolomorphicOn_rotatedAtomicSingular hα hw)
      ((((continuousAt_id.add continuousAt_const).div
        (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hne)).const_mul _).cexp), ?_⟩
  rw [Complex.norm_exp, Complex.re_ofReal_mul, re_add_div_sub_eq_normSq_sub,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Circle.norm_coe, hw_norm, sub_self,
    zero_div, mul_zero, Real.exp_zero]

/-- Bundled atomic singular inner element $\psi_\alpha(z) = \exp(\alpha \frac{z + 1}{z - 1})$ in
$H^\infty(\mathbb{D})$ with boundary singularity at $1$ ($\alpha > 0$). -/
noncomputable def atomicSingularHInfty (α : ℝ) (hα : 0 < α) : HInftyBanachAlg (ball (0 : ℂ) 1) :=
  rotatedAtomicSingularHInfty α hα (by simp : (1 : ℂ) ∈ sphere (0 : ℂ) 1)
/-- Definitional unfolding of `atomicSingularHInfty`. -/
theorem atomicSingularHInfty_def (α : ℝ) (hα : 0 < α) : atomicSingularHInfty α hα =
    rotatedAtomicSingularHInfty α hα (by simp : (1 : ℂ) ∈ sphere (0 : ℂ) 1) := rfl
@[simp, grind =]
theorem coe_atomicSingularHInfty_apply (α : ℝ) (hα : 0 < α) (z : ball (0 : ℂ) 1) :
    (atomicSingularHInfty α hα).1 z = Complex.exp ((α : ℂ) * ((z.1 + 1) / (z.1 - 1))) := rfl

/-- For every $\alpha > 0$, `atomicSingularHInfty α hα` is an inner element of
$H^\infty(\mathbb{D})$. -/
theorem isInnerElement_atomicSingularHInfty (α : ℝ) (hα : 0 < α) :
    IsInnerElement (atomicSingularHInfty α hα) :=
  isInnerElement_rotatedAtomicSingularHInfty α hα (by simp : (1 : ℂ) ∈ sphere (0 : ℂ) 1)
private lemma eqOn_const_of_re_eq_zero {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (ball (0 : ℂ) 1))
    (hre : ∀ z ∈ ball (0 : ℂ) 1, (H z).re = 0) :
    ∃ ζ : ℝ, ∀ z ∈ ball (0 : ℂ) 1, H z = I * (ζ : ℂ) := by
  let g : ℂ → ℂ := fun z ↦ Complex.exp (H z)
  have hg_norm : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ = 1 := fun z hz ↦ by
    dsimp only [g]; rw [Complex.norm_exp, hre z hz, Real.exp_zero]
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hg_const := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hH.cexp h0 fun w hw ↦ by
      change ‖g w‖ ≤ ‖g 0‖; rw [hg_norm w hw, hg_norm 0 h0]
  have hH_const : ∀ z ∈ ball (0 : ℂ) 1, H z = H 0 := fun z hz ↦
    (convex_ball (0 : ℂ) 1).is_const_of_fderivWithin_eq_zero hH
      (fun w hw ↦ by
        have hdH := (hH.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
        have hd_const := (hasDerivAt_const w (g 0)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun u hu ↦ hg_const hu)
        rw [(mul_eq_zero.mp (hdH.cexp.unique hd_const)).resolve_left (Complex.exp_ne_zero _)] at hdH
        rw [fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffWithinAt hw) hdH.differentiableAt,
          hdH.hasFDerivAt.fderiv]; ext; simp) hz h0
  refine ⟨(H 0).im, fun z hz ↦ (hH_const z hz).trans ?_⟩
  apply Complex.ext <;> simp [hre 0 h0]
private lemma unitDisc_sub_one_ne_zero (a : Complex.UnitDisc) : (a : ℂ) - 1 ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ a.norm_lt_one.ne (by rw [h]; exact norm_one)
private lemma two_add_I_mul_ne_zero (ζ : ℝ) : (2 : ℂ) + I * (ζ : ℂ) ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h; norm_num [Complex.add_re, Complex.mul_re] at hre
private lemma two_sub_I_mul_ne_zero (ζ : ℝ) : (2 : ℂ) - I * (ζ : ℂ) ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h; norm_num [Complex.sub_re, Complex.mul_re] at hre

/-- For any $\zeta \in \mathbb{R}$, the parameter $i \zeta / (2 + i \zeta)$ lies strictly inside
the open unit disc $B(0, 1)$. -/
theorem norm_parabolicParam_lt_one (ζ : ℝ) :
    ‖(I * (ζ : ℂ)) / (2 + I * (ζ : ℂ))‖ < 1 := by
  have hsq : ‖(2 : ℂ) + I * (ζ : ℂ)‖ ^ 2 = 4 + ζ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num; ring
  have hpos : 0 < ‖(2 : ℂ) + I * (ζ : ℂ)‖ := by
    nlinarith [hsq, sq_nonneg ζ, norm_nonneg ((2 : ℂ) + I * (ζ : ℂ))]
  rw [norm_div, div_lt_one hpos, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  nlinarith [hsq, sq_abs ζ, abs_nonneg ζ, hpos]

/-- One-parameter parabolic subgroup $\varphi_\zeta \in \mathrm{Aut}(\mathbb{D})$ ($\zeta \in
\mathbb{R}$) fixing $1 \in \partial\mathbb{D}$ with $\varphi_\zeta'(1) = 1$, given on
$\overline{B(0, 1)}$ by $\varphi_\zeta(z) = 1 + \frac{2(z - 1)}{2 + i \zeta (z - 1)}$. -/
noncomputable def parabolicOneDiscAut (ζ : ℝ) : TauCeti.unitDiscAut :=
  boundaryFixedOneDiscAut <|
    Complex.UnitDisc.mk ((I * (ζ : ℂ)) / (2 + I * (ζ : ℂ))) (norm_parabolicParam_lt_one ζ)
/-- Definitional unfolding of `parabolicOneDiscAut`. -/
theorem parabolicOneDiscAut_def (ζ : ℝ) : parabolicOneDiscAut ζ = boundaryFixedOneDiscAut
    (Complex.UnitDisc.mk ((I * (ζ : ℂ)) / (2 + I * (ζ : ℂ))) (norm_parabolicParam_lt_one ζ)) := rfl
private lemma parabolic_den_ne_zero_of_mem_closedBall (ζ : ℝ) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    (2 : ℂ) + I * (ζ : ℂ) * (z - 1) ≠ 0 := fun h ↦ by
  have hre : 2 - ζ * z.im = 0 := by
    have hr := congrArg Complex.re h
    norm_num [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.mul_im,
      Complex.sub_im] at hr; linarith
  have him : ζ * (z.re - 1) = 0 := by
    have hi := congrArg Complex.im h
    simp only [add_im, mul_im, mul_re, sub_re, sub_im, I_re, I_im, ofReal_re, ofReal_im,
      one_re, one_im, zero_im, im_ofNat] at hi; linarith
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by norm_num [h0] at hre
  have hzim : z.im ≠ 0 := fun h0 ↦ by norm_num [h0] at hre
  have hzre : z.re = 1 := sub_eq_zero.mp ((mul_eq_zero.mp him).resolve_left hζ_ne)
  have h2 : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  nlinarith [mem_closedBall_zero_iff.mp hz, norm_nonneg z, sq_pos_of_ne_zero hzim]

/-- Explicit planar formula $\varphi_\zeta(z) = 1 + \frac{2(z - 1)}{2 + i \zeta (z - 1)}$ for
`parabolicOneDiscAut ζ` on the closed unit disc $\overline{B(0, 1)}$. -/
theorem discAutMap_parabolicOneDiscAut_of_mem_closedBall (ζ : ℝ) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    discAutMap (parabolicOneDiscAut ζ) z =
      1 + 2 * (z - 1) / (2 + I * (ζ : ℂ) * (z - 1)) := by
  rw [parabolicOneDiscAut_def, discAutMap_boundaryFixedOneDiscAut, Complex.UnitDisc.coe_mk]
  set a : ℂ := (I * (ζ : ℂ)) / (2 + I * (ζ : ℂ))
  have hd_p := two_add_I_mul_ne_zero ζ; have hd_m := two_sub_I_mul_ne_zero ζ
  have hd_z := parabolic_den_ne_zero_of_mem_closedBall ζ hz
  have hca : starRingEnd ℂ a = (-I * (ζ : ℂ)) / (2 - I * (ζ : ℂ)) := by
    dsimp only [a]; rw [map_div₀, map_add, map_mul, map_ofNat, conj_I, conj_ofReal]; ring
  have ha_sub : a - 1 = -2 / (2 + I * (ζ : ℂ)) := by
    dsimp only [a]; rw [div_sub_one hd_p]; congr 1; ring
  have hca_sub : starRingEnd ℂ (a - 1) = -2 / (2 - I * (ζ : ℂ)) := by
    rw [map_sub, map_one, hca, div_sub_one hd_m]; congr 1; ring
  have hu_eq : starRingEnd ℂ (a - 1) / (a - 1) = (2 + I * (ζ : ℂ)) / (2 - I * (ζ : ℂ)) := by
    rw [hca_sub, ha_sub]; field_simp [hd_p, hd_m]
  have hnum_z : z - a = ((2 + I * (ζ : ℂ)) * z - I * (ζ : ℂ)) / (2 + I * (ζ : ℂ)) := by
    dsimp only [a]; rw [sub_div' hd_p]; congr 1; ring
  have hden_z : 1 - starRingEnd ℂ a * z =
      (2 + I * (ζ : ℂ) * (z - 1)) / (2 - I * (ζ : ℂ)) := by
    rw [hca, div_mul_eq_mul_div, one_sub_div hd_m]; congr 1; ring
  rw [hu_eq, hnum_z, hden_z]; field_simp [hd_p, hd_m, hd_z]; ring
@[simp, grind =]
theorem parabolicOneDiscAut_zero : parabolicOneDiscAut 0 = 1 := by
  rw [← discAutMap_eqOn_closedBall_iff]; intro z hz
  rw [discAutMap_parabolicOneDiscAut_of_mem_closedBall 0 hz, discAutMap_one]; norm_num

/-- `parabolicOneDiscAut` is injective on $\mathbb{R}$. -/
theorem parabolicOneDiscAut_injective : Function.Injective parabolicOneDiscAut := by
  intro ζ₁ ζ₂ h
  have h0 := congrArg (fun φ ↦ discAutMap φ 0) h
  simp only [discAutMap_parabolicOneDiscAut_of_mem_closedBall _ (mem_closedBall_self zero_le_one)]
    at h0
  have hdiv := (div_eq_div_iff
    (parabolic_den_ne_zero_of_mem_closedBall ζ₁ (mem_closedBall_self zero_le_one))
    (parabolic_den_ne_zero_of_mem_closedBall ζ₂ (mem_closedBall_self zero_le_one))).mp
    (add_left_cancel h0)
  have him := congrArg Complex.im hdiv
  norm_num [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re] at him; linarith
@[simp, grind =]
theorem parabolicOneDiscAut_eq_iff {ζ₁ ζ₂ : ℝ} :
    parabolicOneDiscAut ζ₁ = parabolicOneDiscAut ζ₂ ↔ ζ₁ = ζ₂ :=
  parabolicOneDiscAut_injective.eq_iff
@[simp, grind =]
theorem discAutMap_parabolicOneDiscAut_one (ζ : ℝ) :
    discAutMap (parabolicOneDiscAut ζ) 1 = 1 := by
  rw [discAutMap_parabolicOneDiscAut_of_mem_closedBall ζ (by simp)]; simp
private lemma cayley_parabolicOneDiscAut_of_mem_ball (ζ : ℝ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (discAutMap (parabolicOneDiscAut ζ) z + 1) / (discAutMap (parabolicOneDiscAut ζ) z - 1) =
      (z + 1) / (z - 1) + I * (ζ : ℂ) := by
  have hz_ne : z - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦
    (mem_ball_zero_iff.mp hz).ne (by rw [h]; exact norm_one)
  have hd_z := parabolic_den_ne_zero_of_mem_closedBall ζ (ball_subset_closedBall hz)
  have hnum : discAutMap (parabolicOneDiscAut ζ) z + 1 =
      2 * (z + 1 + I * (ζ : ℂ) * (z - 1)) / (2 + I * (ζ : ℂ) * (z - 1)) := by
    rw [discAutMap_parabolicOneDiscAut_of_mem_closedBall ζ (ball_subset_closedBall hz),
      eq_div_iff hd_z, add_mul, add_mul, div_mul_cancel₀ _ hd_z]; ring
  have hden : discAutMap (parabolicOneDiscAut ζ) z - 1 =
      2 * (z - 1) / (2 + I * (ζ : ℂ) * (z - 1)) := by
    rw [discAutMap_parabolicOneDiscAut_of_mem_closedBall ζ (ball_subset_closedBall hz)]; ring
  rw [hnum, hden, div_div_div_cancel_right₀ hd_z, mul_div_mul_left _ _ two_ne_zero,
    add_div (z + 1), mul_div_cancel_right₀ _ hz_ne]
private lemma eventuallyEq_nhds_of_analyticAt_of_eqOn_ball {f₁ f₂ : ℂ → ℂ} {z₀ : ℂ}
    (hz₀_cl : z₀ ∈ closedBall (0 : ℂ) 1) (hf₁ : AnalyticAt ℂ f₁ z₀) (hf₂ : AnalyticAt ℂ f₂ z₀)
    (heq : EqOn f₁ f₂ (ball (0 : ℂ) 1)) :
    f₁ =ᶠ[𝓝 z₀] f₂ := by
  by_cases hz₀ : z₀ ∈ ball (0 : ℂ) 1
  · exact Filter.eventually_of_mem (isOpen_ball.mem_nhds hz₀) heq
  · have hz₀_norm : ‖z₀‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hz₀_cl)
      (not_lt.mp (mt mem_ball_zero_iff.mpr hz₀))
    let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    have hr_pos : ∀ n, 0 < r n := fun n ↦ by
      have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      dsimp only [r]; linarith
    have hr_lt : ∀ n, r n < 1 := fun n ↦ sub_lt_self 1 (by positivity)
    let x : ℕ → ℂ := fun n ↦ (r n : ℂ) * z₀
    have hx_ball : ∀ n, x n ∈ ball (0 : ℂ) 1 := fun n ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hr_pos n).le, hz₀_norm, mul_one]
      exact hr_lt n
    have hx_ne : ∀ n, x n ≠ z₀ := fun n h ↦ by
      have hn := congrArg norm h
      rw [norm_mul, Complex.norm_of_nonneg (hr_pos n).le, hz₀_norm, mul_one] at hn
      exact (hr_lt n).ne hn
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
        fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    have hr_lim : Tendsto r atTop (𝓝 1) := by
      simpa [r] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    exact (hf₁.frequently_eq_iff_eventually_eq hf₂).mp <|
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [x] using (continuous_ofReal.continuousAt.tendsto.comp hr_lim).mul_const z₀)
        (Eventually.of_forall hx_ne)).frequently (Frequently.of_forall fun n ↦ heq (hx_ball n))

/-- A disc automorphism $\varphi \in \mathrm{Aut}(\mathbb{D})$ satisfies $\varphi(1) = 1$ and
$\varphi'(1) = 1$ if and only if $\varphi = \mathrm{parabolicOneDiscAut}\,\zeta$ for some
$\zeta \in \mathbb{R}$. -/
theorem discAutMap_one_and_deriv_one_iff_exists_parabolicOneDiscAut (φ : TauCeti.unitDiscAut) :
    (discAutMap φ 1 = 1 ∧ deriv (discAutMap φ) 1 = 1) ↔
      ∃ ζ : ℝ, φ = parabolicOneDiscAut ζ := by
  refine ⟨fun ⟨h1, hderiv⟩ ↦ ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := (discAutMap_one_eq_one_iff φ).mp h1
    have ha1_ne : (a : ℂ) - 1 ≠ 0 := unitDisc_sub_one_ne_zero a
    have hd_hd := hasDerivAt_discAutMap_of_mem_closedBall (boundaryFixedOneDiscAut a)
      (by simp : (1 : ℂ) ∈ closedBall (0 : ℂ) 1)
    have hpar : TauCeti.unitDiscAutEquivProd (boundaryFixedOneDiscAut a) =
        (⟨starRingEnd ℂ ((a : ℂ) - 1) / ((a : ℂ) - 1), mem_sphere_zero_iff_norm.mpr <| by
          rw [norm_div, norm_conj, div_self (norm_ne_zero_iff.mpr ha1_ne)]⟩,
          a) := TauCeti.unitDiscAutEquivProd_eq_iff.mpr rfl
    rw [hpar] at hd_hd
    have hderiv_val := hd_hd.deriv; rw [hderiv] at hderiv_val; dsimp only at hderiv_val
    have ha_lt : ‖(a : ℂ)‖ < 1 := a.norm_lt_one
    have h1ca_ne : 1 - starRingEnd ℂ (a : ℂ) ≠ 0 := by
      simpa using TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one norm_one.le ha_lt
    have heq_conj : (1 : ℂ) - starRingEnd ℂ (a : ℂ) * (a : ℂ) =
        (1 - (a : ℂ)) * (1 - starRingEnd ℂ (a : ℂ)) := by
      have h1' := hderiv_val.symm
      rw [mul_one, map_sub, map_one,
        show starRingEnd ℂ (a : ℂ) - 1 = -(1 - starRingEnd ℂ (a : ℂ)) by ring,
        show (a : ℂ) - 1 = -(1 - (a : ℂ)) by ring] at h1'
      have h1a_ne : (1 : ℂ) - (a : ℂ) ≠ 0 := fun h ↦ ha1_ne (by linear_combination -h)
      field_simp [h1a_ne, h1ca_ne] at h1'; linear_combination h1'
    have hre_eq : (a : ℂ).re = (a : ℂ).re ^ 2 + (a : ℂ).im ^ 2 := by
      have hre := congrArg Complex.re heq_conj
      simp only [sub_re, one_re, mul_re, conj_re, conj_im, neg_mul, sub_neg_eq_add,
        sub_im, one_im, zero_sub] at hre; linarith
    have h1x_ne : 1 - (a : ℂ).re ≠ 0 :=
      sub_ne_zero.mpr ((Complex.re_le_norm _).trans_lt ha_lt).ne'
    let ζ : ℝ := 2 * (a : ℂ).im / (1 - (a : ℂ).re)
    refine ⟨ζ, ?_⟩
    rw [parabolicOneDiscAut_def, boundaryFixedOneDiscAut_eq_iff]
    apply Complex.UnitDisc.coe_injective
    rw [Complex.UnitDisc.coe_mk, eq_div_iff (two_add_I_mul_ne_zero ζ)]
    apply Complex.ext
    · have lhs_re : ((a : ℂ) * (2 + I * (ζ : ℂ))).re = 2 * (a : ℂ).re - (a : ℂ).im * ζ := by
        norm_num [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im]; ring
      rw [lhs_re, show (I * (ζ : ℂ)).re = 0 by norm_num [Complex.mul_re]]
      dsimp only [ζ]; field_simp [h1x_ne]; nlinarith [hre_eq]
    · have lhs_im : ((a : ℂ) * (2 + I * (ζ : ℂ))).im = (a : ℂ).re * ζ + 2 * (a : ℂ).im := by
        norm_num [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re]; ring
      rw [lhs_im, show (I * (ζ : ℂ)).im = ζ by norm_num [Complex.mul_im]]
      dsimp only [ζ]; field_simp [h1x_ne]; ring
  · rintro ⟨ζ, rfl⟩
    refine ⟨discAutMap_parabolicOneDiscAut_one ζ, ?_⟩
    let g : ℂ → ℂ := fun z ↦ 1 + 2 * (z - 1) / (2 + I * (ζ : ℂ) * (z - 1))
    have hg_an : AnalyticAt ℂ g 1 := analyticAt_const.add <|
      (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).div
        (analyticAt_const.add (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)))
        (by norm_num)
    rw [(eventuallyEq_nhds_of_analyticAt_of_eqOn_ball (by simp)
      (analyticOnNhd_discAutMap_closedBall (parabolicOneDiscAut ζ) 1 (by simp)) hg_an
      fun z hz ↦ discAutMap_parabolicOneDiscAut_of_mem_closedBall ζ
        (ball_subset_closedBall hz)).deriv_eq]
    have hsub : HasDerivAt (fun z : ℂ ↦ z - 1) 1 1 := (hasDerivAt_id (1 : ℂ)).sub_const 1
    have hdg : HasDerivAt g
        (((2 * (1 : ℂ)) * (2 + I * (ζ : ℂ) * ((1 : ℂ) - 1)) -
          2 * ((1 : ℂ) - 1) * (I * (ζ : ℂ) * 1)) /
          (2 + I * (ζ : ℂ) * ((1 : ℂ) - 1)) ^ 2) 1 :=
      ((hsub.const_mul 2).div ((hsub.const_mul (I * (ζ : ℂ))).const_add 2)
        (by norm_num)).const_add 1
    rw [hdg.deriv]; norm_num

/-- **Explicit parabolic automorphism criterion for $\exp(\alpha \frac{z + 1}{z - 1}) H^\infty$**:
for any $\alpha > 0$ and $\varphi \in \mathrm{Aut}(\mathbb{D})$, $C_\varphi$ restricts to an
automorphism of $\exp(\alpha \frac{z + 1}{z - 1}) H^\infty$ if and only if
$\varphi = \mathrm{parabolicOneDiscAut}\,\zeta$ for some $\zeta \in \mathbb{R}$. -/
theorem bijOn_hInftyCompAut_atomicSingularHInfty_iff {α : ℝ} (hα : 0 < α)
    (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ) (hInftyPrincipalSubalgebra (atomicSingularHInfty α hα))
      (hInftyPrincipalSubalgebra (atomicSingularHInfty α hα)) ↔
      ∃ ζ : ℝ, φ = parabolicOneDiscAut ζ := by
  rw [bijOn_hInftyCompAut_of_isInnerElement_iff (isInnerElement_atomicSingularHInfty α hα)]
  refine ⟨fun ⟨β, hβ⟩ ↦ ?_, fun ⟨ζ, hφ⟩ ↦ ?_⟩
  · let H : ℂ → ℂ := fun z ↦
      (discAutMap φ z + 1) / (discAutMap φ z - 1) - (z + 1) / (z - 1)
    have hH_diff : DifferentiableOn ℂ H (ball (0 : ℂ) 1) :=
      (((differentiableOn_discAutMap_ball φ).add (differentiableOn_const 1)).div
        ((differentiableOn_discAutMap_ball φ).sub (differentiableOn_const 1)) fun z hz ↦
          sub_ne_zero.mpr fun h : discAutMap φ z = 1 ↦
            (mem_ball_zero_iff.mp (mapsTo_discAutMap_ball φ hz)).ne (by rw [h]; exact norm_one)).sub
      ((differentiableOn_id.add (differentiableOn_const 1)).div
        (differentiableOn_id.sub (differentiableOn_const 1)) fun z hz ↦
          sub_ne_zero.mpr fun h : z = 1 ↦
            (mem_ball_zero_iff.mp hz).ne (by rw [h]; exact norm_one))
    have hH_re : ∀ z ∈ ball (0 : ℂ) 1, (H z).re = 0 := fun z hz ↦ by
      have heval : ‖(hInftyCompAut φ (atomicSingularHInfty α hα)).1 ⟨z, hz⟩‖ =
          ‖(β : ℂ) * (atomicSingularHInfty α hα).1 ⟨z, hz⟩‖ := by
        simpa using congrArg (fun F : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ ‖F.1 ⟨z, hz⟩‖) hβ
      simp only [coe_hInftyCompAut_apply, coe_atomicSingularHInfty_apply, norm_mul,
        Circle.norm_coe, one_mul, Complex.norm_exp, Complex.re_ofReal_mul] at heval
      have hlin := Real.exp_injective heval
      dsimp only [H]; rw [sub_re]; nlinarith [hα]
    obtain ⟨ζ, hHz_all⟩ := eqOn_const_of_re_eq_zero hH_diff hH_re
    refine ⟨ζ, discAutMap_eqOn_ball_iff.mp fun z hz ↦ ?_⟩
    have hHz : H z = I * (ζ : ℂ) := hHz_all z hz
    have heq_cayley : (discAutMap φ z + 1) / (discAutMap φ z - 1) =
        (discAutMap (parabolicOneDiscAut ζ) z + 1) /
          (discAutMap (parabolicOneDiscAut ζ) z - 1) := by
      rw [cayley_parabolicOneDiscAut_of_mem_ball ζ hz]; dsimp only [H] at hHz
      linear_combination hHz
    have hw₁ : discAutMap φ z - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦
      (mem_ball_zero_iff.mp (mapsTo_discAutMap_ball φ hz)).ne (by rw [h]; exact norm_one)
    have hw₂ : discAutMap (parabolicOneDiscAut ζ) z - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦
      (mem_ball_zero_iff.mp (mapsTo_discAutMap_ball _ hz)).ne (by rw [h]; exact norm_one)
    rw [div_eq_div_iff hw₁ hw₂] at heq_cayley; linear_combination -heq_cayley / 2
  · rw [hφ]
    refine ⟨Circle.exp (α * ζ), Subtype.ext <| BoundedContinuousFunction.ext fun z ↦ ?_⟩
    change (hInftyCompAut (parabolicOneDiscAut ζ) (atomicSingularHInfty α hα)).1 z =
      (Circle.exp (α * ζ) : ℂ) * (atomicSingularHInfty α hα).1 z
    simp only [coe_hInftyCompAut_apply, coe_atomicSingularHInfty_apply, Circle.coe_exp]
    rw [cayley_parabolicOneDiscAut_of_mem_ball ζ z.2, mul_add, Complex.exp_add, mul_comm]
    congr 2; push_cast; ring

/-- **Boundary-derivative criterion for $\exp(\alpha \frac{z + 1}{z - 1}) H^\infty$**: for any
$\alpha > 0$ and $\varphi \in \mathrm{Aut}(\mathbb{D})$, $C_\varphi$ restricts to an automorphism of
$\exp(\alpha \frac{z + 1}{z - 1}) H^\infty$ if and only if $\varphi(1) = 1$ and
$\varphi'(1) = 1$. -/
theorem bijOn_hInftyCompAut_atomicSingularHInfty_iff_deriv_one {α : ℝ} (hα : 0 < α)
    (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ) (hInftyPrincipalSubalgebra (atomicSingularHInfty α hα))
      (hInftyPrincipalSubalgebra (atomicSingularHInfty α hα)) ↔
      discAutMap φ 1 = 1 ∧ deriv (discAutMap φ) 1 = 1 :=
  (bijOn_hInftyCompAut_atomicSingularHInfty_iff hα φ).trans
    (discAutMap_one_and_deriv_one_iff_exists_parabolicOneDiscAut φ).symm

/-- Every algebra automorphism $T$ of $\exp(\alpha \frac{z + 1}{z - 1}) H^\infty$ ($\alpha > 0$) is
induced by `parabolicOneDiscAut ζ` for a unique real parameter $\zeta \in \mathbb{R}$. -/
theorem existsUnique_parabolicOneDiscAut_of_atomicSingularHInfty_aut {α : ℝ} (hα : 0 < α)
    (T : hInftyPrincipalSubalgebra (atomicSingularHInfty α hα) ≃ₙₐ[ℂ]
      hInftyPrincipalSubalgebra (atomicSingularHInfty α hα)) :
    ∃! ζ : ℝ, ∀ f : hInftyPrincipalSubalgebra (atomicSingularHInfty α hα),
      (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) =
        hInftyCompAut (parabolicOneDiscAut ζ) f.1 := by
  have hne : atomicSingularHInfty α hα ≠ 0 :=
    fun h0 ↦ not_isInnerElement_zero (h0 ▸ isInnerElement_atomicSingularHInfty α hα)
  obtain ⟨φ, hunit, hT⟩ := exists_discAut_of_hInftyPrincipalSubalgebra_aut _ T
  obtain ⟨ζ, rfl⟩ := (bijOn_hInftyCompAut_atomicSingularHInfty_iff hα φ).mp
    (bijOn_hInftyCompAut_hInftyPrincipalSubalgebra_of_exists_isUnit _ φ hunit)
  obtain ⟨_, _, huniq⟩ := existsUnique_discAut_of_hInftyPrincipalSubalgebra_aut hne T
  exact ⟨ζ, hT, fun ξ hξ ↦ parabolicOneDiscAut_injective ((huniq _ hξ).trans (huniq _ hT).symm)⟩

/-- **Full automorphism classification of $\exp(\alpha \frac{z + 1}{z - 1}) H^\infty$**: for
$\alpha > 0$, a self-map $T$ of $\exp(\alpha \frac{z + 1}{z - 1}) H^\infty$ is an algebra
automorphism if and only if $T$ is precomposition with `parabolicOneDiscAut ζ` for some
$\zeta \in \mathbb{R}$. -/
theorem exists_nonUnitalAlgEquiv_atomicSingularHInfty_iff {α : ℝ} (hα : 0 < α)
    (T : hInftyPrincipalSubalgebra (atomicSingularHInfty α hα) →
      hInftyPrincipalSubalgebra (atomicSingularHInfty α hα)) :
    (∃ e : _ ≃ₙₐ[ℂ] _, ⇑e = T) ↔
      ∃ ζ : ℝ, ∀ f, (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) =
        hInftyCompAut (parabolicOneDiscAut ζ) f.1 := by
  simp_rw [exists_nonUnitalAlgEquiv_hInftyPrincipal_iff_bijOn,
    bijOn_hInftyCompAut_atomicSingularHInfty_iff hα]
  exact ⟨fun ⟨_, ⟨ζ, rfl⟩, hT⟩ ↦ ⟨ζ, hT⟩, fun ⟨ζ, hT⟩ ↦ ⟨_, ⟨ζ, rfl⟩, hT⟩⟩
private lemma coe_inv_mul_circle {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) :
    (((⟨w, hw⟩ : Circle)⁻¹ : Circle) : ℂ) * w = 1 := by
  let w₀ : Circle := ⟨w, hw⟩
  change ((w₀⁻¹ : Circle) : ℂ) * (w₀ : ℂ) = 1
  rw [← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
private lemma hInftyCompAut_rot_inv_atomicSingularHInfty (α : ℝ) (hα : 0 < α) {w : ℂ}
    (hw : w ∈ sphere (0 : ℂ) 1) :
    hInftyCompAut (discRotation ⟨w, hw⟩⁻¹) (atomicSingularHInfty α hα) =
      rotatedAtomicSingularHInfty α hα hw := by
  let w₀ : Circle := ⟨w, hw⟩; apply Subtype.ext; ext z
  simp only [coe_hInftyCompAut_apply, coe_atomicSingularHInfty_apply,
    coe_rotatedAtomicSingularHInfty_apply, discAutMap_discRotation]; congr 2
  rw [← mul_div_mul_left _ _ w₀.coe_ne_zero, mul_add, mul_sub, ← mul_assoc, mul_comm w,
    coe_inv_mul_circle hw, one_mul, mul_one]

/-- **Conjugated parabolic automorphism criterion for $\exp(\alpha \frac{z + w}{z - w}) H^\infty$**:
for $\alpha > 0$, $w \in \partial B(0, 1)$, and $\varphi \in \mathrm{Aut}(\mathbb{D})$, $C_\varphi$
restricts to an automorphism of $\exp(\alpha \frac{z + w}{z - w}) H^\infty$ if and only if
$\varphi = \mathrm{discRotation}\,\langle w, hw\rangle * \mathrm{parabolicOneDiscAut}\,\zeta *
(\mathrm{discRotation}\,\langle w, hw\rangle)^{-1}$ for some $\zeta \in \mathbb{R}$. -/
theorem bijOn_hInftyCompAut_rotatedAtomicSingularHInfty_iff {α : ℝ} (hα : 0 < α)
    {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ) (hInftyPrincipalSubalgebra (rotatedAtomicSingularHInfty α hα hw))
      (hInftyPrincipalSubalgebra (rotatedAtomicSingularHInfty α hα hw)) ↔
      ∃ ζ : ℝ, φ = discRotation ⟨w, hw⟩ * parabolicOneDiscAut ζ * (discRotation ⟨w, hw⟩)⁻¹ := by
  let w₀ : Circle := ⟨w, hw⟩
  change _ ↔ ∃ ζ : ℝ, φ = discRotation w₀ * parabolicOneDiscAut ζ * (discRotation w₀)⁻¹
  have hconj := bijOn_hInftyCompAut_conj_iff (atomicSingularHInfty α hα)
    ((discRotation w₀)⁻¹ * φ * discRotation w₀) (discRotation w₀⁻¹)
  rw [show (discRotation w₀⁻¹)⁻¹ * ((discRotation w₀)⁻¹ * φ * discRotation w₀) *
      discRotation w₀⁻¹ = φ by rw [← discRotation_inv' w₀]; group,
    hInftyCompAut_rot_inv_atomicSingularHInfty α hα hw] at hconj
  rw [← hconj, bijOn_hInftyCompAut_atomicSingularHInfty_iff hα]
  refine ⟨fun ⟨ζ, hζ⟩ ↦ ⟨ζ, ?_⟩, fun ⟨ζ, hζ⟩ ↦ ⟨ζ, by rw [hζ]; group⟩⟩
  calc φ = discRotation w₀ * ((discRotation w₀)⁻¹ * φ * discRotation w₀) *
        (discRotation w₀)⁻¹ := by group
    _ = discRotation w₀ * parabolicOneDiscAut ζ * (discRotation w₀)⁻¹ := by rw [hζ]

/-- **Boundary-derivative criterion for $\exp(\alpha \frac{z + w}{z - w}) H^\infty$**: for
$\alpha > 0$, $w \in \partial B(0, 1)$, and $\varphi \in \mathrm{Aut}(\mathbb{D})$, $C_\varphi$
restricts to an automorphism of $\exp(\alpha \frac{z + w}{z - w}) H^\infty$ if and only if
$\varphi(w) = w$ and $\varphi'(w) = 1$. -/
theorem bijOn_hInftyCompAut_rotatedAtomicSingularHInfty_iff_deriv {α : ℝ} (hα : 0 < α)
    {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ) (hInftyPrincipalSubalgebra (rotatedAtomicSingularHInfty α hα hw))
      (hInftyPrincipalSubalgebra (rotatedAtomicSingularHInfty α hα hw)) ↔
      discAutMap φ w = w ∧ deriv (discAutMap φ) w = 1 := by
  let w₀ : Circle := ⟨w, hw⟩; have hwinv := coe_inv_mul_circle hw
  let ψ₀ := (discRotation w₀)⁻¹ * φ * discRotation w₀
  have hconj := bijOn_hInftyCompAut_conj_iff (atomicSingularHInfty α hα) ψ₀ (discRotation w₀⁻¹)
  rw [show (discRotation w₀⁻¹)⁻¹ * ψ₀ * discRotation w₀⁻¹ = φ by
      dsimp only [ψ₀]; rw [← discRotation_inv' w₀]; group,
    hInftyCompAut_rot_inv_atomicSingularHInfty α hα hw] at hconj
  rw [← hconj, bijOn_hInftyCompAut_atomicSingularHInfty_iff_deriv_one hα]
  have hval_cl : ∀ z ∈ closedBall (0 : ℂ) 1,
      discAutMap ψ₀ z = ((w₀⁻¹ : Circle) : ℂ) * discAutMap φ (w * z) := fun z hz ↦ by
    dsimp only [ψ₀]; rw [discRotation_inv' w₀, discAutMap_mul_of_mem_closedBall _ _ hz,
      discAutMap_mul_of_mem_closedBall _ _ (mapsTo_discAutMap_closedBall _ hz),
      discAutMap_discRotation, discAutMap_discRotation]
  have hev : discAutMap ψ₀ =ᶠ[𝓝 (1 : ℂ)] fun z ↦ ((w₀⁻¹ : Circle) : ℂ) * discAutMap φ (w * z) :=
    eventuallyEq_nhds_of_analyticAt_of_eqOn_ball (by simp)
      (analyticOnNhd_discAutMap_closedBall ψ₀ 1 (by simp))
      (analyticAt_const.mul ((analyticOnNhd_discAutMap_closedBall φ (w * 1)
        (by rw [mul_one]; exact sphere_subset_closedBall hw)).comp
          (analyticAt_const.mul analyticAt_id)))
      fun z hz ↦ hval_cl z (ball_subset_closedBall hz)
  have h1_iff : discAutMap ψ₀ 1 = 1 ↔ discAutMap φ w = w := by
    rw [hval_cl 1 (by simp), mul_one]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, hwinv]⟩
    calc discAutMap φ w = w * (((w₀⁻¹ : Circle) : ℂ) * discAutMap φ w) := by
          rw [← mul_assoc, mul_comm w, hwinv, one_mul]
      _ = w := by rw [h, mul_one]
  have hd : HasDerivAt (fun z : ℂ ↦ ((w₀⁻¹ : Circle) : ℂ) * discAutMap φ (w * z))
      (((w₀⁻¹ : Circle) : ℂ) * (deriv (discAutMap φ) w * w)) 1 := by
    have hcomp := (((analyticOnNhd_discAutMap_closedBall φ (w * 1)
      (by rw [mul_one]; exact sphere_subset_closedBall hw)).differentiableAt).hasDerivAt).comp 1
      ((hasDerivAt_id' (1 : ℂ)).const_mul w)
    rw [mul_one] at hcomp; exact hcomp.const_mul _
  rw [h1_iff, hev.deriv_eq, hd.deriv, ← mul_assoc, mul_comm _ (deriv (discAutMap φ) w),
    mul_assoc, hwinv, mul_one]

/-- **Explicit Möbius formula criterion for $\exp(\alpha \frac{z + w}{z - w}) H^\infty$**: for
$\alpha > 0$, $w \in \partial B(0, 1)$, and $\varphi \in \mathrm{Aut}(\mathbb{D})$, $C_\varphi$
restricts to an automorphism of $\exp(\alpha \frac{z + w}{z - w}) H^\infty$ if and only if
$\varphi(z) = w + \frac{2 w (z - w)}{2 w + i \zeta (z - w)}$ on $B(0, 1)$ for some
$\zeta \in \mathbb{R}$. -/
theorem bijOn_hInftyCompAut_rotatedAtomicSingularHInfty_iff_eqOn_ball {α : ℝ} (hα : 0 < α)
    {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ) (hInftyPrincipalSubalgebra (rotatedAtomicSingularHInfty α hα hw))
      (hInftyPrincipalSubalgebra (rotatedAtomicSingularHInfty α hα hw)) ↔
      ∃ ζ : ℝ, EqOn (discAutMap φ)
        (fun z ↦ w + 2 * w * (z - w) / (2 * w + I * (ζ : ℂ) * (z - w))) (ball (0 : ℂ) 1) := by
  rw [bijOn_hInftyCompAut_rotatedAtomicSingularHInfty_iff hα hw φ]
  let w₀ : Circle := ⟨w, hw⟩; have hwinv := coe_inv_mul_circle hw
  have hformula : ∀ (ζ : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1),
      discAutMap (discRotation w₀ * parabolicOneDiscAut ζ * (discRotation w₀)⁻¹) z =
        w + 2 * w * (z - w) / (2 * w + I * (ζ : ℂ) * (z - w)) := fun ζ z hz ↦ by
    have hinv_ball : ((w₀⁻¹ : Circle) : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul]; exact mem_ball_zero_iff.mp hz
    rw [discRotation_inv' w₀, discAutMap_mul_of_mem_ball _ _ hz,
      discAutMap_mul_of_mem_ball _ _ (mapsTo_discAutMap_ball _ hz), discAutMap_discRotation,
      discAutMap_discRotation,
      discAutMap_parabolicOneDiscAut_of_mem_closedBall ζ (ball_subset_closedBall hinv_ball)]
    change w * (1 + 2 * (((w₀⁻¹ : Circle) : ℂ) * z - 1) /
      (2 + I * (ζ : ℂ) * (((w₀⁻¹ : Circle) : ℂ) * z - 1))) = _
    rw [mul_add, mul_one, ← mul_div_assoc]; congr 1
    have hwz : w * (((w₀⁻¹ : Circle) : ℂ) * z - 1) = z - w := by
      rw [mul_sub, ← mul_assoc, mul_comm w, hwinv, one_mul, mul_one]
    rw [← mul_div_mul_left _ _ w₀.coe_ne_zero]; congr 1
    · linear_combination 2 * w * hwz
    · linear_combination I * (ζ : ℂ) * hwz
  refine exists_congr fun ζ ↦ ?_; rw [← discAutMap_eqOn_ball_iff]
  exact ⟨fun h z hz ↦ (h hz).trans (hformula ζ hz), fun h z hz ↦ (h hz).trans (hformula ζ hz).symm⟩

/-- Every algebra automorphism $T$ of $\exp(\alpha \frac{z + w}{z - w}) H^\infty$ ($\alpha > 0$,
$w \in \partial B(0, 1)$) is induced by $\mathrm{discRotation}\,\langle w, hw\rangle *
\mathrm{parabolicOneDiscAut}\,\zeta * (\mathrm{discRotation}\,\langle w, hw\rangle)^{-1}$ for a
unique $\zeta \in \mathbb{R}$. -/
theorem existsUnique_real_of_rotatedAtomicSingularHInfty_aut {α : ℝ} (hα : 0 < α)
    {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1)
    (T : hInftyPrincipalSubalgebra (rotatedAtomicSingularHInfty α hα hw) ≃ₙₐ[ℂ]
      hInftyPrincipalSubalgebra (rotatedAtomicSingularHInfty α hα hw)) :
    ∃! ζ : ℝ, ∀ f : hInftyPrincipalSubalgebra (rotatedAtomicSingularHInfty α hα hw),
      (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) =
        hInftyCompAut
          (discRotation ⟨w, hw⟩ * parabolicOneDiscAut ζ * (discRotation ⟨w, hw⟩)⁻¹) f.1 := by
  have hne : rotatedAtomicSingularHInfty α hα hw ≠ 0 :=
    fun h0 ↦ not_isInnerElement_zero (h0 ▸ isInnerElement_rotatedAtomicSingularHInfty α hα hw)
  obtain ⟨φ, hunit, hT⟩ := exists_discAut_of_hInftyPrincipalSubalgebra_aut _ T
  obtain ⟨ζ, rfl⟩ := (bijOn_hInftyCompAut_rotatedAtomicSingularHInfty_iff hα hw φ).mp
    (bijOn_hInftyCompAut_hInftyPrincipalSubalgebra_of_exists_isUnit _ φ hunit)
  obtain ⟨_, _, huniq⟩ := existsUnique_discAut_of_hInftyPrincipalSubalgebra_aut hne T
  refine ⟨ζ, hT, fun ξ hξ ↦ parabolicOneDiscAut_injective ?_⟩
  have hconj := (huniq _ hξ).trans (huniq _ hT).symm; let r := discRotation ⟨w, hw⟩
  calc parabolicOneDiscAut ξ = r⁻¹ * (r * parabolicOneDiscAut ξ * r⁻¹) * r := by group
    _ = r⁻¹ * (r * parabolicOneDiscAut ζ * r⁻¹) * r := by rw [hconj]
    _ = parabolicOneDiscAut ζ := by group

/-- **Full automorphism classification of $\exp(\alpha \frac{z + w}{z - w}) H^\infty$** for
$\alpha > 0$ and $w \in \partial B(0, 1)$. -/
theorem exists_nonUnitalAlgEquiv_rotatedAtomicSingularHInfty_iff {α : ℝ} (hα : 0 < α)
    {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1)
    (T : hInftyPrincipalSubalgebra (rotatedAtomicSingularHInfty α hα hw) →
      hInftyPrincipalSubalgebra (rotatedAtomicSingularHInfty α hα hw)) :
    (∃ e : _ ≃ₙₐ[ℂ] _, ⇑e = T) ↔
      ∃ ζ : ℝ, ∀ f, (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) =
        hInftyCompAut
          (discRotation ⟨w, hw⟩ * parabolicOneDiscAut ζ * (discRotation ⟨w, hw⟩)⁻¹) f.1 := by
  simp_rw [exists_nonUnitalAlgEquiv_hInftyPrincipal_iff_bijOn,
    bijOn_hInftyCompAut_rotatedAtomicSingularHInfty_iff hα hw]
  exact ⟨fun ⟨_, ⟨ζ, rfl⟩, hT⟩ ↦ ⟨ζ, hT⟩, fun ⟨ζ, hT⟩ ↦ ⟨_, ⟨ζ, rfl⟩, hT⟩⟩
end AtomicSingularInner

/-! ### 4. Two-atom singular inner subalgebras -/
section TwoAtomSingularInner

/-- For $w \in \partial B(0, 1)$, the two-atom singular inner function
$z \mapsto \exp(\frac{z + w}{z - w}) \exp(\frac{z - w}{z + w})$ is bounded and holomorphic on
$B(0, 1)$. -/
theorem isBoundedHolomorphicOn_rotatedTwoAtomSingular {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) :
    IsBoundedHolomorphicOn (ball (0 : ℂ) 1)
      (fun z ↦ Complex.exp ((z + w) / (z - w)) * Complex.exp ((z - w) / (z + w))) := by
  have hw_neg : -w ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.mp hw
  have h₁ : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (fun z ↦ Complex.exp ((z + w) / (z - w))) :=
    by simpa using isBoundedHolomorphicOn_rotatedAtomicSingular one_pos hw
  have h₂ : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (fun z ↦ Complex.exp ((z - w) / (z + w))) :=
    by simpa [sub_eq_add_neg] using isBoundedHolomorphicOn_rotatedAtomicSingular one_pos hw_neg
  exact ⟨h₁.1.mul h₂.1, 1, zero_le_one, fun z hz ↦ by
    rw [norm_mul]
    have hb₁ : ‖Complex.exp ((z + w) / (z - w))‖ ≤ 1 := by
      simpa using norm_exp_mul_cayley_le_one one_pos (mem_sphere_zero_iff_norm.mp hw) hz
    have hb₂ : ‖Complex.exp ((z - w) / (z + w))‖ ≤ 1 := by
      simpa [sub_eq_add_neg] using
        norm_exp_mul_cayley_le_one one_pos (mem_sphere_zero_iff_norm.mp hw_neg) hz
    nlinarith [norm_nonneg (Complex.exp ((z - w) / (z + w)))]⟩

/-- Bundled symmetric two-atom singular inner element
$\psi_w(z) = \exp(\frac{z + w}{z - w}) \exp(\frac{z - w}{z + w}) \in H^\infty(\mathbb{D})$ for
$w \in \partial B(0, 1)$. -/
noncomputable def rotatedTwoAtomSingularHInfty {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) :
    HInftyBanachAlg (ball (0 : ℂ) 1) :=
  toHInftyBanachAlg (isBoundedHolomorphicOn_rotatedTwoAtomSingular hw)
/-- Definitional unfolding of `rotatedTwoAtomSingularHInfty`. -/
theorem rotatedTwoAtomSingularHInfty_def {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) :
    rotatedTwoAtomSingularHInfty hw =
      toHInftyBanachAlg (isBoundedHolomorphicOn_rotatedTwoAtomSingular hw) := rfl
@[simp, grind =]
theorem coe_rotatedTwoAtomSingularHInfty_apply {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1)
    (z : ball (0 : ℂ) 1) : (rotatedTwoAtomSingularHInfty hw).1 z =
      Complex.exp ((z.1 + w) / (z.1 - w)) * Complex.exp ((z.1 - w) / (z.1 + w)) := rfl

/-- Combined exponential form $\psi_w(z) = \exp(\frac{2(z^2 + w^2)}{z^2 - w^2})$ on $B(0, 1)$. -/
theorem coe_rotatedTwoAtomSingularHInfty_eq_exp {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1)
    (z : ball (0 : ℂ) 1) : (rotatedTwoAtomSingularHInfty hw).1 z =
      Complex.exp (2 * (z.1 ^ 2 + w ^ 2) / (z.1 ^ 2 - w ^ 2)) := by
  have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  have hsub : z.1 - w ≠ 0 := sub_ne_zero.mpr fun h ↦
    (mem_ball_zero_iff.mp z.2).ne (by rw [h, hw_norm])
  have hadd : z.1 + w ≠ 0 := fun h ↦
    (mem_ball_zero_iff.mp z.2).ne (by rw [eq_neg_of_add_eq_zero_left h, norm_neg, hw_norm])
  rw [coe_rotatedTwoAtomSingularHInfty_apply, ← Complex.exp_add, div_add_div _ _ hsub hadd]
  congr 1; congr 1 <;> ring

/-- Every `rotatedTwoAtomSingularHInfty hw` is an inner element of $H^\infty(\mathbb{D})$. -/
theorem isInnerElement_rotatedTwoAtomSingularHInfty {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) :
    IsInnerElement (rotatedTwoAtomSingularHInfty hw) := by
  have hw_neg : -w ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.mp hw
  have hprod : rotatedTwoAtomSingularHInfty hw =
      rotatedAtomicSingularHInfty 1 one_pos hw * rotatedAtomicSingularHInfty 1 one_pos hw_neg :=
    Subtype.ext <| BoundedContinuousFunction.ext fun z ↦ by
      change (rotatedTwoAtomSingularHInfty hw).1 z =
        (rotatedAtomicSingularHInfty 1 one_pos hw).1 z *
          (rotatedAtomicSingularHInfty 1 one_pos hw_neg).1 z
      simp [sub_eq_add_neg]
  exact hprod ▸ (isInnerElement_rotatedAtomicSingularHInfty 1 one_pos hw).mul
    (isInnerElement_rotatedAtomicSingularHInfty 1 one_pos hw_neg)

/-- Bundled symmetric two-atom singular inner element
$\psi(z) = \exp(\frac{z + 1}{z - 1}) \exp(\frac{z - 1}{z + 1}) \in H^\infty(\mathbb{D})$ with
singularities at $\pm 1$. -/
noncomputable def twoAtomSingularHInfty : HInftyBanachAlg (ball (0 : ℂ) 1) :=
  rotatedTwoAtomSingularHInfty (by simp : (1 : ℂ) ∈ sphere (0 : ℂ) 1)
/-- Definitional unfolding of `twoAtomSingularHInfty`. -/
theorem twoAtomSingularHInfty_def : twoAtomSingularHInfty =
    rotatedTwoAtomSingularHInfty (by simp : (1 : ℂ) ∈ sphere (0 : ℂ) 1) := rfl
@[simp, grind =]
theorem coe_twoAtomSingularHInfty_apply (z : ball (0 : ℂ) 1) : twoAtomSingularHInfty.1 z =
    Complex.exp ((z.1 + 1) / (z.1 - 1)) * Complex.exp ((z.1 - 1) / (z.1 + 1)) := rfl

/-- Combined exponential form $\psi(z) = \exp(\frac{2(z^2 + 1)}{z^2 - 1})$ on $B(0, 1)$. -/
theorem coe_twoAtomSingularHInfty_eq_exp (z : ball (0 : ℂ) 1) :
    twoAtomSingularHInfty.1 z = Complex.exp (2 * (z.1 ^ 2 + 1) / (z.1 ^ 2 - 1)) := by
  simpa using coe_rotatedTwoAtomSingularHInfty_eq_exp (by simp : (1 : ℂ) ∈ sphere (0 : ℂ) 1) z

/-- `twoAtomSingularHInfty` is an inner element of $H^\infty(\mathbb{D})$. -/
theorem isInnerElement_twoAtomSingularHInfty : IsInnerElement twoAtomSingularHInfty :=
  isInnerElement_rotatedTwoAtomSingularHInfty (by simp : (1 : ℂ) ∈ sphere (0 : ℂ) 1)

/-- **Automorphism criterion for $\exp(\frac{z + 1}{z - 1}) \exp(\frac{z - 1}{z + 1}) H^\infty$**:
for $\varphi \in \mathrm{Aut}(\mathbb{D})$, $C_\varphi$ restricts to an automorphism of
`hInftyPrincipalSubalgebra twoAtomSingularHInfty` if and only if $\varphi = 1$ or
$\varphi = \mathrm{discRotation}(-1)$ ($\varphi(z) = \pm z$). -/
theorem bijOn_hInftyCompAut_twoAtomSingularHInfty_iff (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ) (hInftyPrincipalSubalgebra twoAtomSingularHInfty)
      (hInftyPrincipalSubalgebra twoAtomSingularHInfty) ↔
      φ = 1 ∨ φ = discRotation (-1) := by
  rw [bijOn_hInftyCompAut_of_isInnerElement_iff isInnerElement_twoAtomSingularHInfty]
  refine ⟨fun ⟨β, hβ⟩ ↦ ?_, ?_⟩
  · have hsq_ne : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 → w ^ 2 - 1 ≠ 0 := fun {w} hw h0 ↦ by
      have hn : ‖w‖ ^ 2 = 1 := by rw [← norm_pow, sub_eq_zero.mp h0, norm_one]
      nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w]
    let K : ℂ → ℂ := fun z ↦
      (discAutMap φ z ^ 2 + 1) / (discAutMap φ z ^ 2 - 1) - (z ^ 2 + 1) / (z ^ 2 - 1)
    have hK_diff : DifferentiableOn ℂ K (ball (0 : ℂ) 1) :=
      ((((differentiableOn_discAutMap_ball φ).pow 2).add (differentiableOn_const 1)).div
        (((differentiableOn_discAutMap_ball φ).pow 2).sub (differentiableOn_const 1)) fun z hz ↦
          hsq_ne (mapsTo_discAutMap_ball φ hz)).sub
      (((differentiableOn_id.pow 2).add (differentiableOn_const 1)).div
        ((differentiableOn_id.pow 2).sub (differentiableOn_const 1)) fun _ hz ↦ hsq_ne hz)
    have hK_re : ∀ z ∈ ball (0 : ℂ) 1, (K z).re = 0 := fun z hz ↦ by
      have heval : ‖(hInftyCompAut φ twoAtomSingularHInfty).1 ⟨z, hz⟩‖ =
          ‖(β : ℂ) * twoAtomSingularHInfty.1 ⟨z, hz⟩‖ := by
        simpa using congrArg (fun F : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ ‖F.1 ⟨z, hz⟩‖) hβ
      simp only [coe_hInftyCompAut_apply, coe_twoAtomSingularHInfty_eq_exp, norm_mul,
        Circle.norm_coe, one_mul, Complex.norm_exp] at heval
      have hlin := Real.exp_injective heval
      have h2re : ∀ a b : ℂ, (2 * a / b).re = 2 * (a / b).re := fun a b ↦ by
        rw [mul_div_assoc]; exact Complex.re_ofReal_mul 2 (a / b)
      rw [h2re, h2re] at hlin; dsimp only [K]; rw [sub_re]; linarith
    obtain ⟨ζ, hKz_all⟩ := eqOn_const_of_re_eq_zero hK_diff hK_re
    let f₁ : ℂ → ℂ := fun z ↦ (discAutMap φ z ^ 2 + 1) * (z ^ 2 - 1)
    let f₂ : ℂ → ℂ := fun z ↦ (discAutMap φ z ^ 2 - 1) * ((z ^ 2 + 1) + I * (ζ : ℂ) * (z ^ 2 - 1))
    have heq_ball : EqOn f₁ f₂ (ball (0 : ℂ) 1) := fun z hz ↦ by
      have hKz := hKz_all z hz
      have hdiv : (discAutMap φ z ^ 2 + 1) / (discAutMap φ z ^ 2 - 1) =
          ((z ^ 2 + 1) + I * (ζ : ℂ) * (z ^ 2 - 1)) / (z ^ 2 - 1) := by
        rw [add_div (z ^ 2 + 1), mul_div_cancel_right₀ _ (hsq_ne hz)]
        dsimp only [K] at hKz; linear_combination hKz
      have hm := (div_eq_div_iff (hsq_ne (mapsTo_discAutMap_ball φ hz)) (hsq_ne hz)).mp hdiv
      dsimp only [f₁, f₂]; linear_combination hm
    have heq_cl : EqOn f₁ f₂ (closedBall (0 : ℂ) 1) := heq_ball.of_subset_closure
      ((((continuousOn_discAutMap_closedBall φ).pow 2).add continuousOn_const).mul
        ((continuousOn_id.pow 2).sub continuousOn_const))
      ((((continuousOn_discAutMap_closedBall φ).pow 2).sub continuousOn_const).mul
        (((continuousOn_id.pow 2).add continuousOn_const).add
          (continuousOn_const.mul ((continuousOn_id.pow 2).sub continuousOn_const))))
      ball_subset_closedBall (closure_ball (0 : ℂ) one_ne_zero).ge
    have hpm : ∀ u ∈ ({(1 : ℂ), -1} : Set ℂ),
        discAutMap φ u = 1 ∨ discAutMap φ u = -1 := fun u hu ↦ by
      have hu_sq : u ^ 2 = 1 := by rcases hu with rfl | rfl <;> norm_num
      have hu_cl : u ∈ closedBall (0 : ℂ) 1 := by rcases hu with rfl | rfl <;> simp
      have hev := heq_cl hu_cl
      dsimp only [f₁, f₂] at hev; rw [hu_sq, sub_self, mul_zero, mul_zero, add_zero] at hev
      exact sq_eq_one_iff.mp <|
        sub_eq_zero.mp ((mul_eq_zero.mp hev.symm).resolve_right (by norm_num))
    have h1_ne_m1 : discAutMap φ 1 ≠ discAutMap φ (-1) := fun h ↦
      (by norm_num : (1 : ℂ) ≠ -1) ((bijOn_discAutMap_sphere φ).injOn (by simp) (by simp) h)
    have ha_zero : ∀ {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1),
        discAutMap φ 0 ^ 2 = (a : ℂ) ^ 2 → a = 0 := fun {a} ha h0sq ↦ by
      have hev0 := heq_cl (mem_closedBall_self zero_le_one); dsimp only [f₁, f₂] at hev0
      rw [h0sq, ← ofReal_pow, zero_pow two_ne_zero, zero_sub, zero_add] at hev0
      have hi := congrArg Complex.im hev0
      simp only [mul_im, mul_re, add_re, add_im, sub_re, sub_im, neg_re, neg_im,
        ofReal_re, ofReal_im, one_re, one_im, I_re, I_im] at hi
      have hζ0 : ζ = 0 := (mul_eq_zero.mp (show (a ^ 2 - 1) * ζ = 0 by linarith)).resolve_left
        (by nlinarith [ha.1, ha.2])
      rw [hζ0] at hev0; have hr := congrArg Complex.re hev0
      simp only [ofReal_zero, mul_zero, zero_mul, add_zero, mul_one, mul_re, add_re, add_im,
        sub_re, neg_re, neg_im, ofReal_re, ofReal_im, one_re, one_im] at hr
      nlinarith
    rcases hpm 1 (by simp) with h1 | h1 <;> rcases hpm (-1) (by simp) with h2 | h2
    · exact absurd (h1.trans h2.symm) h1_ne_m1
    · obtain ⟨a, ha, hφ⟩ := (discAutMap_one_and_neg_one_eq_iff φ).mp ⟨h1, h2⟩
      have ha0 : a = 0 := ha_zero ha (by
        rw [hφ, discAutMap_neg_one_mul_specialDiscAut, coe_realUnitDisc]; simp)
      subst ha0
      rw [hφ, show realUnitDisc ha = 0 from Complex.UnitDisc.coe_injective (by simp),
        specialDiscAut_zero, ← discRotation_mul', show (-1 : Circle) * (-1) = 1 by ext; simp,
        discRotation_one']
      exact Or.inl rfl
    · obtain ⟨a, ha, hφ⟩ := (discAutMap_swap_one_neg_one_iff φ).mp ⟨h1, h2⟩
      have ha0 : a = 0 := ha_zero ha (by
        rw [hφ, discAutMap_specialDiscAut, coe_realUnitDisc]; simp)
      subst ha0
      rw [hφ, show realUnitDisc ha = 0 from Complex.UnitDisc.coe_injective (by simp),
        specialDiscAut_zero]
      exact Or.inr rfl
    · exact absurd (h1.trans h2.symm) h1_ne_m1
  · rintro (rfl | rfl)
    · exact ⟨1, by simp⟩
    · refine ⟨1, ?_⟩; rw [Circle.coe_one, one_smul]; apply Subtype.ext; ext z
      simp only [coe_hInftyCompAut_apply, coe_twoAtomSingularHInfty_eq_exp,
        discAutMap_discRotation, Circle.coe_neg, Circle.coe_one, neg_one_mul, neg_sq]

/-- Every algebra automorphism $T$ of
$\exp(\frac{z + 1}{z - 1}) \exp(\frac{z - 1}{z + 1}) H^\infty$ is either the identity or
precomposition with $z \mapsto -z$. -/
theorem exists_discAut_of_twoAtomSingularHInfty_aut
    (T : hInftyPrincipalSubalgebra twoAtomSingularHInfty ≃ₙₐ[ℂ]
      hInftyPrincipalSubalgebra twoAtomSingularHInfty) :
    (∀ f, (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) = f.1) ∨
      (∀ f, (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) =
        hInftyCompAut (discRotation (-1)) f.1) := by
  obtain ⟨φ, hunit, hT⟩ := exists_discAut_of_hInftyPrincipalSubalgebra_aut _ T
  rcases (bijOn_hInftyCompAut_twoAtomSingularHInfty_iff φ).mp
      (bijOn_hInftyCompAut_hInftyPrincipalSubalgebra_of_exists_isUnit _ φ hunit) with rfl | rfl
  · exact Or.inl fun f ↦ by simpa using hT f
  · exact Or.inr hT

/-- **Full automorphism classification of
$\exp(\frac{z + 1}{z - 1}) \exp(\frac{z - 1}{z + 1}) H^\infty$**. -/
theorem exists_nonUnitalAlgEquiv_twoAtomSingularHInfty_iff
    (T : hInftyPrincipalSubalgebra twoAtomSingularHInfty →
      hInftyPrincipalSubalgebra twoAtomSingularHInfty) :
    (∃ e : _ ≃ₙₐ[ℂ] _, ⇑e = T) ↔
      (∀ f, (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) = f.1) ∨
        (∀ f, (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) =
          hInftyCompAut (discRotation (-1)) f.1) := by
  simp_rw [exists_nonUnitalAlgEquiv_hInftyPrincipal_iff_bijOn,
    bijOn_hInftyCompAut_twoAtomSingularHInfty_iff]
  exact ⟨fun ⟨_, hφ, hT⟩ ↦ hφ.imp (fun h f ↦ by simpa [h] using hT f)
      (fun h f ↦ by rw [← h]; exact hT f),
    fun h ↦ h.elim (fun hT ↦ ⟨1, Or.inl rfl, fun f ↦ by simpa using hT f⟩)
      (fun hT ↦ ⟨discRotation (-1), Or.inr rfl, hT⟩)⟩
private lemma hInftyCompAut_rot_inv_twoAtomSingularHInfty {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) :
    hInftyCompAut (discRotation ⟨w, hw⟩⁻¹) twoAtomSingularHInfty =
      rotatedTwoAtomSingularHInfty hw := by
  let w₀ : Circle := ⟨w, hw⟩; apply Subtype.ext; ext z
  rw [coe_hInftyCompAut_apply, coe_twoAtomSingularHInfty_eq_exp,
    coe_rotatedTwoAtomSingularHInfty_eq_exp]
  simp only [discAutMap_discRotation]; congr 1
  have hwz : w ^ 2 * (((w₀⁻¹ : Circle) : ℂ) * z.1) ^ 2 = z.1 ^ 2 := by
    calc w ^ 2 * (((w₀⁻¹ : Circle) : ℂ) * z.1) ^ 2
        = (((w₀⁻¹ : Circle) : ℂ) * w) ^ 2 * z.1 ^ 2 := by ring
      _ = z.1 ^ 2 := by rw [coe_inv_mul_circle hw, one_pow, one_mul]
  rw [← mul_div_mul_left _ _ (pow_ne_zero 2 w₀.coe_ne_zero)]; congr 1
  · linear_combination 2 * hwz
  · linear_combination hwz

/-- **Automorphism criterion for $\exp(\frac{z + w}{z - w}) \exp(\frac{z - w}{z + w}) H^\infty$**:
for any $w \in \partial B(0, 1)$ and $\varphi \in \mathrm{Aut}(\mathbb{D})$, $C_\varphi$ restricts
to an automorphism of `hInftyPrincipalSubalgebra (rotatedTwoAtomSingularHInfty hw)` if and only if
$\varphi = 1$ or $\varphi = \mathrm{discRotation}(-1)$ ($\varphi(z) = \pm z$). -/
theorem bijOn_hInftyCompAut_rotatedTwoAtomSingularHInfty_iff {w : ℂ}
    (hw : w ∈ sphere (0 : ℂ) 1) (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ) (hInftyPrincipalSubalgebra (rotatedTwoAtomSingularHInfty hw))
      (hInftyPrincipalSubalgebra (rotatedTwoAtomSingularHInfty hw)) ↔
      φ = 1 ∨ φ = discRotation (-1) := by
  let w₀ : Circle := ⟨w, hw⟩
  have hconj := bijOn_hInftyCompAut_conj_iff twoAtomSingularHInfty
    ((discRotation w₀)⁻¹ * φ * discRotation w₀) (discRotation w₀⁻¹)
  rw [show (discRotation w₀⁻¹)⁻¹ * ((discRotation w₀)⁻¹ * φ * discRotation w₀) *
      discRotation w₀⁻¹ = φ by rw [← discRotation_inv' w₀]; group,
    hInftyCompAut_rot_inv_twoAtomSingularHInfty hw] at hconj
  rw [← hconj, bijOn_hInftyCompAut_twoAtomSingularHInfty_iff]
  refine ⟨?_, ?_⟩
  · rintro (h | h)
    · exact Or.inl <| by
        calc φ = discRotation w₀ * ((discRotation w₀)⁻¹ * φ * discRotation w₀) *
              (discRotation w₀)⁻¹ := by group
          _ = 1 := by rw [h]; group
    · refine Or.inr ?_
      calc φ = discRotation w₀ * ((discRotation w₀)⁻¹ * φ * discRotation w₀) *
            (discRotation w₀)⁻¹ := by group
        _ = discRotation (-1) := by
          rw [h, discRotation_inv' w₀, ← discRotation_mul', ← discRotation_mul']
          congr 1; exact mul_inv_cancel_comm w₀ (-1)
  · rintro (rfl | rfl)
    · exact Or.inl (by group)
    · rw [discRotation_inv' w₀, ← discRotation_mul', ← discRotation_mul']
      exact Or.inr (congrArg discRotation (inv_mul_cancel_comm w₀ (-1)))

/-- Every algebra automorphism $T$ of
$\exp(\frac{z + w}{z - w}) \exp(\frac{z - w}{z + w}) H^\infty$ ($w \in \partial B(0, 1)$) is either
the identity or precomposition with $z \mapsto -z$. -/
theorem exists_discAut_of_rotatedTwoAtomSingularHInfty_aut {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1)
    (T : hInftyPrincipalSubalgebra (rotatedTwoAtomSingularHInfty hw) ≃ₙₐ[ℂ]
      hInftyPrincipalSubalgebra (rotatedTwoAtomSingularHInfty hw)) :
    (∀ f, (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) = f.1) ∨
      (∀ f, (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) =
        hInftyCompAut (discRotation (-1)) f.1) := by
  obtain ⟨φ, hunit, hT⟩ := exists_discAut_of_hInftyPrincipalSubalgebra_aut _ T
  rcases (bijOn_hInftyCompAut_rotatedTwoAtomSingularHInfty_iff hw φ).mp
      (bijOn_hInftyCompAut_hInftyPrincipalSubalgebra_of_exists_isUnit _ φ hunit) with rfl | rfl
  · exact Or.inl fun f ↦ by simpa using hT f
  · exact Or.inr hT

/-- **Full automorphism classification of
$\exp(\frac{z + w}{z - w}) \exp(\frac{z - w}{z + w}) H^\infty$** for $w \in \partial B(0, 1)$. -/
theorem exists_nonUnitalAlgEquiv_rotatedTwoAtomSingularHInfty_iff {w : ℂ}
    (hw : w ∈ sphere (0 : ℂ) 1)
    (T : hInftyPrincipalSubalgebra (rotatedTwoAtomSingularHInfty hw) →
      hInftyPrincipalSubalgebra (rotatedTwoAtomSingularHInfty hw)) :
    (∃ e : _ ≃ₙₐ[ℂ] _, ⇑e = T) ↔
      (∀ f, (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) = f.1) ∨
        (∀ f, (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) =
          hInftyCompAut (discRotation (-1)) f.1) := by
  simp_rw [exists_nonUnitalAlgEquiv_hInftyPrincipal_iff_bijOn,
    bijOn_hInftyCompAut_rotatedTwoAtomSingularHInfty_iff hw]
  exact ⟨fun ⟨_, hφ, hT⟩ ↦ hφ.imp (fun h f ↦ by simpa [h] using hT f)
      (fun h f ↦ by rw [← h]; exact hT f),
    fun h ↦ h.elim (fun hT ↦ ⟨1, Or.inl rfl, fun f ↦ by simpa using hT f⟩)
      (fun hT ↦ ⟨discRotation (-1), Or.inr rfl, hT⟩)⟩
end TwoAtomSingularInner
end Papers.arxiv_2412_03245
