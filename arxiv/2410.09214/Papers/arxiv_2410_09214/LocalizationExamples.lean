module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \ the Gauss-Green Formula\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09214.CubeSkeleton
public import Papers.arxiv_2410_09214.Defs
public import Papers.arxiv_2410_09214.GlobalExistence
public import Papers.arxiv_2410_09214.PolytopeBoundary
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Radial Corner Localization Counterexample for Distributional Normal Traces

This module formalizes Section 5, Example 5.1 showing that distributional normal traces of
divergence-measure fields may fail to agree on common boundary portions in $\mathbb{R}^2$ due to
point concentration at a corner, under standard Lean axioms (the companion domain-regularity
counterexample of Example 5.2 is formalized in `Papers.arxiv-2410.09214.SlitDiskExample`):

* **Radial corner concentration** (Example 5.1): $\mathbf{F}(x) = (x_1, x_2)/(x_1^2 + x_2^2)$
  lies in $\mathcal{DM}^1_{\mathrm{loc}}(\mathbb{R}^2)$ with $\mathrm{div}\,\mathbf{F} =
  2\pi\delta_0$, satisfies $\lim_{\varepsilon \to 0^+} \int_{\mathbb{R}} \frac{\varepsilon}
  {\varepsilon^2 + x_2^2}\,\varphi(\varepsilon, x_2)\,\mathrm{d}x_2 = \pi\varphi(0)$ and the
  collar bound $\sup_{\varepsilon \in (0, 1/4)} \varepsilon^{-1} \int_{B_{1/2}(0) \cap (Q
  \setminus \overline{Q^\varepsilon})} |\nabla d_Q \cdot \mathbf{F}|\,\mathrm{d}x < \infty$ on
  $Q = (0, 1)^2$, and has interior-normal traces $\pi\delta_0$ on $H = (0, \infty) \times
  \mathbb{R}$ vs. $\frac{\pi}{2}\delta_0 + (\mathbf{F} \cdot \nu_{\partial Q})\,\mathcal{H}^1
  \mathbin{\llcorner} \partial Q$ on $Q$, whose restrictions to $\partial Q \cap \partial H$
  (and to $B_r(0) \cap \partial Q \cap \partial H$ for every $r > 0$) equal $\frac{\pi}{2}\delta_0$
  and $\pi\delta_0$, respectively, and hence disagree at $(0, 0)$.

## Main declarations

* `whitneyField`, `locallyIntegrable_whitneyField`, `isLpDivMeasure_whitneyField`,
  `lpDivMeasure_whitneyField`, `integral_poissonKernel_eq_pi`,
  `tendsto_integral_verticalLine_whitneyField`, `whitneyDomain`, `whitneyMeasure`,
  `whitneyHalfSpaceTraceMeasure`, `whitneyCubeTraceMeasure`,
  `hasNormalTraceMeasure_whitneyMeasure_coordHalfSpacePos`,
  `exists_collar_integral_whitneyField_le`, `hasNormalTraceMeasure_whitneyMeasure_unitSquare`,
  `whitneyHalfSpaceTraceMeasure_singleton_zero`, `whitneyCubeTraceMeasure_singleton_zero`,
  `whitneyCubeTraceMeasure_frontier_unitSquare`, `whitneyCubeTraceMeasure_restrict_inter_frontier`,
  `whitneyHalfSpaceTraceMeasure_restrict_inter_frontier`,
  `whitneyCubeTraceMeasure_restrict_ne_halfSpace`,
  `whitneyCubeTraceMeasure_restrict_ball_ne_halfSpace`,
  `not_hasNormalTraceMeasure_whitneyMeasure_coordHalfSpacePos_neg`,
  `not_hasNormalTraceMeasure_whitneyMeasure_unitSquare_negCorner`,
  `not_hasNormalTraceMeasure_whitneyMeasure_unitSquare_exteriorSign`.

## Source correspondence

* Source: `arXiv:2410.09214v1` (`main.tex`).
* Example 5.1 (`\label{eq:localisation_counterexample}`, Eqs. 5.4–5.19, lines 1832–1939):
  `whitneyField`, `isLpDivMeasure_whitneyField`, `lpDivMeasure_whitneyField`,
  `integral_poissonKernel_eq_pi`, `tendsto_integral_verticalLine_whitneyField`,
  `hasNormalTraceMeasure_whitneyMeasure_coordHalfSpacePos`,
  `gradient_frontierDist_unitSquare_of_lt_fst`, `gradient_frontierDist_unitSquare_of_lt_snd`,
  `exists_collar_integral_whitneyField_le`, `hasNormalTraceMeasure_whitneyMeasure_unitSquare`,
  `whitneyCubeTraceMeasure_frontier_unitSquare`, `whitneyCubeTraceMeasure_restrict_inter_frontier`,
  `whitneyHalfSpaceTraceMeasure_restrict_inter_frontier`,
  `whitneyCubeTraceMeasure_restrict_ne_halfSpace`,
  `whitneyCubeTraceMeasure_restrict_ball_ne_halfSpace`.

## Formalization notes

* **Example 5.1 (`main.tex` Eqs. 5.5–5.7 and 5.18–5.19, lines 1845–1852 and 1927–1934, interior
  vs. exterior normal sign)**: Definition 2.4 (`\label{normal_trace}`) defines $\langle \mathbf{F}
  \cdot \nu, \phi \rangle_{\partial E} := -\int_E \nabla\phi \cdot \mathrm{d}\mathbf{F} - \int_E
  \phi\,\mathrm{d}(\mathrm{div}\,\mathbf{F})$ (interior unit normal $\nu$, Remark 2.5). Since
  $0 \notin H$ and $0 \notin Q$, Definition 2.4 yields $(\mathbf{F} \cdot \nu)_{\partial H} =
  +\pi\delta_0$ and $(\mathbf{F} \cdot \nu)_{\partial Q} = +\frac{\pi}{2}\delta_0 + (\mathbf{F}
  \cdot \nu_{\partial Q})\,\mathcal{H}^1 \mathbin{\llcorner} \partial Q$; lines 1845–1852 and
  1927–1934 write the exterior-normal signs $-\pi\delta_0$ and $-\frac{\pi}{2}\delta_0$, refuted
  under Definition 2.4 by `not_hasNormalTraceMeasure_whitneyMeasure_coordHalfSpacePos_neg`,
  `not_hasNormalTraceMeasure_whitneyMeasure_unitSquare_negCorner`, and
  `not_hasNormalTraceMeasure_whitneyMeasure_unitSquare_exteriorSign`.
-/

public section

namespace Papers.arxiv_2410_09214

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology ContDiff Distributions RealInnerProductSpace

local notation "Euc" => EuclideanSpace ℝ
local notation "VecM" n => VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
local notation "SignM" n => SignedMeasure (EuclideanSpace ℝ (Fin n))
local notation "mulRR" => ContinuousLinearMap.mul ℝ ℝ

/-! ### 1. Planar Cartesian, polar, and line-isometry helpers -/

section PlanarHelpers

private noncomputable def prodToEucEquiv : (ℝ × ℝ) ≃ᵐ Euc (Fin 2) :=
  MeasurableEquiv.finTwoArrow.symm.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toHomeomorph.toMeasurableEquiv
private lemma prodToEucEquiv_apply (p : ℝ × ℝ) : prodToEucEquiv p = !₂[p.1, p.2] := by
  ext i; fin_cases i <;> rfl
private lemma measurePreserving_prodToEucEquiv :
    MeasurePreserving prodToEucEquiv volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

private lemma integral_euc_eq_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Euc (Fin 2) → E) : ∫ x : Euc (Fin 2), f x = ∫ p : ℝ × ℝ, f !₂[p.1, p.2] := by
  rw [← measurePreserving_prodToEucEquiv.integral_comp prodToEucEquiv.measurableEmbedding f]
  simp_rw [prodToEucEquiv_apply]
private lemma lintegral_euc_eq_prod (f : Euc (Fin 2) → ℝ≥0∞) :
    ∫⁻ x : Euc (Fin 2), f x = ∫⁻ p : ℝ × ℝ, f !₂[p.1, p.2] := by
  rw [← measurePreserving_prodToEucEquiv.lintegral_comp_emb prodToEucEquiv.measurableEmbedding f]
  simp_rw [prodToEucEquiv_apply]

private noncomputable def unitAngle (θ : ℝ) : Euc (Fin 2) := !₂[Real.cos θ, Real.sin θ]
private lemma continuous_unitAngle : Continuous unitAngle :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
private lemma norm_euc_two (a b : ℝ) : ‖(!₂[a, b] : Euc (Fin 2))‖ = √(a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
private lemma norm_sq_euc_two (x : Euc (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs, sq_abs]
private lemma norm_unitAngle (θ : ℝ) : ‖unitAngle θ‖ = 1 := by
  rw [unitAngle, norm_euc_two, Real.cos_sq_add_sin_sq, Real.sqrt_one]
private lemma polarCoord_prodToEuc (p : ℝ × ℝ) :
    (!₂[(polarCoord.symm p).1, (polarCoord.symm p).2] : Euc (Fin 2)) = p.1 • unitAngle p.2 := by
  ext i; fin_cases i <;> simp [unitAngle, polarCoord]
private lemma integral_euc_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Euc (Fin 2) → E) : ∫ x : Euc (Fin 2), f x =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, p.1 • f (p.1 • unitAngle p.2) := by
  rw [integral_euc_eq_prod, ← integral_comp_polarCoord_symm]
  simp_rw [polarCoord_target, polarCoord_prodToEuc]
private lemma lintegral_euc_polar (f : Euc (Fin 2) → ℝ≥0∞) : ∫⁻ x : Euc (Fin 2), f x =
    ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 • f (p.1 • unitAngle p.2) := by
  rw [lintegral_euc_eq_prod, ← lintegral_comp_polarCoord_symm]
  simp_rw [polarCoord_target, polarCoord_prodToEuc]

private lemma continuous_gradient_of_contDiff {n : ℕ} {φ : Euc (Fin n) → ℝ}
    (hφ : ContDiff ℝ 1 φ) : Continuous (gradient φ) :=
  (InnerProductSpace.toDual ℝ (Euc (Fin n))).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)
private lemma tsupport_gradient_subset {n : ℕ} (φ : Euc (Fin n) → ℝ) :
    tsupport (gradient φ) ⊆ tsupport φ := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport φ); by_contra hx'
  exact hx (by rw [(notMem_tsupport_iff_eventuallyEq.mp hx').gradient_eq]; simp)
private lemma integrable_gradient_vectorMeasure {n : ℕ} (F : VecM n) {φ : Euc (Fin n) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) : F.Integrable (gradient φ) :=
  (continuous_gradient_of_contDiff hφ).integrable_of_hasCompactSupport
    (hc.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_gradient_subset φ))
private lemma isConcentratedOn_withDensityᵥ_of_subset {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Measure (Euc (Fin n))) {S Ω : Set (Euc (Fin n))} (hΩ : MeasurableSet Ω) (hsub : S ⊆ Ω)
    (f : Euc (Fin n) → E) : IsConcentratedOn ((ν.restrict S).withDensityᵥ f) Ω := by
  rw [isConcentratedOn_iff]
  refine nonpos_iff_eq_zero.mp <| (Measure.variation_withDensityᵥ_le _ _ _).trans ?_
  rw [withDensity_apply _ hΩ.compl, Measure.restrict_restrict hΩ.compl,
    show Ωᶜ ∩ S = ∅ from eq_empty_iff_forall_notMem.mpr fun _ ⟨h1, h2⟩ ↦ h1 (hsub h2),
    setLIntegral_empty]
private lemma isConcentratedOn_restrict_withDensityᵥ {n : ℕ} (ν : Measure (Euc (Fin n)))
    {Ω : Set (Euc (Fin n))} (hΩ : MeasurableSet Ω) (f : Euc (Fin n) → Euc (Fin n)) :
    IsConcentratedOn ((ν.restrict Ω).withDensityᵥ f) Ω :=
  isConcentratedOn_withDensityᵥ_of_subset ν hΩ subset_rfl f
private lemma isConcentratedOn_dirac {x : Euc (Fin 2)} {Ω : Set (Euc (Fin 2))}
    (hΩ : MeasurableSet Ω) (hx : x ∈ Ω) :
    IsConcentratedOn (Measure.dirac x).toSignedMeasure Ω := by
  rw [isConcentratedOn_iff, Measure.variation_toSignedMeasure, Measure.dirac_apply' x hΩ.compl,
    indicator_of_notMem (not_not_intro hx)]

private lemma setIntegral_Ioo_line_gradient {φ : Euc (Fin 2) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (p u : Euc (Fin 2)) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in Ioo a b, ⟪gradient φ (p + t • u), u⟫ = φ (p + b • u) - φ (p + a • u) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ ↦ φ (p + s • u)) ⟪gradient φ (p + t • u), u⟫ t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ p + s • u) u t := by
      simpa [one_smul] using ((hasDerivAt_id t).smul_const u).const_add p
    have h2 := HasFDerivAt.comp_hasDerivAt t
      ((hφ.differentiable one_ne_zero (p + t • u)).hasFDerivAt) h1
    rwa [← inner_gradient_left] at h2
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    ((continuous_inner.comp (((continuous_gradient_of_contDiff hφ).comp
      (continuous_const.add (continuous_id.smul continuous_const))).prodMk
      continuous_const)).intervalIntegrable a b)
private lemma isometry_lineEmbed (p : Euc (Fin 2)) {u : Euc (Fin 2)} (hu : ‖u‖ = 1) :
    Isometry (fun t : ℝ ↦ p + t • u) :=
  Isometry.of_dist_eq fun t₁ t₂ ↦ by
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hu, mul_one, Real.dist_eq,
      Real.norm_eq_abs]
private lemma euclideanHausdorffMeasure_singleton_zero (p : Euc (Fin 2)) :
    μHE[1] ({p} : Set (Euc (Fin 2))) = 0 := by
  refine measure_mono_null (fun x hx ↦ ?_)
    (euclideanHausdorffMeasure_inter_hyperplane_eq_zero (n := 2) (u := !₂[1, 0]) (w := !₂[0, 1])
      (by simp [norm_euc_two]) (by simp [norm_euc_two])
      (fun h ↦ by have h0 := congrArg (· 0) h; simp at h0)
      (fun h ↦ by have h0 := congrArg (· 0) h; simp at h0) (p 0) (p 1))
  rw [mem_singleton_iff.mp hx]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]

end PlanarHelpers

/-! ### 2. Whitney radial field, $\mathcal{DM}^1_{\mathrm{loc}}(\mathbb{R}^2)$, and divergence -/

section WhitneyDiv

/-- The planar radial singular vector field $\mathbf{F}(x) = (x_1, x_2)/(x_1^2 + x_2^2)$ on
$\mathbb{R}^2$, taking the value `0` at the origin by division totalization. -/
noncomputable def whitneyField (x : Euc (Fin 2)) : Euc (Fin 2) := (‖x‖ ^ 2)⁻¹ • x
theorem whitneyField_def (x : Euc (Fin 2)) : whitneyField x = (‖x‖ ^ 2)⁻¹ • x := (rfl)
@[simp] theorem whitneyField_zero : whitneyField 0 = 0 := by simp [whitneyField]

theorem whitneyField_apply (x : Euc (Fin 2)) (i : Fin 2) :
    whitneyField x i = x i / (x 0 ^ 2 + x 1 ^ 2) := by
  rw [whitneyField_def, PiLp.smul_apply, smul_eq_mul, norm_sq_euc_two, div_eq_inv_mul]

@[simp] theorem norm_whitneyField (x : Euc (Fin 2)) : ‖whitneyField x‖ = ‖x‖⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [whitneyField_def, norm_smul, Real.norm_of_nonneg (by positivity), sq, mul_inv, mul_assoc,
      inv_mul_cancel₀ hpos.ne', mul_one]

private lemma measurable_whitneyField : Measurable whitneyField :=
  ((continuous_norm.pow 2).measurable.inv).smul measurable_id
private lemma whitneyField_polar {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    whitneyField (r • unitAngle θ) = r⁻¹ • unitAngle θ := by
  rw [whitneyField_def, norm_smul, norm_unitAngle, mul_one, Real.norm_of_nonneg hr.le, smul_smul,
    sq, mul_inv, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]

private lemma setIntegral_polarSector_whitneyField {φ : Euc (Fin 2) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {A : Set ℝ} (hA : MeasurableSet A) (hA_sub : A ⊆ Ioo (-Real.pi) Real.pi)
    {ρ : ℝ → ℝ} (hρ_meas : Measurable ρ) {B : ℝ}
    (hρ_pos : ∀ θ ∈ A, 0 < ρ θ) (hρ_le : ∀ θ ∈ A, ρ θ ≤ B) {S : Set (Euc (Fin 2))}
    (hS : MeasurableSet S) (hmem : ∀ {r θ : ℝ}, 0 < r → θ ∈ Ioo (-Real.pi) Real.pi →
      (r • unitAngle θ ∈ S ↔ θ ∈ A ∧ r < ρ θ)) :
    ∫ x in S, ⟪gradient φ x, whitneyField x⟫ = ∫ θ in A, (φ (ρ θ • unitAngle θ) - φ 0) := by
  rw [← integral_indicator hS, integral_euc_polar]
  let g : ℝ × ℝ → ℝ := fun p ↦ ⟪gradient φ (p.1 • unitAngle p.2), unitAngle p.2⟫
  have hg_cont : Continuous g := continuous_inner.comp (((continuous_gradient_of_contDiff hφ).comp
    (continuous_fst.smul (continuous_unitAngle.comp continuous_snd))).prodMk
      (continuous_unitAngle.comp continuous_snd))
  let D : Set (ℝ × ℝ) := {p | p.2 ∈ A ∧ 0 < p.1 ∧ p.1 < ρ p.2}
  have hD_meas : MeasurableSet D := (hA.preimage measurable_snd).inter
    ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst (hρ_meas.comp measurable_snd)))
  have hD_cpt : D ⊆ Icc (0 : ℝ) B ×ˢ Icc (-Real.pi) Real.pi := fun _ hp ↦
    ⟨⟨hp.2.1.le, hp.2.2.le.trans (hρ_le _ hp.1)⟩, Ioo_subset_Icc_self (hA_sub hp.1)⟩
  have hcongr : EqOn (fun p : ℝ × ℝ ↦
      p.1 • S.indicator (fun x ↦ ⟪gradient φ x, whitneyField x⟫) (p.1 • unitAngle p.2))
      (D.indicator g) (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩; dsimp only
    have hr0 : 0 < r := hr
    have hiff : r • unitAngle θ ∈ S ↔ (r, θ) ∈ D :=
      (hmem hr0 hθ).trans ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hr0, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
    by_cases hp : (r, θ) ∈ D
    · rw [indicator_of_mem (hiff.mpr hp), indicator_of_mem hp, whitneyField_polar hr0 θ,
        real_inner_smul_right, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hr0.ne', one_mul]
    · rw [indicator_of_notMem (mt hiff.mp hp), indicator_of_notMem hp, smul_zero]
  have hintD : Integrable (D.indicator g) volume := (integrable_indicator_iff hD_meas).mpr
    ((hg_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hD_cpt)
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr,
    setIntegral_indicator hD_meas,
    inter_eq_right.mpr (fun _ (hp : _ ∈ D) ↦ mem_prod.mpr ⟨hp.2.1, hA_sub hp.1⟩),
    ← integral_indicator hD_meas, Measure.volume_eq_prod, integral_prod_symm _ hintD,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero fun θ hθA ↦ integral_eq_zero_of_ae
      (ae_of_all _ fun r ↦ indicator_of_notMem (fun (hp : _ ∈ D) ↦ hθA hp.1) _)]
  refine setIntegral_congr_fun hA fun θ hθA ↦ ?_
  have hind : (fun r : ℝ ↦ D.indicator g (r, θ)) =
      (Ioo 0 (ρ θ)).indicator (fun r ↦ ⟪gradient φ (0 + r • unitAngle θ), unitAngle θ⟫) := by
    ext r; by_cases hr : r ∈ Ioo 0 (ρ θ)
    · rw [indicator_of_mem (⟨hθA, hr.1, hr.2⟩ : (r, θ) ∈ D), indicator_of_mem hr, zero_add]
    · rw [indicator_of_notMem (fun h : (r, θ) ∈ D ↦ hr ⟨h.2.1, h.2.2⟩), indicator_of_notMem hr]
  rw [hind, integral_indicator measurableSet_Ioo,
    setIntegral_Ioo_line_gradient hφ 0 (unitAngle θ) (hρ_pos θ hθA).le]; simp

private lemma integrableOn_whitneyField_ball (R : ℝ) :
    IntegrableOn whitneyField (ball 0 R) volume := by
  refine ⟨measurable_whitneyField.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, ← lintegral_indicator measurableSet_ball, lintegral_euc_polar]
  have hcongr : EqOn (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 •
      (ball (0 : Euc (Fin 2)) R).indicator (fun x ↦ ‖whitneyField x‖ₑ) (p.1 • unitAngle p.2))
      ((Ioo (0 : ℝ) R ×ˢ (univ : Set ℝ)).indicator fun _ ↦ 1)
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
    rintro ⟨r, θ⟩ ⟨hr, _⟩; dsimp only
    have hr0 : 0 < r := hr
    have hn : ‖r • unitAngle θ‖ = r := by
      rw [norm_smul, norm_unitAngle, mul_one, Real.norm_of_nonneg hr0.le]
    by_cases hrR : r < R
    · have hm1 : r • unitAngle θ ∈ ball (0 : Euc (Fin 2)) R := by rwa [mem_ball_zero_iff, hn]
      have hm2 : (r, θ) ∈ Ioo (0 : ℝ) R ×ˢ (univ : Set ℝ) := ⟨⟨hr0, hrR⟩, trivial⟩
      rw [indicator_of_mem hm1, indicator_of_mem hm2, ← ofReal_norm, norm_whitneyField, hn,
        smul_eq_mul, ← ENNReal.ofReal_mul hr0.le, mul_inv_cancel₀ hr0.ne', ENNReal.ofReal_one]
    · simp [indicator_of_notMem (by rwa [mem_ball_zero_iff, hn] : r • unitAngle θ ∉ ball 0 R),
        indicator_of_notMem (fun h : (r, θ) ∈ Ioo 0 R ×ˢ univ ↦ hrR h.1.2)]
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr,
    setLIntegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ), setLIntegral_one,
    show (Ioo (0 : ℝ) R ×ˢ (univ : Set ℝ)) ∩ (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) =
      Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi by ext ⟨r, θ⟩; simp; tauto,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- `whitneyField` is Bochner integrable on every bounded subset of $\mathbb{R}^2$. -/
theorem integrableOn_whitneyField_of_isBounded {s : Set (Euc (Fin 2))}
    (hs : Bornology.IsBounded s) : IntegrableOn whitneyField s volume := by
  obtain ⟨R, _, hsR⟩ := hs.subset_ball_lt 0 0
  exact (integrableOn_whitneyField_ball R).mono_set hsR

/-- `whitneyField` is locally integrable on $\mathbb{R}^2$. -/
theorem locallyIntegrable_whitneyField : LocallyIntegrable whitneyField volume :=
  locallyIntegrable_iff.mpr fun _ hK ↦ integrableOn_whitneyField_of_isBounded hK.isBounded

/-- On any bounded domain $\Omega \subseteq \mathbb{R}^2$, `whitneyField` belongs to
$L^1(\Omega)$. -/
theorem memLp_one_whitneyField {Ω : Set (Euc (Fin 2))} (hbdd : Bornology.IsBounded Ω) :
    MemLp whitneyField 1 (volume.restrict Ω) :=
  memLp_one_iff_integrable.mpr (integrableOn_whitneyField_of_isBounded hbdd)

/-- Distributional pairing of `whitneyField` against $\nabla\varphi$ on $\mathbb{R}^2$: for every
$\varphi \in C_{\mathrm{c}}^1(\mathbb{R}^2)$,
$\int_{\mathbb{R}^2} \langle \nabla\varphi(x), \mathbf{F}(x) \rangle\,\mathrm{d}x =
-2\pi\varphi(0)$. -/
theorem integral_gradient_inner_whitneyField {φ : Euc (Fin 2) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) :
    ∫ x : Euc (Fin 2), ⟪gradient φ x, whitneyField x⟫ = -(2 * Real.pi * φ 0) := by
  obtain ⟨R, hR, hsuppR⟩ := hc.isCompact.isBounded.subset_ball_lt 0 0
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : Euc (Fin 2)) R)
    fun x hxR ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun hx ↦ hxR (hsuppR (tsupport_gradient_subset φ hx)),
        inner_zero_left],
    setIntegral_polarSector_whitneyField (B := R) hφ measurableSet_Ioo subset_rfl measurable_const
      (fun _ _ ↦ hR) (fun _ _ ↦ le_rfl) measurableSet_ball fun {r θ} hr0 hθ ↦ by
        rw [mem_ball_zero_iff, norm_smul, norm_unitAngle, mul_one, Real.norm_of_nonneg hr0.le]
        exact ⟨fun h ↦ ⟨hθ, h⟩, fun h ↦ h.2⟩]
  have hout (θ : ℝ) : φ (R • unitAngle θ) = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ by
    have hb := mem_ball_zero_iff.mp (hsuppR hmem)
    rw [norm_smul, norm_unitAngle, mul_one, Real.norm_of_nonneg hR.le] at hb; exact hb.false
  simp_rw [hout, zero_sub, setIntegral_const, Measure.real, Real.volume_Ioo, sub_neg_eq_add,
    ← two_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi), smul_eq_mul, mul_neg]

/-- On every bounded open domain $\Omega \subseteq \mathbb{R}^2$, the vector measure
$(\mathcal{L}^2 \mathbin{\llcorner} \Omega) \cdot \mathbf{F}$ belongs to
$\mathcal{DM}^{\mathrm{ext}}(\Omega)$ with divergence $2\pi\delta_0$ if $0 \in \Omega$ and $0$
otherwise. -/
theorem isExtendedDivMeasure_and_divMeasure_withDensityᵥ_whitneyField
    {Ω : Set (Euc (Fin 2))} (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) :
    IsExtendedDivMeasure Ω ((volume.restrict Ω).withDensityᵥ whitneyField) ∧
      divMeasure Ω ((volume.restrict Ω).withDensityᵥ whitneyField) =
        (by classical exact if (0 : Euc (Fin 2)) ∈ Ω then
          (2 * Real.pi : ℝ) • (Measure.dirac 0).toSignedMeasure else 0) := by
  classical
  have hint := integrableOn_whitneyField_of_isBounded hbdd
  have hF_conc := isConcentratedOn_restrict_withDensityᵥ volume hΩ.measurableSet whitneyField
  have hset {φ : Euc (Fin 2) → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
      (hsupp : tsupport φ ⊆ Ω) : ∫ᵛ x, gradient φ x ∂[innerSL ℝ;
        (volume.restrict Ω).withDensityᵥ whitneyField] = -(2 * Real.pi * φ 0) := by
    rw [integral_gradient_withDensityᵥ_eq hint hφ hc,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hx ↦ hxΩ (hsupp (tsupport_gradient_subset φ hx)),
          inner_zero_left],
      integral_gradient_inner_whitneyField hφ hc]
  by_cases h0 : (0 : Euc (Fin 2)) ∈ Ω
  · rw [ite_eq_left h0]
    refine isExtendedDivMeasure_and_divMeasure_eq_of_integral_eq hΩ hF_conc
      ((isConcentratedOn_dirac hΩ.measurableSet h0).smul _) fun φ hφ hc hsupp ↦ ?_
    rw [VectorMeasure.integral_smul_vectorMeasure, VectorMeasure.integral_mul_toSignedMeasure,
      integral_dirac, smul_eq_mul, hset hφ hc hsupp, neg_neg]
  · rw [ite_eq_right h0]
    refine isExtendedDivMeasure_and_divMeasure_eq_of_integral_eq hΩ hF_conc
      (isConcentratedOn_zero Ω) fun φ hφ hc hsupp ↦ ?_
    rw [VectorMeasure.integral_zero_vectorMeasure, hset hφ hc hsupp,
      image_eq_zero_of_notMem_tsupport fun hx ↦ h0 (hsupp hx)]; simp

/-- On every bounded open domain $\Omega \subseteq \mathbb{R}^2$, `whitneyField` belongs to
$\mathcal{DM}^1(\Omega)$. -/
theorem isLpDivMeasure_whitneyField {Ω : Set (Euc (Fin 2))} (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) : IsLpDivMeasure Ω 1 whitneyField :=
  (isLpDivMeasure_iff_isExtendedDivMeasure_withDensityᵥ hΩ.measurableSet
    (integrableOn_whitneyField_of_isBounded hbdd)).mpr
    ⟨le_rfl, memLp_one_whitneyField hbdd,
      (isExtendedDivMeasure_and_divMeasure_withDensityᵥ_whitneyField hΩ hbdd).1⟩

/-- On every bounded open domain $\Omega \subseteq \mathbb{R}^2$, the distributional divergence of
`whitneyField` in $\mathcal{DM}^1(\Omega)$ equals $2\pi\delta_0$ when $0 \in \Omega$ and $0$ when
$0 \notin \Omega$. -/
theorem lpDivMeasure_whitneyField {Ω : Set (Euc (Fin 2))} (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) :
    lpDivMeasure Ω 1 whitneyField = (by classical exact if (0 : Euc (Fin 2)) ∈ Ω then
      (2 * Real.pi : ℝ) • (Measure.dirac 0).toSignedMeasure else 0) := by
  rw [lpDivMeasure_eq_divMeasure_withDensityᵥ hΩ (isLpDivMeasure_whitneyField hΩ hbdd)
    (integrableOn_whitneyField_of_isBounded hbdd),
    (isExtendedDivMeasure_and_divMeasure_withDensityᵥ_whitneyField hΩ hbdd).2]

end WhitneyDiv

/-! ### 3. Half-space Poisson limit, normal trace $\pi\delta_0$, and sign-discrepancy refutation -/

section WhitneyHalfSpace

/-- For every $\varepsilon > 0$, the Poisson kernel $\varepsilon / (\varepsilon^2 + x_2^2)$
integrates over $\mathbb{R}$ to $\pi$. -/
theorem integral_poissonKernel_eq_pi {ε : ℝ} (hε : 0 < ε) :
    ∫ x₂ : ℝ, ε / (ε ^ 2 + x₂ ^ 2) = Real.pi := by
  have hfun : (fun x₂ : ℝ ↦ ε / (ε ^ 2 + x₂ ^ 2)) = fun x₂ ↦ ε⁻¹ * (1 + (ε⁻¹ * x₂) ^ 2)⁻¹ := by
    ext x₂; field_simp [hε.ne']
  rw [hfun, integral_const_mul, integral_univ_inv_one_add_mul_sq ε⁻¹, abs_inv, abs_of_pos hε,
    div_inv_eq_mul]; field_simp [hε.ne']

/-- Vertical-line trace limit for `whitneyField` on $H = (0, \infty) \times \mathbb{R}$: for every
$\varphi \in C_{\mathrm{c}}^1(\mathbb{R}^2)$,
$\lim_{\varepsilon \to 0^+} \int_{\mathbb{R}} \frac{\varepsilon}{\varepsilon^2 + x_2^2}\,
\varphi(\varepsilon, x_2)\,\mathrm{d}x_2 = \pi\varphi(0)$. -/
theorem tendsto_integral_verticalLine_whitneyField {φ : Euc (Fin 2) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ ↦ ∫ x₂ : ℝ, (ε / (ε ^ 2 + x₂ ^ 2)) * φ !₂[ε, x₂])
      (𝓝[>] 0) (𝓝 (Real.pi * φ 0)) := by
  obtain ⟨M, hM⟩ := hφ.continuous.bounded_above_of_compact_support hc.isCompact
  let B : ℝ := max M 0
  have hB (x : Euc (Fin 2)) : ‖φ x‖ ≤ B := (hM x).trans (le_max_left M 0)
  have hchg {ε : ℝ} (hε : 0 < ε) : ∫ x₂ : ℝ, (ε / (ε ^ 2 + x₂ ^ 2)) * φ !₂[ε, x₂] =
      ∫ t : ℝ, (1 + t ^ 2)⁻¹ * φ !₂[ε, ε * t] := by
    have hcomp := Measure.integral_comp_mul_left (fun t : ℝ ↦ (1 + t ^ 2)⁻¹ * φ !₂[ε, ε * t]) ε⁻¹
    simp only [abs_of_pos hε, inv_inv, smul_eq_mul] at hcomp
    have hlhs : (fun x₂ : ℝ ↦ (1 + (ε⁻¹ * x₂) ^ 2)⁻¹ * φ !₂[ε, ε * (ε⁻¹ * x₂)]) =
        fun x₂ ↦ ε * ((ε / (ε ^ 2 + x₂ ^ 2)) * φ !₂[ε, x₂]) := by
      ext x₂; rw [mul_inv_cancel_left₀ hε.ne',
        show (1 + (ε⁻¹ * x₂) ^ 2)⁻¹ = ε * (ε / (ε ^ 2 + x₂ ^ 2)) by field_simp [hε.ne'], mul_assoc]
    rw [hlhs, integral_const_mul] at hcomp; exact mul_left_cancel₀ hε.ne' hcomp
  refine Tendsto.congr' (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun ε hε ↦
    (hchg (mem_Ioi.mp hε)).symm)) ?_
  rw [show Real.pi * φ 0 = ∫ t : ℝ, (1 + t ^ 2)⁻¹ * φ 0 by
    rw [integral_mul_const, integral_univ_inv_one_add_sq]]
  refine tendsto_integral_filter_of_dominated_convergence (fun t : ℝ ↦ (1 + t ^ 2)⁻¹ * B)
    (Filter.Eventually.of_forall fun ε ↦ ((continuous_const.add (continuous_id.pow 2)).inv₀
      (fun t ↦ by dsimp; positivity)).mul (hφ.continuous.comp
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
          fin_cases i <;> fun_prop))) |>.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ ↦ ae_of_all _ fun t ↦ by
      rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hB _) (by positivity))
    (integrable_inv_one_add_sq.mul_const B) (ae_of_all _ fun t ↦ ?_)
  have hpt : Tendsto (fun ε : ℝ ↦ (!₂[ε, ε * t] : Euc (Fin 2))) (𝓝[>] 0) (𝓝 0) := by
    rw [← (by ext i; fin_cases i <;> simp : (!₂[(0 : ℝ), 0 * t] : Euc (Fin 2)) = 0)]
    exact (((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      fin_cases i <;> fun_prop)).tendsto 0).mono_left nhdsWithin_le_nhds
  exact ((hφ.continuous.tendsto 0).comp hpt).const_mul (1 + t ^ 2)⁻¹

/-- On the open right half-plane $H = (0, \infty) \times \mathbb{R}$,
$-\int_H \langle \nabla\varphi(x), \mathbf{F}(x) \rangle\,\mathrm{d}x = \pi\varphi(0)$ for every
$\varphi \in C_{\mathrm{c}}^1(\mathbb{R}^2)$. -/
theorem neg_setIntegral_coordHalfSpacePos_gradient_whitneyField {φ : Euc (Fin 2) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    -∫ x in coordHalfSpacePos 0 0, ⟪gradient φ x, whitneyField x⟫ = Real.pi * φ 0 := by
  obtain ⟨R, hR, hsuppR⟩ := hc.isCompact.isBounded.subset_ball_lt 0 0
  have hcos_iff {θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
      0 < Real.cos θ ↔ θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    refine ⟨fun hpos ↦ ?_, Real.cos_pos_of_mem_Ioo⟩
    by_contra hnot; rw [mem_Ioo, not_and_or, not_lt, not_lt] at hnot
    rcases hnot with hle | hge
    · linarith [Real.cos_add_pi θ, Real.cos_nonneg_of_mem_Icc (x := θ + Real.pi)
        ⟨by linarith [hθ.1, Real.pi_pos], by linarith⟩]
    · linarith [Real.cos_pi_sub θ, Real.cos_nonneg_of_mem_Icc (x := Real.pi - θ)
        ⟨by linarith [hθ.2, Real.pi_pos], by linarith⟩]
  have hrestrict : ∫ x in coordHalfSpacePos (n := 2) 0 0, ⟪gradient φ x, whitneyField x⟫ =
      ∫ x in coordHalfSpacePos 0 0 ∩ ball 0 R, ⟪gradient φ x, whitneyField x⟫ := by
    rw [← integral_indicator (measurableSet_coordHalfSpacePos 0 0),
      ← integral_indicator ((measurableSet_coordHalfSpacePos 0 0).inter measurableSet_ball)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hxR : x ∈ ball (0 : Euc (Fin 2)) R
    · by_cases hxH : x ∈ coordHalfSpacePos 0 0 <;> simp [hxH, hxR]
    · have h0 : gradient φ x = 0 := image_eq_zero_of_notMem_tsupport
        fun hx ↦ hxR (hsuppR (tsupport_gradient_subset φ hx))
      rw [indicator_of_notMem (fun h : x ∈ coordHalfSpacePos 0 0 ∩ ball 0 R ↦ hxR h.2)]
      by_cases hxH : x ∈ coordHalfSpacePos 0 0
      · rw [indicator_of_mem hxH, h0, inner_zero_left]
      · rw [indicator_of_notMem hxH]
  rw [hrestrict, setIntegral_polarSector_whitneyField (A := Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (B := R) hφ measurableSet_Ioo (fun _ hθ ↦ ⟨by linarith [hθ.1, Real.pi_pos],
      by linarith [hθ.2, Real.pi_pos]⟩) measurable_const (fun _ _ ↦ hR) (fun _ _ ↦ le_rfl)
    ((measurableSet_coordHalfSpacePos 0 0).inter measurableSet_ball) fun {r θ} hr0 hθ ↦ by
      have hc0 : (r • unitAngle θ) 0 = r * Real.cos θ := by simp [unitAngle]
      rw [mem_inter_iff, mem_coordHalfSpacePos, hc0, mul_pos_iff_of_pos_left hr0, hcos_iff hθ,
        mem_ball_zero_iff, norm_smul, norm_unitAngle, mul_one, Real.norm_of_nonneg hr0.le]]
  have hout (θ : ℝ) : φ (R • unitAngle θ) = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ by
    have hb := mem_ball_zero_iff.mp (hsuppR hmem)
    rw [norm_smul, norm_unitAngle, mul_one, Real.norm_of_nonneg hR.le] at hb; exact hb.false
  simp_rw [hout, zero_sub, setIntegral_const, Measure.real, Real.volume_Ioo, sub_neg_eq_add,
    add_halves, ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul, mul_neg, neg_neg]

/-- Bounded open ambient domain $\Omega = B_4(0) \subseteq \mathbb{R}^2$ containing the origin and
compactly containing $Q = (0, 1)^2$. -/
noncomputable def whitneyDomain : Set (Euc (Fin 2)) := ball 0 4
theorem whitneyDomain_def : whitneyDomain = ball 0 4 := (rfl)
theorem isOpen_whitneyDomain : IsOpen whitneyDomain := isOpen_ball

theorem isCompactlyContained_unitSquare_whitneyDomain :
    IsCompactlyContained unitSquare whitneyDomain := by
  have hcl : closure unitSquare = closedCube ![0, 0] ![1, 1] := by
    rw [unitSquare_def]; exact closure_openCube fun i ↦ by fin_cases i <;> norm_num
  rw [isCompactlyContained_iff, hcl, whitneyDomain_def]
  refine ⟨isCompact_closedCube _ _, fun x hx ↦ ?_⟩
  rw [mem_closedCube] at hx; have h0 := hx 0; have h1 := hx 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mem_Icc] at h0 h1
  exact mem_ball_zero_iff.mpr <| lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    (by rw [norm_sq_euc_two]; nlinarith : ‖x‖ ^ 2 < 4 ^ 2)

/-- Vector measure $(\mathcal{L}^2 \mathbin{\llcorner} B_4(0)) \cdot \mathbf{F}$ representing
`whitneyField` on `whitneyDomain`. -/
noncomputable def whitneyMeasure : VecM 2 :=
  (volume.restrict whitneyDomain).withDensityᵥ whitneyField
theorem whitneyMeasure_def :
    whitneyMeasure = (volume.restrict whitneyDomain).withDensityᵥ whitneyField := (rfl)

/-- `whitneyMeasure` belongs to $\mathcal{DM}^{\mathrm{ext}}(B_4(0))$. -/
theorem isExtendedDivMeasure_whitneyMeasure : IsExtendedDivMeasure whitneyDomain whitneyMeasure :=
  (isExtendedDivMeasure_and_divMeasure_withDensityᵥ_whitneyField
    isOpen_whitneyDomain isBounded_ball).1

/-- The distributional divergence of `whitneyMeasure` on $B_4(0)$ equals $2\pi\delta_0$. -/
theorem divMeasure_whitneyMeasure :
    divMeasure whitneyDomain whitneyMeasure =
      (2 * Real.pi : ℝ) • (Measure.dirac 0).toSignedMeasure := by
  classical
  rw [whitneyMeasure_def, (isExtendedDivMeasure_and_divMeasure_withDensityᵥ_whitneyField
    isOpen_whitneyDomain isBounded_ball).2, whitneyDomain_def,
    ite_eq_left (mem_ball_self (by norm_num : (0 : ℝ) < 4))]

/-- Interior-normal trace measure $\pi\delta_0$ of `whitneyMeasure` on
$H = (0, \infty) \times \mathbb{R}$. -/
noncomputable def whitneyHalfSpaceTraceMeasure : SignM 2 :=
  (Real.pi : ℝ) • (Measure.dirac 0).toSignedMeasure
theorem whitneyHalfSpaceTraceMeasure_def :
    whitneyHalfSpaceTraceMeasure = (Real.pi : ℝ) • (Measure.dirac 0).toSignedMeasure := (rfl)

/-- Evaluation of the interior normal trace of `whitneyMeasure` on
$H = (0, \infty) \times \mathbb{R}$ against $\varphi \in C_{\mathrm{c}}^1(B_4(0))$. -/
theorem normalTraceC1_whitneyMeasure_coordHalfSpacePos {φ : Euc (Fin 2) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hsupp : tsupport φ ⊆ whitneyDomain) :
    normalTraceC1 whitneyDomain whitneyMeasure (coordHalfSpacePos 0 0) φ = Real.pi * φ 0 := by
  have hint := integrableOn_whitneyField_of_isBounded (s := whitneyDomain) isBounded_ball
  rw [normalTraceC1_def, divMeasure_whitneyMeasure, VectorMeasure.integral_smul_vectorMeasure,
    VectorMeasure.integral_mul_toSignedMeasure, integral_dirac,
    indicator_of_notMem (by simp : (0 : Euc (Fin 2)) ∉ coordHalfSpacePos 0 0),
    smul_zero, sub_zero, whitneyMeasure_def,
    VectorMeasure.integral_withDensityᵥ (innerSL ℝ) hint
      ((integrable_gradient_vectorMeasure _ hφ hc).integrableOn.integrable_indicator
        (measurableSet_coordHalfSpacePos 0 0))]
  have hind : ∫ x in whitneyDomain,
      innerSL ℝ ((coordHalfSpacePos 0 0).indicator (gradient φ) x) (whitneyField x) =
        ∫ x in coordHalfSpacePos 0 0, ⟪gradient φ x, whitneyField x⟫ := by
    rw [← integral_indicator isOpen_whitneyDomain.measurableSet,
      ← integral_indicator (measurableSet_coordHalfSpacePos 0 0)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change whitneyDomain.indicator (fun y ↦
      ⟪(coordHalfSpacePos 0 0).indicator (gradient φ) y, whitneyField y⟫) x =
      (coordHalfSpacePos 0 0).indicator (fun y ↦ ⟪gradient φ y, whitneyField y⟫) x
    by_cases hxΩ : x ∈ whitneyDomain
    · by_cases hxH : x ∈ coordHalfSpacePos 0 0 <;> simp [hxΩ, hxH]
    · have h0 : gradient φ x = 0 := image_eq_zero_of_notMem_tsupport
        fun hx ↦ hxΩ (hsupp (tsupport_gradient_subset φ hx))
      rw [indicator_of_notMem hxΩ]
      by_cases hxH : x ∈ coordHalfSpacePos 0 0
      · rw [indicator_of_mem hxH, h0, inner_zero_left]
      · rw [indicator_of_notMem hxH]
  rw [hind, neg_setIntegral_coordHalfSpacePos_gradient_whitneyField hφ hc]

/-- Under the interior-normal convention, the normal trace of `whitneyMeasure` on
$H = (0, \infty) \times \mathbb{R}$ is represented by $\pi\delta_0$. -/
theorem hasNormalTraceMeasure_whitneyMeasure_coordHalfSpacePos :
    HasNormalTraceMeasure whitneyDomain whitneyMeasure (coordHalfSpacePos 0 0)
      whitneyHalfSpaceTraceMeasure := by
  refine hasNormalTraceMeasure_iff.mpr ⟨(isConcentratedOn_dirac
    isOpen_whitneyDomain.measurableSet (mem_ball_self (by norm_num))).smul _, fun φ hφ hc hs ↦ ?_⟩
  rw [normalTraceC1_whitneyMeasure_coordHalfSpacePos hφ hc hs, whitneyHalfSpaceTraceMeasure_def,
    VectorMeasure.integral_smul_vectorMeasure, VectorMeasure.integral_mul_toSignedMeasure,
    integral_dirac, smul_eq_mul]

/-- Refutation of the exterior-normal sign $-\pi\delta_0$ for the normal trace of `whitneyMeasure`
on $H = (0, \infty) \times \mathbb{R}$. -/
theorem not_hasNormalTraceMeasure_whitneyMeasure_coordHalfSpacePos_neg :
    ¬ HasNormalTraceMeasure whitneyDomain whitneyMeasure (coordHalfSpacePos 0 0)
        (-(Real.pi : ℝ) • (Measure.dirac 0).toSignedMeasure) := by
  intro hbad
  have heval := congrArg (fun ν : SignM 2 ↦ ν ({0} : Set (Euc (Fin 2))))
    (hasNormalTraceMeasure_whitneyMeasure_coordHalfSpacePos.unique isOpen_whitneyDomain hbad)
  simp only [whitneyHalfSpaceTraceMeasure_def, neg_smul, neg_apply, smul_apply,
    Measure.toSignedMeasure_apply_measurable (measurableSet_singleton _), Measure.real,
    Measure.dirac_apply_of_mem (mem_singleton _), ENNReal.toReal_one, smul_eq_mul, mul_one] at heval
  linarith [Real.pi_pos]

/-- Smooth compactly supported test-function witness with $\varphi(0) = 1$ for which the interior
normal trace on $H = (0, \infty) \times \mathbb{R}$ equals $+\pi \neq -\pi$. -/
theorem exists_smooth_normalTraceC1_whitneyMeasure_coordHalfSpacePos_eq_pi :
    ∃ φ : Euc (Fin 2) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ whitneyDomain ∧
      φ 0 = 1 ∧
      normalTraceC1 whitneyDomain whitneyMeasure (coordHalfSpacePos 0 0) φ = Real.pi ∧
      normalTraceC1 whitneyDomain whitneyMeasure (coordHalfSpacePos 0 0) φ ≠ -Real.pi := by
  obtain ⟨χ, hχ1, -⟩ := TestFunction.exists_eventually_eq_one
    (Ω := ⟨whitneyDomain, isOpen_whitneyDomain⟩) (n := ⊤) isCompact_singleton
    (singleton_subset_iff.mpr (mem_ball_self (by norm_num : (0 : ℝ) < 4)))
  have hχ0 : (χ : Euc (Fin 2) → ℝ) 0 = 1 := hχ1.self_of_nhdsSet 0 (mem_singleton 0)
  have hval := normalTraceC1_whitneyMeasure_coordHalfSpacePos (χ.contDiff.of_le (by simp))
    χ.hasCompactSupport χ.tsupport_subset
  rw [hχ0, mul_one] at hval
  exact ⟨χ, χ.contDiff, χ.hasCompactSupport, χ.tsupport_subset, hχ0, hval,
    by linarith [Real.pi_pos]⟩

end WhitneyHalfSpace

/-! ### 4. Unit-square collar bound, normal trace on $Q = (0, 1)^2$, and corner mismatch -/

section WhitneyUnitSquare

private lemma frontier_unitSquare_eq :
    frontier unitSquare = closedCube ![0, 0] ![1, 1] \ openCube ![0, 0] ![1, 1] := by
  rw [unitSquare_def]; exact frontier_openCube fun i ↦ by fin_cases i <;> norm_num
private lemma zero_mem_frontier_unitSquare : (0 : Euc (Fin 2)) ∈ frontier unitSquare := by
  rw [frontier_unitSquare_eq]; simp [mem_closedCube, mem_openCube, Fin.forall_fin_two]
private lemma frontier_unitSquare_nonempty : (frontier unitSquare).Nonempty :=
  ⟨0, zero_mem_frontier_unitSquare⟩

private lemma frontierDist_unitSquare_eq_min {x : Euc (Fin 2)}
    (hx : x ∈ ball 0 (1 / 2) ∩ unitSquare) : frontierDist unitSquare x = min (x 0) (x 1) := by
  have hxQ : x ∈ openCube ![0, 0] ![1, 1] := unitSquare_def ▸ hx.2
  rw [mem_openCube] at hxQ; have hx0 := hxQ 0; have hx1 := hxQ 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mem_Ioo] at hx0 hx1
  have hhalf (i : Fin 2) : x i < 1 / 2 := (le_abs_self _).trans_lt <|
    (Real.norm_eq_abs _).symm.trans_lt ((PiLp.norm_apply_le x i).trans_lt
      (mem_ball_zero_iff.mp hx.1))
  have hx0_half := hhalf 0; have hx1_half := hhalf 1
  rw [frontierDist_def]
  refine le_antisymm ?_ ((Metric.le_infDist frontier_unitSquare_nonempty).mpr fun y hy ↦ ?_)
  · have hp0 : (!₂[0, x 1] : Euc (Fin 2)) ∈ frontier unitSquare := by
      rw [frontier_unitSquare_eq]
      simp [mem_closedCube, mem_openCube, Fin.forall_fin_two, hx1.1.le, hx1.2.le]
    have hp1 : (!₂[x 0, 0] : Euc (Fin 2)) ∈ frontier unitSquare := by
      rw [frontier_unitSquare_eq]
      simp [mem_closedCube, mem_openCube, Fin.forall_fin_two, hx0.1.le, hx0.2.le]
    have hd0 : dist x !₂[0, x 1] = x 0 := by
      rw [dist_eq_norm, show x - !₂[0, x 1] = !₂[x 0, 0] by ext i; fin_cases i <;> simp,
        norm_euc_two]; simp [Real.sqrt_sq hx0.1.le]
    have hd1 : dist x !₂[x 0, 0] = x 1 := by
      rw [dist_eq_norm, show x - !₂[x 0, 0] = !₂[0, x 1] by ext i; fin_cases i <;> simp,
        norm_euc_two]; simp [Real.sqrt_sq hx1.1.le]
    exact le_min ((Metric.infDist_le_dist_of_mem hp0).trans_eq hd0)
      ((Metric.infDist_le_dist_of_mem hp1).trans_eq hd1)
  · rw [frontier_unitSquare_eq, Set.mem_sdiff, mem_closedCube, mem_openCube] at hy
    have hnot : ¬ (y 0 ∈ Ioo (0 : ℝ) 1 ∧ y 1 ∈ Ioo (0 : ℝ) 1) := fun h ↦
      hy.2 fun i ↦ by fin_cases i <;> [exact h.1; exact h.2]
    have hy0 := hy.1 0; have hy1 := hy.1 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mem_Icc] at hy0 hy1
    have hd (i : Fin 2) : |x i - y i| ≤ dist x y := by
      simpa [Real.norm_eq_abs, dist_eq_norm] using PiLp.norm_apply_le (x - y) i
    rcases eq_or_lt_of_le hy0.1 with hy0_eq | hy0_gt
    · exact (min_le_left _ _).trans ((hd 0).trans' (by rw [← hy0_eq, sub_zero, abs_of_pos hx0.1]))
    rcases eq_or_lt_of_le hy0.2 with hy0_eq | hy0_lt
    · exact (min_le_left _ _).trans ((hd 0).trans'
        (by rw [hy0_eq, abs_sub_comm, abs_of_pos (by linarith)]; linarith))
    rcases eq_or_lt_of_le hy1.1 with hy1_eq | hy1_gt
    · exact (min_le_right _ _).trans ((hd 1).trans' (by rw [← hy1_eq, sub_zero, abs_of_pos hx1.1]))
    rcases eq_or_lt_of_le hy1.2 with hy1_eq | hy1_lt
    · exact (min_le_right _ _).trans ((hd 1).trans'
        (by rw [hy1_eq, abs_sub_comm, abs_of_pos (by linarith)]; linarith))
    exact False.elim (hnot ⟨⟨hy0_gt, hy0_lt⟩, ⟨hy1_gt, hy1_lt⟩⟩)

/-- For $x \in B_{1/2}(0) \cap Q$ with $x_1 < x_2$, $\nabla d_Q(x) = e_1 = (1, 0)$. -/
theorem gradient_frontierDist_unitSquare_of_lt_fst {x : Euc (Fin 2)}
    (hx : x ∈ ball 0 (1 / 2) ∩ unitSquare) (hlt : x 0 < x 1) :
    gradient (frontierDist unitSquare) x = !₂[1, 0] := by
  have hev : frontierDist unitSquare =ᶠ[𝓝 x] (EuclideanSpace.proj 0 : Euc (Fin 2) → ℝ) :=
    Filter.eventuallyEq_of_mem (((isOpen_ball.inter isOpen_unitSquare).inter
      (isOpen_lt (EuclideanSpace.proj 0).continuous (EuclideanSpace.proj 1).continuous)).mem_nhds
        ⟨hx, hlt⟩) fun _ ⟨hy, hylt⟩ ↦
          (frontierDist_unitSquare_eq_min hy).trans (min_eq_left hylt.le)
  rw [hev.gradient_eq]; refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
  convert (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x) using 1
  ext v; simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two]

/-- For $x \in B_{1/2}(0) \cap Q$ with $x_2 < x_1$, $\nabla d_Q(x) = e_2 = (0, 1)$. -/
theorem gradient_frontierDist_unitSquare_of_lt_snd {x : Euc (Fin 2)}
    (hx : x ∈ ball 0 (1 / 2) ∩ unitSquare) (hlt : x 1 < x 0) :
    gradient (frontierDist unitSquare) x = !₂[0, 1] := by
  have hev : frontierDist unitSquare =ᶠ[𝓝 x] (EuclideanSpace.proj 1 : Euc (Fin 2) → ℝ) :=
    Filter.eventuallyEq_of_mem (((isOpen_ball.inter isOpen_unitSquare).inter
      (isOpen_lt (EuclideanSpace.proj 1).continuous (EuclideanSpace.proj 0).continuous)).mem_nhds
        ⟨hx, hlt⟩) fun _ ⟨hy, hylt⟩ ↦
          (frontierDist_unitSquare_eq_min hy).trans (min_eq_right hylt.le)
  rw [hev.gradient_eq]; refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
  convert (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x) using 1
  ext v; simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two]
private lemma volume_diagonal_eq_zero : volume {x : Euc (Fin 2) | x 0 = x 1} = 0 := by
  let L : Euc (Fin 2) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj 0).toLinearMap - (EuclideanSpace.proj 1).toLinearMap
  rw [show {x : Euc (Fin 2) | x 0 = x 1} = (LinearMap.ker L : Set (Euc (Fin 2))) by
    ext x; simp [L, LinearMap.mem_ker, sub_eq_zero]]
  refine Measure.addHaar_submodule volume (LinearMap.ker L) fun htop ↦ ?_
  have hmem : (!₂[1, 0] : Euc (Fin 2)) ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
  simp [L, LinearMap.mem_ker] at hmem

/-- **Collar integral bound near the origin on $Q = (0, 1)^2$**: there exists $C \in \mathbb{R}$
such that for all $\varepsilon \in (0, 1/4)$,
$\varepsilon^{-1} \int_{B_{1/2}(0) \cap (Q \setminus \overline{Q^\varepsilon})}
|\langle \nabla d_Q(x), \mathbf{F}(x) \rangle|\,\mathrm{d}x \le C$. -/
theorem exists_collar_integral_whitneyField_le :
    ∃ C : ℝ, ∀ ε ∈ Ioo (0 : ℝ) (1 / 4),
      ε⁻¹ * ∫ x in ball 0 (1 / 2) ∩ (unitSquare \ closure (parallelSet unitSquare ε)),
        |⟪gradient (frontierDist unitSquare) x, whitneyField x⟫| ≤ C := by
  refine ⟨2 * Real.pi, fun ε ⟨hε0, _⟩ ↦ ?_⟩
  let S : Set (Euc (Fin 2)) := ball 0 (1 / 2) ∩ (unitSquare \ closure (parallelSet unitSquare ε))
  have hS_meas : MeasurableSet S :=
    measurableSet_ball.inter (isOpen_unitSquare.measurableSet.diff isClosed_closure.measurableSet)
  let h₀ : Euc (Fin 2) → ℝ := fun x ↦ min (x 0) (x 1) / (x 0 ^ 2 + x 1 ^ 2)
  have hh₀_meas : Measurable h₀ :=
    ((PiLp.continuous_apply 2 _ 0).measurable.min (PiLp.continuous_apply 2 _ 1).measurable).div
      (((PiLp.continuous_apply 2 _ 0).measurable.pow_const 2).add
        ((PiLp.continuous_apply 2 _ 1).measurable.pow_const 2))
  have hae_eq : (fun x ↦ |⟪gradient (frontierDist unitSquare) x, whitneyField x⟫|) =ᵐ[
      volume.restrict S] h₀ := by
    rw [EventuallyEq, ae_restrict_iff' hS_meas]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp volume_diagonal_eq_zero] with x hdiag hxS
    have hxQ : x ∈ openCube ![0, 0] ![1, 1] := unitSquare_def ▸ hxS.2.1
    rcases lt_or_gt_of_ne hdiag with hlt | hgt
    · rw [gradient_frontierDist_unitSquare_of_lt_fst ⟨hxS.1, hxS.2.1⟩ hlt,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [h₀, min_eq_left hlt.le, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial,
        mul_one, mul_zero, add_zero, whitneyField_apply]
      exact abs_of_nonneg (div_nonneg (mem_openCube.mp hxQ 0).1.le (by positivity))
    · rw [gradient_frontierDist_unitSquare_of_lt_snd ⟨hxS.1, hxS.2.1⟩ hgt,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [h₀, min_eq_right hgt.le, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial,
        mul_zero, mul_one, zero_add, whitneyField_apply]
      exact abs_of_nonneg (div_nonneg (mem_openCube.mp hxQ 1).1.le (by positivity))
  let k₁ : ℝ × ℝ → ℝ≥0∞ := ((Ioc 0 ε) ×ˢ (univ : Set ℝ)).indicator
    fun p ↦ ENNReal.ofReal (p.1 / (p.1 ^ 2 + p.2 ^ 2))
  have hk₁_meas : Measurable k₁ := ((measurable_fst.div ((measurable_fst.pow_const 2).add
    (measurable_snd.pow_const 2))).ennreal_ofReal).indicator
    (measurableSet_Ioc.prod MeasurableSet.univ)
  have hle_pt (x : Euc (Fin 2)) :
      S.indicator (fun y ↦ ENNReal.ofReal (h₀ y)) x ≤ k₁ (x 0, x 1) + k₁ (x 1, x 0) := by
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS]
      have hxQ : x ∈ openCube ![0, 0] ![1, 1] := unitSquare_def ▸ hxS.2.1
      have hmin_le : min (x 0) (x 1) ≤ ε := by
        rw [← frontierDist_unitSquare_eq_min ⟨hxS.1, hxS.2.1⟩]; by_contra hgt
        exact hxS.2.2 (subset_closure ((parallelSet_eq_setOf_frontierDist_gt hε0
          frontier_unitSquare_nonempty).symm ▸ ⟨hxS.2.1, not_le.mp hgt⟩))
      rcases le_total (x 0) (x 1) with hle | hge
      · have hm1 : (x 0, x 1) ∈ Ioc 0 ε ×ˢ (univ : Set ℝ) :=
          ⟨⟨(mem_openCube.mp hxQ 0).1, (min_eq_left hle).symm.trans_le hmin_le⟩, trivial⟩
        exact le_self_add.trans' (by simp [h₀, min_eq_left hle, k₁, indicator_of_mem hm1])
      · have hm2 : (x 1, x 0) ∈ Ioc 0 ε ×ˢ (univ : Set ℝ) :=
          ⟨⟨(mem_openCube.mp hxQ 1).1, (min_eq_right hge).symm.trans_le hmin_le⟩, trivial⟩
        exact le_add_self.trans'
          (by simp [h₀, min_eq_right hge, k₁, indicator_of_mem hm2, add_comm (x 0 ^ 2)])
    · simp [hxS]
  have hlint₁ : ∫⁻ p : ℝ × ℝ, k₁ p = ENNReal.ofReal (Real.pi * ε) := by
    rw [Measure.volume_eq_prod, lintegral_prod _ hk₁_meas.aemeasurable]
    have hrow (a : ℝ) : ∫⁻ b : ℝ, k₁ (a, b) =
        (Ioc 0 ε).indicator (fun _ ↦ ENNReal.ofReal Real.pi) a := by
      by_cases ha : a ∈ Ioc 0 ε
      · simp_rw [show ∀ b, k₁ (a, b) = ENNReal.ofReal (a / (a ^ 2 + b ^ 2)) from fun b ↦
          indicator_of_mem (⟨ha, trivial⟩ : (a, b) ∈ Ioc 0 ε ×ˢ univ) _, indicator_of_mem ha]
        rw [← ofReal_integral_eq_lintegral_ofReal
          ((integrable_inv_one_add_mul_sq (inv_ne_zero ha.1.ne')).const_mul a⁻¹ |>.congr
            (ae_of_all _ fun b ↦ by field_simp [ha.1.ne']))
          (ae_of_all _ fun _ ↦ div_nonneg ha.1.le (by positivity)),
          integral_poissonKernel_eq_pi ha.1]
      · simp [show ∀ b, k₁ (a, b) = 0 from fun b ↦
          indicator_of_notMem (fun hm : (a, b) ∈ Ioc 0 ε ×ˢ univ ↦ ha hm.1) _, ha]
    simp_rw [hrow, lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc,
      sub_zero, ← ENNReal.ofReal_mul Real.pi_pos.le]
  have hlint_swap : ∫⁻ p : ℝ × ℝ, k₁ p.swap = ENNReal.ofReal (Real.pi * ε) := by
    rw [← hlint₁, Measure.volume_eq_prod, ← Measure.measurePreserving_swap.lintegral_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding k₁]
  have hlint_bound : ∫⁻ x in S, ENNReal.ofReal (h₀ x) ≤ ENNReal.ofReal (2 * Real.pi * ε) := by
    rw [← lintegral_indicator hS_meas]; refine (lintegral_mono hle_pt).trans_eq ?_
    rw [lintegral_euc_eq_prod, show (∫⁻ p : ℝ × ℝ, (k₁ (!₂[p.1, p.2] 0, !₂[p.1, p.2] 1) +
        k₁ (!₂[p.1, p.2] 1, !₂[p.1, p.2] 0))) = ∫⁻ p : ℝ × ℝ, (k₁ p + k₁ p.swap) from
      lintegral_congr fun _ ↦ by simp [Prod.swap], lintegral_add_left hk₁_meas, hlint₁, hlint_swap,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  have hh₀_nonneg : 0 ≤ᶠ[ae (volume.restrict S)] h₀ :=
    (ae_restrict_iff' hS_meas).mpr (ae_of_all _ fun x hxS ↦ by
      have hxQ : x ∈ openCube ![0, 0] ![1, 1] := unitSquare_def ▸ hxS.2.1
      exact div_nonneg (le_min (mem_openCube.mp hxQ 0).1.le (mem_openCube.mp hxQ 1).1.le)
        (by positivity))
  change ε⁻¹ * ∫ x in S, |⟪gradient (frontierDist unitSquare) x, whitneyField x⟫| ≤ 2 * Real.pi
  rw [integral_congr_ae hae_eq,
    integral_eq_lintegral_of_nonneg_ae hh₀_nonneg hh₀_meas.aestronglyMeasurable]
  have hle_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_bound
  rw [ENNReal.toReal_ofReal (by positivity)] at hle_real
  exact (mul_le_mul_of_nonneg_left hle_real (inv_nonneg.mpr hε0.le)).trans_eq
    (by field_simp [hε0.ne'])

private noncomputable def swapLIE : Euc (Fin 2) ≃ₗᵢ[ℝ] Euc (Fin 2) where
  toFun x := !₂[x 1, x 0]
  invFun x := !₂[x 1, x 0]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_euc_two, norm_sq_euc_two]
    simp [add_comm]
private lemma swapLIE_inner_left (u v : Euc (Fin 2)) : ⟪swapLIE u, v⟫ = ⟪u, swapLIE v⟫ := by
  simp only [swapLIE, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]; ring
private lemma measurePreserving_swapLIE : MeasurePreserving swapLIE volume volume := by
  have heq : (swapLIE : Euc (Fin 2) → Euc (Fin 2)) =
      prodToEucEquiv ∘ Prod.swap ∘ prodToEucEquiv.symm := by ext x i; fin_cases i <;> rfl
  rw [heq]; exact measurePreserving_prodToEucEquiv.comp
    (Measure.measurePreserving_swap.comp measurePreserving_prodToEucEquiv.symm)

private lemma setIntegral_lowerTriangle_whitneyField {φ : Euc (Fin 2) → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ∫ x in {x ∈ unitSquare | x 1 < x 0}, ⟪gradient φ x, whitneyField x⟫ =
      (∫ y in Ioo (0 : ℝ) 1, φ !₂[1, y] / (1 + y ^ 2)) - (Real.pi / 4) * φ 0 := by
  let T₁ : Set (Euc (Fin 2)) := {x ∈ unitSquare | x 1 < x 0}
  have hT₁_meas : MeasurableSet T₁ := (isOpen_unitSquare.inter
    (isOpen_lt (PiLp.continuous_apply 2 _ 1) (PiLp.continuous_apply 2 _ 0))).measurableSet
  rw [setIntegral_polarSector_whitneyField (A := Ioo (0 : ℝ) (Real.pi / 4))
    (ρ := fun θ ↦ (Real.cos θ)⁻¹) (B := 2) hφ measurableSet_Ioo
    (fun _ hθ ↦ ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩)
    Real.continuous_cos.measurable.inv
    (fun θ hθ ↦ inv_pos.mpr (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩))
    (fun θ hθ ↦ by
      have hc : √2 / 2 ≤ Real.cos θ := Real.cos_pi_div_four ▸
        Real.antitoneOn_cos ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ.2.le
      have h2 : (1 : ℝ) / 2 ≤ √2 / 2 := by
        have : (1 : ℝ) ^ 2 ≤ (√2) ^ 2 := by rw [Real.sq_sqrt zero_le_two]; norm_num
        linarith [le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg 2) this]
      exact (inv_le_inv₀ (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩) (by positivity)).mpr
          (h2.trans hc) |>.trans_eq (by norm_num))
    hT₁_meas fun {r θ} hr0 hθ ↦ by
      simp only [T₁, Set.mem_ofPred_eq, unitSquare_def, mem_openCube, Fin.forall_fin_two, mem_Ioo,
        unitAngle, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      refine ⟨fun ⟨⟨⟨hc0, hc1⟩, ⟨hs0, _⟩⟩, hlt⟩ ↦ ?_, fun ⟨⟨hθ0, hθ4⟩, hrinv⟩ ↦ ?_⟩
      · have hcos : 0 < Real.cos θ := pos_of_mul_pos_right hc0 hr0.le
        have hsin : 0 < Real.sin θ := pos_of_mul_pos_right hs0 hr0.le
        have hθ0 : 0 < θ := by
          by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hneg
          · simp at hsin
          · linarith [Real.sin_neg θ ▸ Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hneg)
              (by linarith [hθ.1])]
        have hθpi2 : θ < Real.pi / 2 := by
          by_contra hge; linarith [Real.cos_pi_sub θ, Real.cos_nonneg_of_mem_Icc
            (x := Real.pi - θ) ⟨by linarith [hθ.2], by linarith [not_lt.mp hge]⟩]
        have htan1 : Real.tan θ < Real.tan (Real.pi / 4) := by
          rw [Real.tan_pi_div_four, Real.tan_eq_sin_div_cos, div_lt_one hcos]
          exact lt_of_mul_lt_mul_left hlt hr0.le
        have hθ4 : θ < Real.pi / 4 := by
          by_contra hge; exact htan1.not_ge (Real.strictMonoOn_tan.monotoneOn
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], hθpi2⟩ (not_lt.mp hge))
        exact ⟨⟨hθ0, hθ4⟩, (lt_div_iff₀ hcos).mpr hc1 |>.trans_eq (one_div _)⟩
      · have hcos : 0 < Real.cos θ :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [hθ4]⟩
        have hsin : 0 < Real.sin θ :=
          Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [hθ4, Real.pi_pos])
        have htan : Real.sin θ < Real.cos θ := by
          have ht := Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith [hθ4]⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ4
          rwa [Real.tan_pi_div_four, Real.tan_eq_sin_div_cos, div_lt_one hcos] at ht
        have hrc : r * Real.cos θ < 1 := (lt_div_iff₀ hcos).mp (by simpa [one_div] using hrinv)
        exact ⟨⟨⟨mul_pos hr0 hcos, hrc⟩,
          ⟨mul_pos hr0 hsin, (mul_lt_mul_of_pos_left htan hr0).trans hrc⟩⟩,
          mul_lt_mul_of_pos_left htan hr0⟩]
  have hend {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 4)) :
      (Real.cos θ)⁻¹ • unitAngle θ = !₂[1, Real.tan θ] := by
    have hcos : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩).ne'
    ext i; fin_cases i <;>
      simp [unitAngle, inv_mul_cancel₀ hcos, Real.tan_eq_sin_div_cos, div_eq_inv_mul]
  rw [setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ by rw [hend hθ]]
  have hcont_tan : ContinuousOn (fun θ : ℝ ↦ φ !₂[1, Real.tan θ]) (Icc 0 (Real.pi / 4)) := by
    refine hφ.continuous.comp_continuousOn ((PiLp.continuous_toLp 2 _).continuousOn.comp
      (continuousOn_pi.mpr fun i ↦ ?_) (mapsTo_univ _ _))
    fin_cases i
    · exact continuousOn_const
    · exact Real.continuousOn_tan.mono fun θ hθ ↦ ne_of_gt <|
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  rw [integral_sub ((hcont_tan.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
      (integrableOn_const (hs := by simp [Real.volume_Ioo])),
    setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity)]
  have hsub_atan := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := 1)
    (f := Real.arctan) (f' := fun y ↦ (1 + y ^ 2)⁻¹) (g := fun θ ↦ φ !₂[1, Real.tan θ])
    (fun y _ ↦ Real.hasDerivAt_arctan' y)
    (((continuous_const.add (continuous_id.pow 2)).inv₀ fun y ↦ by dsimp; positivity).continuousOn)
    (hcont_tan.mono <| by
      rintro _ ⟨y, hy, rfl⟩; rw [uIcc_of_le zero_le_one] at hy
      exact ⟨Real.arctan_nonneg.mpr hy.1, Real.arctan_one ▸ Real.arctan_strictMono.monotone hy.2⟩)
  rw [Real.arctan_zero, Real.arctan_one] at hsub_atan
  rw [← hsub_atan, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ by
    simp [Function.comp_apply, Real.tan_arctan, div_eq_mul_inv]

/-- Evaluation of the interior normal trace of `whitneyMeasure` on $Q = (0, 1)^2$ against every
$\varphi \in C_{\mathrm{c}}^1(B_4(0))$. -/
theorem normalTraceC1_whitneyMeasure_unitSquare_eq {φ : Euc (Fin 2) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    normalTraceC1 whitneyDomain whitneyMeasure unitSquare φ =
      (Real.pi / 2) * φ 0 - (∫ y in Ioo (0 : ℝ) 1, φ !₂[1, y] / (1 + y ^ 2)) -
        ∫ x in Ioo (0 : ℝ) 1, φ !₂[x, 1] / (x ^ 2 + 1) := by
  have hint := integrableOn_whitneyField_of_isBounded (s := whitneyDomain) isBounded_ball
  have h0not : (0 : Euc (Fin 2)) ∉ unitSquare := by
    rw [unitSquare_def, mem_openCube, Fin.forall_fin_two]; simp
  have hQsub : unitSquare ⊆ whitneyDomain := isCompactlyContained_unitSquare_whitneyDomain.subset
  rw [normalTraceC1_def, divMeasure_whitneyMeasure, VectorMeasure.integral_smul_vectorMeasure,
    VectorMeasure.integral_mul_toSignedMeasure, integral_dirac, indicator_of_notMem h0not,
    smul_zero, sub_zero, whitneyMeasure_def,
    VectorMeasure.integral_withDensityᵥ (innerSL ℝ) hint
      ((integrable_gradient_vectorMeasure _ hφ hc).integrableOn.integrable_indicator
        isOpen_unitSquare.measurableSet)]
  have hind : ∫ x in whitneyDomain,
      innerSL ℝ (unitSquare.indicator (gradient φ) x) (whitneyField x) =
        ∫ x in unitSquare, ⟪gradient φ x, whitneyField x⟫ := by
    rw [← integral_indicator isOpen_whitneyDomain.measurableSet,
      ← integral_indicator isOpen_unitSquare.measurableSet]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      by_cases hxQ : x ∈ unitSquare <;> simp [hxQ, show x ∈ unitSquare → x ∈ whitneyDomain from
        fun h ↦ hQsub h])
  let T₁ : Set (Euc (Fin 2)) := {x ∈ unitSquare | x 1 < x 0}
  let T₂ : Set (Euc (Fin 2)) := {x ∈ unitSquare | x 0 < x 1}
  have hT₁_meas : MeasurableSet T₁ := (isOpen_unitSquare.inter
    (isOpen_lt (PiLp.continuous_apply 2 _ 1) (PiLp.continuous_apply 2 _ 0))).measurableSet
  have hT₂_meas : MeasurableSet T₂ := (isOpen_unitSquare.inter
    (isOpen_lt (PiLp.continuous_apply 2 _ 0) (PiLp.continuous_apply 2 _ 1))).measurableSet
  have hae_Q : unitSquare =ᵐ[volume] T₁ ∪ T₂ := by
    refine ae_eq_set.mpr ⟨measure_mono_null (fun x ⟨hxQ, hnot⟩ ↦ ?_) volume_diagonal_eq_zero,
      measure_mono_null (fun x ⟨h, hxQ⟩ ↦ hxQ (h.elim (fun h1 : x ∈ T₁ ↦ h1.1)
        fun h2 : x ∈ T₂ ↦ h2.1)) measure_empty⟩
    change x 0 = x 1; by_contra hne
    exact hnot ((lt_or_gt_of_ne hne).elim (fun h ↦ Or.inr ⟨hxQ, h⟩) (fun h ↦ Or.inl ⟨hxQ, h⟩))
  obtain ⟨M, hM⟩ := (continuous_gradient_of_contDiff hφ).bounded_above_of_compact_support
    (hc.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_gradient_subset φ))
  have hint_Q : IntegrableOn (fun x ↦ ⟪gradient φ x, whitneyField x⟫) unitSquare volume :=
    (hint.mono_set hQsub).norm.const_mul (max M 0) |>.mono'
      (continuous_inner.comp_aestronglyMeasurable
        ((continuous_gradient_of_contDiff hφ).aestronglyMeasurable.prodMk
          measurable_whitneyField.aestronglyMeasurable))
      (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le <| (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((hM x).trans (le_max_left M 0)) (norm_nonneg _)))
  have hswap_T₂ : ∫ x in T₂, ⟪gradient φ x, whitneyField x⟫ =
      (∫ x in Ioo (0 : ℝ) 1, φ !₂[x, 1] / (x ^ 2 + 1)) - (Real.pi / 4) * φ 0 := by
    let ψ : Euc (Fin 2) → ℝ := φ ∘ swapLIE
    have hpre_T₂ : swapLIE ⁻¹' T₂ = T₁ := by
      ext x; simp [T₁, T₂, swapLIE, unitSquare_def, mem_openCube, Fin.forall_fin_two, and_comm]
    have hgrad_ψ (x : Euc (Fin 2)) : gradient ψ x = swapLIE (gradient φ (swapLIE x)) := by
      refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
      convert ((hφ.differentiable one_ne_zero (swapLIE x)).hasFDerivAt.comp x
        (swapLIE.toContinuousLinearEquiv.hasFDerivAt (x := x))) using 1
      ext v; simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
        ← inner_gradient_left]
      exact swapLIE_inner_left (gradient φ (swapLIE x)) v
    rw [← measurePreserving_swapLIE.setIntegral_preimage_emb
      swapLIE.toHomeomorph.measurableEmbedding, hpre_T₂,
      setIntegral_congr_fun hT₁_meas fun x _ ↦ by
        have hw : swapLIE (whitneyField (swapLIE x)) = whitneyField x := by
          ext i; fin_cases i <;> simp [swapLIE, whitneyField_apply, add_comm]
        rw [← swapLIE.inner_map_map, ← hgrad_ψ x, hw],
      setIntegral_lowerTriangle_whitneyField (φ := ψ) (hφ.comp swapLIE.contDiff),
      show ψ 0 = φ 0 by simp [ψ]]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by
      simp [ψ, swapLIE, add_comm (1 : ℝ)]
  rw [hind, setIntegral_congr_set hae_Q, setIntegral_union
    (disjoint_left.mpr fun _ (h1 : _ ∈ T₁) (h2 : _ ∈ T₂) ↦ not_lt_of_ge h1.2.le h2.2) hT₂_meas
    (hint_Q.mono_set fun _ (h : _ ∈ T₁) ↦ h.1) (hint_Q.mono_set fun _ (h : _ ∈ T₂) ↦ h.1),
    setIntegral_lowerTriangle_whitneyField hφ, hswap_T₂]; ring

private lemma isOpenPolytopeIn_unitSquare : IsOpenPolytopeIn whitneyDomain unitSquare := by
  let ν : Fin 4 → Euc (Fin 2) := ![!₂[1, 0], !₂[-1, 0], !₂[0, 1], !₂[0, -1]]
  let c : Fin 4 → ℝ := ![0, -1, 0, -1]
  refine isOpenPolytopeIn_iff.mpr ⟨⟨!₂[1 / 2, 1 / 2], by
      rw [unitSquare_def, mem_openCube, Fin.forall_fin_two]; norm_num⟩,
    isCompactlyContained_unitSquare_whitneyDomain.isCompact_closure.isBounded.subset subset_closure,
    isCompactlyContained_unitSquare_whitneyDomain.closure_subset, 4, ν, c,
    fun k ↦ by fin_cases k <;> simp [ν, norm_euc_two], ?_⟩
  ext x; rw [unitSquare_def, mem_openCube, Fin.forall_fin_two, mem_iInter]
  simp only [Set.mem_ofPred_eq]
  have hall : (∀ k : Fin 4, c k < ⟪x, ν k⟫) ↔
      0 < x 0 ∧ -1 < -x 0 ∧ 0 < x 1 ∧ -1 < -x 1 := by
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
    simp [ν, c, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  rw [hall]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mem_Ioo]
  exact ⟨fun ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ ↦ ⟨h0, by linarith, h2, by linarith⟩,
    fun ⟨h0, h1, h2, h3⟩ ↦ ⟨⟨h0, by linarith⟩, ⟨h2, by linarith⟩⟩⟩

private lemma interiorUnitNormal_unitSquare_edge (i : Fin 2) {x : Euc (Fin 2)}
    (hother : x (1 - i) ∈ Ioo (0 : ℝ) 1) :
    (x i = 0 → interiorUnitNormal unitSquare x = EuclideanSpace.single i 1) ∧
    (x i = 1 → interiorUnitNormal unitSquare x = -EuclideanSpace.single i 1) := by
  have hU := isOpenPolytopeIn_unitSquare
  have he (y : Euc (Fin 2)) : ⟪y, EuclideanSpace.single i 1⟫ = y i := by
    rw [EuclideanSpace.inner_single_right]; simp
  have h0k (k : Fin 2) : (![0, 0] : Fin 2 → ℝ) k = 0 := by fin_cases k <;> rfl
  have h1k (k : Fin 2) : (![1, 1] : Fin 2 → ℝ) k = 1 := by fin_cases k <;> rfl
  refine ⟨fun hxi0 ↦ ?_, fun hxi1 ↦ ?_⟩
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
      ((isOpen_lt (EuclideanSpace.proj i).continuous continuous_const).inter
        (isOpen_Ioo.preimage (EuclideanSpace.proj (1 - i)).continuous) :
        IsOpen {y : Euc (Fin 2) | y i < 1 ∧ y (1 - i) ∈ Ioo 0 1}) x ⟨by simp [hxi0], hother⟩
    refine hU.interiorUnitNormal_eq_of_inter_ball_eq (by simp) (by rw [he, hxi0]) hr ?_
    ext y; simp only [mem_inter_iff, Set.mem_ofPred_eq, he, unitSquare_def, mem_openCube]
    refine ⟨fun ⟨hyQ, hyb⟩ ↦ ⟨by simpa [h0k i] using (hyQ i).1, hyb⟩,
      fun ⟨hypos, hyb⟩ ↦ ⟨fun k ↦ ?_, hyb⟩⟩
    rw [h0k k, h1k k]; by_cases hki : k = i
    · subst hki; exact ⟨hypos, (hball hyb).1⟩
    · have hk : k = 1 - i := by fin_cases i <;> fin_cases k <;> simp_all
      subst hk; exact (hball hyb).2
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
      ((isOpen_lt continuous_const (EuclideanSpace.proj i).continuous).inter
        (isOpen_Ioo.preimage (EuclideanSpace.proj (1 - i)).continuous) :
        IsOpen {y : Euc (Fin 2) | 0 < y i ∧ y (1 - i) ∈ Ioo 0 1}) x ⟨by simp [hxi1], hother⟩
    refine hU.interiorUnitNormal_eq_of_inter_ball_eq (by simp) (by rw [inner_neg_right, he, hxi1])
      hr ?_
    ext y; simp only [mem_inter_iff, Set.mem_ofPred_eq, inner_neg_right, he, unitSquare_def,
      mem_openCube]
    refine ⟨fun ⟨hyQ, hyb⟩ ↦ ⟨by linarith [show y i < 1 by simpa [h1k i] using (hyQ i).2], hyb⟩,
      fun ⟨hypos, hyb⟩ ↦ ⟨fun k ↦ ?_, hyb⟩⟩
    rw [h0k k, h1k k]; by_cases hki : k = i
    · subst hki; exact ⟨(hball hyb).1, by linarith⟩
    · have hk : k = 1 - i := by fin_cases i <;> fin_cases k <;> simp_all
      subst hk; exact (hball hyb).2

private def rightOpenEdge : Set (Euc (Fin 2)) := {y | y 0 = 1 ∧ y 1 ∈ Ioo 0 1}
private def topOpenEdge : Set (Euc (Fin 2)) := {y | y 1 = 1 ∧ y 0 ∈ Ioo 0 1}
private lemma measurableSet_rightOpenEdge : MeasurableSet rightOpenEdge :=
  (measurableSet_eq_fun (PiLp.continuous_apply 2 _ 0).measurable measurable_const).inter
    (measurableSet_Ioo.preimage (PiLp.continuous_apply 2 _ 1).measurable)
private lemma measurableSet_topOpenEdge : MeasurableSet topOpenEdge :=
  (measurableSet_eq_fun (PiLp.continuous_apply 2 _ 1).measurable measurable_const).inter
    (measurableSet_Ioo.preimage (PiLp.continuous_apply 2 _ 0).measurable)
private noncomputable def sqBoundaryProxy (x : Euc (Fin 2)) : ℝ :=
  rightOpenEdge.indicator (fun y ↦ -(1 + y 1 ^ 2)⁻¹) x +
    topOpenEdge.indicator (fun y ↦ -(y 0 ^ 2 + 1)⁻¹) x

private lemma whitney_inner_interiorUnitNormal_ae_eq :
    (fun x ↦ ⟪whitneyField x, interiorUnitNormal unitSquare x⟫) =ᵐ[
      μHE[1].restrict (frontier unitSquare)] sqBoundaryProxy := by
  let corners : Set (Euc (Fin 2)) := {!₂[0, 0], !₂[0, 1], !₂[1, 0], !₂[1, 1]}
  have hcorners_null : μHE[1] corners = 0 := by
    simp only [corners, ← union_singleton]
    exact measure_union_null (measure_union_null (measure_union_null
      (euclideanHausdorffMeasure_singleton_zero _) (euclideanHausdorffMeasure_singleton_zero _))
      (euclideanHausdorffMeasure_singleton_zero _)) (euclideanHausdorffMeasure_singleton_zero _)
  rw [EventuallyEq, ae_restrict_iff' isClosed_frontier.measurableSet]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hcorners_null] with x hxc hxf
  rw [frontier_unitSquare_eq, Set.mem_sdiff, mem_closedCube, mem_openCube] at hxf
  have hx0 := hxf.1 0; have hx1 := hxf.1 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mem_Icc] at hx0 hx1
  have hnot_open : ¬ (x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1) := fun h ↦
    hxf.2 fun i ↦ by fin_cases i <;> [exact h.1; exact h.2]
  have hmem_c (a b : ℝ) (ha : x 0 = a) (hb : x 1 = b) : x = !₂[a, b] := by
    ext i; fin_cases i <;> [exact ha; exact hb]
  rcases eq_or_lt_of_le hx0.1 with hx0_0 | hx0_gt
  · have hx1_in : x 1 ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hx1.1 fun h ↦ hxc (Or.inl (hmem_c 0 0 hx0_0.symm h.symm)),
       lt_of_le_of_ne hx1.2 fun h ↦ hxc (Or.inr (Or.inl (hmem_c 0 1 hx0_0.symm h)))⟩
    rw [(interiorUnitNormal_unitSquare_edge 0 hx1_in).1 hx0_0.symm,
      EuclideanSpace.inner_single_right, sqBoundaryProxy,
      indicator_of_notMem (fun h : x ∈ rightOpenEdge ↦ by linarith [h.1]),
      indicator_of_notMem (fun h : x ∈ topOpenEdge ↦ hx1_in.2.ne h.1)]
    simp [whitneyField_apply, hx0_0.symm]
  rcases eq_or_lt_of_le hx0.2 with hx0_1 | hx0_lt
  · have hx1_in : x 1 ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hx1.1 fun h ↦ hxc (Or.inr (Or.inr (Or.inl (hmem_c 1 0 hx0_1 h.symm)))),
       lt_of_le_of_ne hx1.2 fun h ↦ hxc (Or.inr (Or.inr (Or.inr (hmem_c 1 1 hx0_1 h))))⟩
    rw [(interiorUnitNormal_unitSquare_edge 0 hx1_in).2 hx0_1, inner_neg_right,
      EuclideanSpace.inner_single_right, sqBoundaryProxy,
      indicator_of_mem (⟨hx0_1, hx1_in⟩ : x ∈ rightOpenEdge),
      indicator_of_notMem (fun h : x ∈ topOpenEdge ↦ hx1_in.2.ne h.1)]
    simp [whitneyField_apply, hx0_1]
  rcases eq_or_lt_of_le hx1.1 with hx1_0 | hx1_gt
  · have hx0_in : x 0 ∈ Ioo (0 : ℝ) 1 := ⟨hx0_gt, hx0_lt⟩
    rw [(interiorUnitNormal_unitSquare_edge 1 hx0_in).1 hx1_0.symm,
      EuclideanSpace.inner_single_right, sqBoundaryProxy,
      indicator_of_notMem (fun h : x ∈ rightOpenEdge ↦ hx0_in.2.ne h.1),
      indicator_of_notMem (fun h : x ∈ topOpenEdge ↦ by linarith [h.1])]
    simp [whitneyField_apply, hx1_0.symm]
  rcases eq_or_lt_of_le hx1.2 with hx1_1 | hx1_lt
  · have hx0_in : x 0 ∈ Ioo (0 : ℝ) 1 := ⟨hx0_gt, hx0_lt⟩
    rw [(interiorUnitNormal_unitSquare_edge 1 hx0_in).2 hx1_1, inner_neg_right,
      EuclideanSpace.inner_single_right, sqBoundaryProxy,
      indicator_of_notMem (fun h : x ∈ rightOpenEdge ↦ hx0_in.2.ne h.1),
      indicator_of_mem (⟨hx1_1, hx0_in⟩ : x ∈ topOpenEdge)]
    simp [whitneyField_apply, hx1_1]
  exact False.elim (hnot_open ⟨⟨hx0_gt, hx0_lt⟩, ⟨hx1_gt, hx1_lt⟩⟩)

private lemma openEdge_integrable_and_integral (p u : Euc (Fin 2)) (hu : ‖u‖ = 1) (i : Fin 2)
    (hcoord : ∀ t : ℝ, (p + t • u) i = t) {E : Set (Euc (Fin 2))} (hE : E ⊆ frontier unitSquare)
    (hrange : E ⊆ range (fun t : ℝ ↦ p + t • u))
    (hpre : (fun t : ℝ ↦ p + t • u) ⁻¹' E = Ioo 0 1) (hEm : MeasurableSet E)
    {ψ : Euc (Fin 2) → ℝ} (hψ : Continuous ψ) :
    Integrable (E.indicator fun y ↦ -(ψ y / (1 + y i ^ 2))) (μHE[1].restrict (frontier unitSquare))
      ∧ ∫ x, E.indicator (fun y ↦ -(ψ y / (1 + y i ^ 2))) x
          ∂(μHE[1].restrict (frontier unitSquare)) =
        -∫ t in Ioo (0 : ℝ) 1, ψ (p + t • u) / (1 + t ^ 2) := by
  have hiso := isometry_lineEmbed p hu
  have hvol : (μHE[1] : Measure ℝ) = volume := by
    simpa using InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℝ)
  have hres : (μHE[1].restrict (frontier unitSquare)).restrict E =
      ((volume : Measure ℝ).restrict (Ioo 0 1)).map (fun t : ℝ ↦ p + t • u) := by
    rw [Measure.restrict_restrict hEm, inter_eq_left.mpr hE, ← inter_eq_left.mpr hrange,
      ← Measure.restrict_restrict hEm, ← hiso.map_euclideanHausdorffMeasure, hvol,
      hiso.isClosedEmbedding.measurableEmbedding.restrict_map, hpre]
  refine ⟨?_, ?_⟩
  · rw [integrable_indicator_iff hEm, IntegrableOn, hres,
      hiso.isClosedEmbedding.measurableEmbedding.integrable_map_iff]
    refine (((hψ.comp hiso.continuous).div
      ((continuous_const (y := (1 : ℝ))).add (continuous_id.pow 2))
      fun t ↦ by dsimp; positivity).neg.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self |>.congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
    simp [Function.comp_apply, hcoord]
  · rw [integral_indicator hEm, hres, hiso.isClosedEmbedding.measurableEmbedding.integral_map]
    simp_rw [hcoord, integral_neg]

private lemma integrable_and_integral_whitney_frontier_unitSquare {ψ : Euc (Fin 2) → ℝ}
    (hψ : Continuous ψ) :
    Integrable (fun x ↦ ψ x * ⟪whitneyField x, interiorUnitNormal unitSquare x⟫)
        (μHE[1].restrict (frontier unitSquare)) ∧
      ∫ x, ψ x * ⟪whitneyField x, interiorUnitNormal unitSquare x⟫
          ∂(μHE[1].restrict (frontier unitSquare)) =
        -(∫ y in Ioo (0 : ℝ) 1, ψ !₂[1, y] / (1 + y ^ 2)) -
        ∫ x in Ioo (0 : ℝ) 1, ψ !₂[x, 1] / (x ^ 2 + 1) := by
  have hae := whitney_inner_interiorUnitNormal_ae_eq.mono fun x hx ↦ congrArg (ψ x * ·) hx
  have hmul (x : Euc (Fin 2)) : ψ x * sqBoundaryProxy x =
      rightOpenEdge.indicator (fun y ↦ -(ψ y / (1 + y 1 ^ 2))) x +
      topOpenEdge.indicator (fun y ↦ -(ψ y / (1 + y 0 ^ 2))) x := by
    dsimp [sqBoundaryProxy]; by_cases h1 : x ∈ rightOpenEdge <;> by_cases h2 : x ∈ topOpenEdge
    · exact False.elim ((h2.2.2 : x 0 < 1).ne h1.1)
    · simp [h1, h2, div_eq_mul_inv]
    · simp [h1, h2, div_eq_mul_inv, add_comm (1 : ℝ)]
    · simp [h1, h2]
  obtain ⟨hint1, heval1⟩ := openEdge_integrable_and_integral !₂[1, 0] !₂[0, 1]
    (by simp [norm_euc_two]) 1 (fun t ↦ by simp) (E := rightOpenEdge)
    (fun y ⟨hy0, hy1⟩ ↦ by
      rw [frontier_unitSquare_eq]
      simp [mem_closedCube, mem_openCube, Fin.forall_fin_two, hy0, hy1.1.le, hy1.2.le])
    (fun y ⟨hy0, _⟩ ↦ ⟨y 1, by ext i; fin_cases i <;> simp [hy0]⟩)
    (by ext t; simp [rightOpenEdge]) measurableSet_rightOpenEdge hψ
  obtain ⟨hint2, heval2⟩ := openEdge_integrable_and_integral !₂[0, 1] !₂[1, 0]
    (by simp [norm_euc_two]) 0 (fun t ↦ by simp) (E := topOpenEdge)
    (fun y ⟨hy1, hy0⟩ ↦ by
      rw [frontier_unitSquare_eq]
      simp [mem_closedCube, mem_openCube, Fin.forall_fin_two, hy1, hy0.1.le, hy0.2.le])
    (fun y ⟨hy1, _⟩ ↦ ⟨y 0, by ext i; fin_cases i <;> simp [hy1]⟩)
    (by ext t; simp [topOpenEdge]) measurableSet_topOpenEdge hψ
  refine ⟨(hint1.add hint2).congr (hae.mono fun x hx ↦ (hmul x).symm.trans hx.symm), ?_⟩
  have hr (y : ℝ) : (!₂[1, 0] + y • !₂[0, 1] : Euc (Fin 2)) = !₂[1, y] := by
    ext i; fin_cases i <;> simp
  have ht (x : ℝ) : (!₂[0, 1] + x • !₂[1, 0] : Euc (Fin 2)) = !₂[x, 1] := by
    ext i; fin_cases i <;> simp
  rw [integral_congr_ae hae]; simp_rw [hmul]; rw [integral_add hint1 hint2, heval1, heval2]
  simp_rw [hr, ht]; rw [show ∫ t in Ioo (0 : ℝ) 1, ψ !₂[t, 1] / (1 + t ^ 2) =
    ∫ x in Ioo (0 : ℝ) 1, ψ !₂[x, 1] / (x ^ 2 + 1) from
    setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by simp [add_comm]]; ring

private lemma integrable_whitney_frontier_unitSquare :
    Integrable (fun x ↦ ⟪whitneyField x, interiorUnitNormal unitSquare x⟫)
      (μHE[1].restrict (frontier unitSquare)) := by
  simpa using (integrable_and_integral_whitney_frontier_unitSquare (ψ := fun _ ↦ 1)
    continuous_const).1

private lemma integral_mul_whitney_frontier_unitSquare {ψ : Euc (Fin 2) → ℝ} (hψ : Continuous ψ) :
    ∫ x, ψ x * ⟪whitneyField x, interiorUnitNormal unitSquare x⟫
        ∂(μHE[1].restrict (frontier unitSquare)) =
      -(∫ y in Ioo (0 : ℝ) 1, ψ !₂[1, y] / (1 + y ^ 2)) -
      ∫ x in Ioo (0 : ℝ) 1, ψ !₂[x, 1] / (x ^ 2 + 1) :=
  (integrable_and_integral_whitney_frontier_unitSquare hψ).2

/-- Interior-normal trace measure
$\frac{\pi}{2}\delta_0 + (\mathbf{F} \cdot \nu_{\partial Q})\,\mathcal{H}^1 \mathbin{\llcorner}
\partial Q$ of `whitneyMeasure` on $Q = (0, 1)^2$. -/
noncomputable def whitneyCubeTraceMeasure : SignM 2 :=
  (Real.pi / 2 : ℝ) • (Measure.dirac 0).toSignedMeasure +
    (μHE[1].restrict (frontier unitSquare)).withDensityᵥ
      (fun x ↦ ⟪whitneyField x, interiorUnitNormal unitSquare x⟫)

theorem whitneyCubeTraceMeasure_def :
    whitneyCubeTraceMeasure = (Real.pi / 2 : ℝ) • (Measure.dirac 0).toSignedMeasure +
      (μHE[1].restrict (frontier unitSquare)).withDensityᵥ
        (fun x ↦ ⟪whitneyField x, interiorUnitNormal unitSquare x⟫) := (rfl)

/-- Under the interior-normal convention, the normal trace of `whitneyMeasure` on $Q = (0, 1)^2$ is
represented by `whitneyCubeTraceMeasure`. -/
theorem hasNormalTraceMeasure_whitneyMeasure_unitSquare :
    HasNormalTraceMeasure whitneyDomain whitneyMeasure unitSquare whitneyCubeTraceMeasure := by
  have hfr_sub : frontier unitSquare ⊆ whitneyDomain :=
    frontier_subset_closure.trans isCompactlyContained_unitSquare_whitneyDomain.closure_subset
  refine hasNormalTraceMeasure_iff.mpr ⟨((isConcentratedOn_dirac
    isOpen_whitneyDomain.measurableSet (mem_ball_self (by norm_num))).smul _).add
      (isConcentratedOn_withDensityᵥ_of_subset μHE[1] isOpen_whitneyDomain.measurableSet hfr_sub _),
    fun φ hφ hc _ ↦ ?_⟩
  rw [normalTraceC1_whitneyMeasure_unitSquare_eq hφ hc, whitneyCubeTraceMeasure_def,
    VectorMeasure.integral_add_vectorMeasure (hφ.continuous.integrable_of_hasCompactSupport hc)
      (hφ.continuous.integrable_of_hasCompactSupport hc),
    VectorMeasure.integral_smul_vectorMeasure, VectorMeasure.integral_mul_toSignedMeasure,
    integral_dirac, smul_eq_mul,
    VectorMeasure.integral_mul_withDensityᵥ integrable_whitney_frontier_unitSquare,
    integral_mul_whitney_frontier_unitSquare hφ.continuous]; ring

private lemma dirac_zero_toSignedMeasure_singleton :
    (Measure.dirac (0 : Euc (Fin 2))).toSignedMeasure ({0} : Set (Euc (Fin 2))) = 1 := by
  rw [Measure.toSignedMeasure_apply_measurable (measurableSet_singleton _), Measure.real,
    Measure.dirac_apply_of_mem (mem_singleton _), ENNReal.toReal_one]
private lemma withDensityᵥ_whitney_singleton_zero :
    ((μHE[1].restrict (frontier unitSquare)).withDensityᵥ
      (fun x ↦ ⟪whitneyField x, interiorUnitNormal unitSquare x⟫))
        ({0} : Set (Euc (Fin 2))) = 0 := by
  rw [withDensityᵥ_apply integrable_whitney_frontier_unitSquare (measurableSet_singleton _),
    Measure.restrict_restrict (measurableSet_singleton _), Measure.restrict_eq_zero.mpr
      (measure_mono_null inter_subset_left (euclideanHausdorffMeasure_singleton_zero 0)),
    integral_zero_measure]

/-- The half-space normal trace measure assigns mass $\pi$ to $\{0\}$. -/
@[simp] theorem whitneyHalfSpaceTraceMeasure_singleton_zero :
    whitneyHalfSpaceTraceMeasure ({0} : Set (Euc (Fin 2))) = Real.pi := by
  rw [whitneyHalfSpaceTraceMeasure_def, smul_apply, dirac_zero_toSignedMeasure_singleton,
    smul_eq_mul, mul_one]

/-- The unit-square normal trace measure assigns mass $\pi / 2$ to $\{0\}$. -/
@[simp] theorem whitneyCubeTraceMeasure_singleton_zero :
    whitneyCubeTraceMeasure ({0} : Set (Euc (Fin 2))) = Real.pi / 2 := by
  rw [whitneyCubeTraceMeasure_def, add_apply, smul_apply, dirac_zero_toSignedMeasure_singleton,
    smul_eq_mul, mul_one, withDensityᵥ_whitney_singleton_zero, add_zero]

/-- Total normal flux of `whitneyMeasure` across $\partial Q$ vanishes:
$(\mathbf{F} \cdot \nu)_{\partial Q}(\partial Q) = \frac{\pi}{2} - \frac{\pi}{2} = 0$, matching
$(\mathrm{div}\,\mathbf{F})(Q) = 0$. -/
theorem whitneyCubeTraceMeasure_frontier_unitSquare :
    whitneyCubeTraceMeasure (frontier unitSquare) = 0 := by
  have hatan : ∫ t in Ioo (0 : ℝ) 1, (1 + t ^ 2)⁻¹ = Real.pi / 4 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ Real.hasDerivAt_arctan' t)
        (((continuous_const.add (continuous_id.pow 2)).inv₀
          fun t ↦ by dsimp; positivity).intervalIntegrable 0 1),
      Real.arctan_one, Real.arctan_zero, sub_zero]
  have hsurf : ∫ x, ⟪whitneyField x, interiorUnitNormal unitSquare x⟫
      ∂(μHE[1].restrict (frontier unitSquare)) = -(Real.pi / 2) := by
    have h1 := integral_mul_whitney_frontier_unitSquare (ψ := fun _ ↦ 1) continuous_const
    simp only [one_mul, one_div] at h1
    rw [h1, hatan, show ∫ t in Ioo (0 : ℝ) 1, (t ^ 2 + 1)⁻¹ = Real.pi / 4 by
      simpa [add_comm] using hatan]; ring
  rw [whitneyCubeTraceMeasure_def, add_apply, smul_apply,
    Measure.toSignedMeasure_apply_measurable isClosed_frontier.measurableSet, Measure.real,
    Measure.dirac_apply_of_mem zero_mem_frontier_unitSquare, ENNReal.toReal_one, smul_eq_mul,
    mul_one, withDensityᵥ_apply integrable_whitney_frontier_unitSquare
      isClosed_frontier.measurableSet,
    Measure.restrict_restrict isClosed_frontier.measurableSet, inter_self, hsurf]; ring

private lemma zero_mem_frontier_coordHalfSpacePos :
    (0 : Euc (Fin 2)) ∈ frontier (coordHalfSpacePos 0 0) := by
  rw [frontier, (isOpen_coordHalfSpacePos 0 0).interior_eq]
  refine ⟨Metric.mem_closure_iff.mpr fun r hr ↦ ⟨!₂[r / 2, 0], ?_, ?_⟩,
    by rw [mem_coordHalfSpacePos]; simp⟩
  · rw [mem_coordHalfSpacePos]; simp [half_pos hr]
  · rw [dist_zero_left, norm_euc_two]; simp [Real.sqrt_sq (half_pos hr).le, half_lt_self hr]

private lemma fst_eq_zero_of_mem_frontier_coordHalfSpacePos {x : Euc (Fin 2)}
    (hx : x ∈ frontier (coordHalfSpacePos 0 0)) : x 0 = 0 := by
  rw [frontier, (isOpen_coordHalfSpacePos 0 0).interior_eq] at hx
  exact le_antisymm (not_lt.mp (mt mem_coordHalfSpacePos.mpr hx.2))
    (closure_minimal (fun _ hy ↦ (mem_coordHalfSpacePos.mp hy).le)
      (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)) hx.1)

private lemma restrict_traceMeasures_of_mem_of_fst_eq_zero {S : Set (Euc (Fin 2))}
    (hS : MeasurableSet S) (h0 : (0 : Euc (Fin 2)) ∈ S) (hfst : ∀ x ∈ S, x 0 = 0) :
    whitneyCubeTraceMeasure.restrict S = (Real.pi / 2 : ℝ) • (Measure.dirac 0).toSignedMeasure ∧
      whitneyHalfSpaceTraceMeasure.restrict S = whitneyHalfSpaceTraceMeasure := by
  have hdirac : (Measure.dirac 0).toSignedMeasure.restrict S = (Measure.dirac 0).toSignedMeasure :=
    VectorMeasure.ext fun E hE ↦ by
      rw [VectorMeasure.restrict_apply _ hS hE,
        Measure.toSignedMeasure_apply_measurable (hE.inter hS),
        Measure.toSignedMeasure_apply_measurable hE]
      by_cases h0E : (0 : Euc (Fin 2)) ∈ E <;> simp [Measure.real, hE, hS, h0E, h0]
  have hwd : ((μHE[1].restrict (frontier unitSquare)).withDensityᵥ
      (fun x ↦ ⟪whitneyField x, interiorUnitNormal unitSquare x⟫)).restrict S = 0 :=
    VectorMeasure.ext fun E hE ↦ by
      rw [VectorMeasure.restrict_apply _ hS hE, zero_apply,
        withDensityᵥ_apply integrable_whitney_frontier_unitSquare (hE.inter hS),
        setIntegral_congr_ae (hE.inter hS)
          (whitney_inner_interiorUnitNormal_ae_eq.mono fun x hx _ ↦ hx),
        setIntegral_congr_fun (hE.inter hS) (g := 0) fun x hx ↦ by
          have hx0 := hfst x hx.2
          have hne1 : x ∉ rightOpenEdge := fun h ↦ by linarith [h.1]
          have hne2 : x ∉ topOpenEdge := fun h ↦ by linarith [h.2.1]
          simp [sqBoundaryProxy, indicator_of_notMem hne1, indicator_of_notMem hne2]]
      simp
  exact ⟨by rw [whitneyCubeTraceMeasure_def, VectorMeasure.restrict_add,
      VectorMeasure.restrict_smul, hdirac, hwd, add_zero],
    by rw [whitneyHalfSpaceTraceMeasure_def, VectorMeasure.restrict_smul, hdirac]⟩

/-- Restriction of the unit-square normal trace measure to the common boundary
$\partial Q \cap \partial H$ equals $\frac{\pi}{2}\delta_0$. -/
theorem whitneyCubeTraceMeasure_restrict_inter_frontier :
    whitneyCubeTraceMeasure.restrict (frontier unitSquare ∩ frontier (coordHalfSpacePos 0 0)) =
      (Real.pi / 2 : ℝ) • (Measure.dirac 0).toSignedMeasure :=
  (restrict_traceMeasures_of_mem_of_fst_eq_zero
    (isClosed_frontier.measurableSet.inter isClosed_frontier.measurableSet)
    ⟨zero_mem_frontier_unitSquare, zero_mem_frontier_coordHalfSpacePos⟩
    fun _ hx ↦ fst_eq_zero_of_mem_frontier_coordHalfSpacePos hx.2).1

/-- Restriction of the half-space normal trace measure to the common boundary
$\partial Q \cap \partial H$ equals $\pi\delta_0$. -/
theorem whitneyHalfSpaceTraceMeasure_restrict_inter_frontier :
    whitneyHalfSpaceTraceMeasure.restrict
      (frontier unitSquare ∩ frontier (coordHalfSpacePos 0 0)) = whitneyHalfSpaceTraceMeasure :=
  (restrict_traceMeasures_of_mem_of_fst_eq_zero
    (isClosed_frontier.measurableSet.inter isClosed_frontier.measurableSet)
    ⟨zero_mem_frontier_unitSquare, zero_mem_frontier_coordHalfSpacePos⟩
    fun _ hx ↦ fst_eq_zero_of_mem_frontier_coordHalfSpacePos hx.2).2

/-- **Corner concentration counterexample**: the normal trace measures of `whitneyMeasure` on
$Q = (0, 1)^2$ and $H = (0, \infty) \times \mathbb{R}$ disagree on their common boundary
$\partial Q \cap \partial H$. -/
theorem whitneyCubeTraceMeasure_restrict_ne_halfSpace :
    whitneyCubeTraceMeasure.restrict (frontier unitSquare ∩ frontier (coordHalfSpacePos 0 0)) ≠
      whitneyHalfSpaceTraceMeasure.restrict
        (frontier unitSquare ∩ frontier (coordHalfSpacePos 0 0)) := by
  intro heq
  rw [whitneyCubeTraceMeasure_restrict_inter_frontier,
    whitneyHalfSpaceTraceMeasure_restrict_inter_frontier] at heq
  have heval := congrArg (fun ν : SignM 2 ↦ ν ({0} : Set (Euc (Fin 2)))) heq
  rw [whitneyHalfSpaceTraceMeasure_singleton_zero, smul_apply, dirac_zero_toSignedMeasure_singleton,
    smul_eq_mul, mul_one] at heval; linarith [Real.pi_pos]

/-- Even on arbitrarily small balls $B_r(0)$ around the corner $(0, 0)$, the normal trace measures
on $Q$ and $H$ disagree on $B_r(0) \cap \partial Q \cap \partial H$. -/
theorem whitneyCubeTraceMeasure_restrict_ball_ne_halfSpace {r : ℝ} (hr : 0 < r) :
    whitneyCubeTraceMeasure.restrict
      (ball 0 r ∩ (frontier unitSquare ∩ frontier (coordHalfSpacePos 0 0))) ≠
    whitneyHalfSpaceTraceMeasure.restrict
      (ball 0 r ∩ (frontier unitSquare ∩ frontier (coordHalfSpacePos 0 0))) := by
  obtain ⟨h1, h2⟩ := restrict_traceMeasures_of_mem_of_fst_eq_zero
    (measurableSet_ball.inter (isClosed_frontier.measurableSet.inter
      isClosed_frontier.measurableSet))
    ⟨mem_ball_self hr, zero_mem_frontier_unitSquare, zero_mem_frontier_coordHalfSpacePos⟩
    fun _ hx ↦ fst_eq_zero_of_mem_frontier_coordHalfSpacePos hx.2.2
  intro heq; rw [h1, h2] at heq
  have heval := congrArg (fun ν : SignM 2 ↦ ν ({0} : Set (Euc (Fin 2)))) heq
  rw [whitneyHalfSpaceTraceMeasure_singleton_zero, smul_apply, dirac_zero_toSignedMeasure_singleton,
    smul_eq_mul, mul_one] at heval; linarith [Real.pi_pos]

/-- Refutation of the negative corner coefficient $-\frac{\pi}{2}\delta_0 + (\mathbf{F} \cdot
\nu_{\partial Q})\,\mathcal{H}^1 \mathbin{\llcorner} \partial Q$ under the interior-normal
convention. -/
theorem not_hasNormalTraceMeasure_whitneyMeasure_unitSquare_negCorner :
    ¬ HasNormalTraceMeasure whitneyDomain whitneyMeasure unitSquare
        (-(Real.pi / 2 : ℝ) • (Measure.dirac 0).toSignedMeasure +
          (μHE[1].restrict (frontier unitSquare)).withDensityᵥ
            (fun x ↦ ⟪whitneyField x, interiorUnitNormal unitSquare x⟫)) := by
  intro hbad
  have heval := congrArg (fun ν : SignM 2 ↦ ν ({0} : Set (Euc (Fin 2))))
    (hasNormalTraceMeasure_whitneyMeasure_unitSquare.unique isOpen_whitneyDomain hbad)
  rw [whitneyCubeTraceMeasure_singleton_zero, add_apply, neg_smul, neg_apply, smul_apply,
    dirac_zero_toSignedMeasure_singleton, smul_eq_mul, mul_one,
    withDensityᵥ_whitney_singleton_zero, add_zero] at heval; linarith [Real.pi_pos]

/-- Refutation of the exterior-normal sign `-whitneyCubeTraceMeasure` on $Q = (0, 1)^2$ under the
interior-normal convention. -/
theorem not_hasNormalTraceMeasure_whitneyMeasure_unitSquare_exteriorSign :
    ¬ HasNormalTraceMeasure whitneyDomain whitneyMeasure unitSquare (-whitneyCubeTraceMeasure) := by
  intro hbad
  have heval := congrArg (fun ν : SignM 2 ↦ ν ({0} : Set (Euc (Fin 2))))
    (hasNormalTraceMeasure_whitneyMeasure_unitSquare.unique isOpen_whitneyDomain hbad)
  rw [neg_apply, whitneyCubeTraceMeasure_singleton_zero] at heval; linarith [Real.pi_pos]

end WhitneyUnitSquare

end Papers.arxiv_2410_09214
