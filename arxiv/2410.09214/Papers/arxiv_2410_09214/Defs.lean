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

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Papers.arxiv_2410_09214.Preliminaries
import TauCeti.Analysis.Distribution.Mass.PolarDensity
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Signed
import TauCeti.MeasureTheory.VectorMeasure.Uniqueness
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Extended Divergence-Measure Fields and Distributional Normal Traces

This module formalizes extended divergence-measure vector fields $\mathcal{DM}^{\mathrm{ext}}
(\Omega)$ and $\mathcal{DM}^p(\Omega)$ and distributional and measure-representable normal traces
on Borel subsets in $\mathbb{R}^n$:

1. **Extended and $L^p$ divergence-measure fields** (Definition 2.3): `divTotalVariation`,
   `lpDivTotalVariation`, `IsExtendedDivMeasure`, `IsLpDivMeasure`, Riesz representation
   (`existsUnique_divMeasure`) constructing `divMeasure` and `lpDivMeasure`, open and outer-regular
   total-variation identities, algebraic closure, open restriction, compact-support zero-extension,
   and the norms `extDivMeasureNorm` and `lpDivMeasureNorm`.
2. **Distributional normal traces and measure representation** (Definition 2.4 and Lemma 2.6):
   `normalTraceC1`, `normalTraceDist` satisfying $\langle \mathbf{F} \cdot \nu, \cdot
   \rangle_{\partial E} = \mathrm{div}(\mathbf{1}_E\mathbf{F}) - \mathbf{1}_E\,\mathrm{div}\,
   \mathbf{F}$ in $\mathcal{D}'(\Omega)$, `HasNormalTraceMeasure`, and Lemma 2.6.

## Main declarations

* `divTotalVariation`, `IsExtendedDivMeasure`, `divMeasure`, `extDivMeasureNorm`,
  `existsUnique_divMeasure`, `variation_divMeasure_open`, `variation_divMeasure_eq_iInf_isOpen`.
* `lpDivTotalVariation`, `IsLpDivMeasure`, `lpDivMeasure`, `lpDivMeasureNorm`.
* `signedMeasureDist`, `divDist`, `normalTraceC1`, `normalTraceDist`, `HasNormalTraceMeasure`,
  `exists_hasNormalTraceMeasure_iff`.

## Source correspondence

* Source: `arXiv:2410.09214v1` (`main.tex`).
* Definition 2.3 (`\label{allthetime}`, Eqs. 2.8–2.11, lines 638–678): `divTotalVariation`,
  `IsExtendedDivMeasure`, `existsUnique_divMeasure`, `divMeasure`, `variation_divMeasure_open`,
  `variation_divMeasure_eq_iInf_isOpen`, `extDivMeasureNorm`, `lpDivTotalVariation`,
  `IsLpDivMeasure`, `lpDivMeasure`, `lpDivMeasureNorm`.
* Definition 2.4 (`\label{defn:normal_trace}`, Eqs. 2.12–2.13, lines 688–706) and Lemma 2.6
  (lines 714–732): `normalTraceC1`, `normalTraceDist`, `HasNormalTraceMeasure`,
  `exists_hasNormalTraceMeasure_iff`, `hasNormalTraceMeasure_iff_eq_divMeasure_sub`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_09214

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology ContDiff Distributions RealInnerProductSpace CompactlySupported
  Papers.arxiv_2410_09214

local notation "Euc" => EuclideanSpace ℝ
local notation "VecM" n => VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
local notation "SignM" n => SignedMeasure (EuclideanSpace ℝ (Fin n))
local notation "mulRR" => ContinuousLinearMap.mul ℝ ℝ

/-! ### 1. Euclidean gradient and vector-measure integration helpers -/

section GradientHelpers
variable {n : ℕ}

private lemma gradient_neg_fun (φ : Euc (Fin n) → ℝ) : gradient (-φ) = -gradient φ := by
  ext x i; simp [gradient, fderiv_neg]

private lemma gradient_smul_fun (c : ℝ) (φ : Euc (Fin n) → ℝ) :
    gradient (c • φ) = c • gradient φ := by
  ext x i; rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul ℝ φ]; simp
  · by_cases hd : DifferentiableAt ℝ φ x
    · simp [gradient, fderiv_const_smul hd]
    · have hdc : ¬ DifferentiableAt ℝ (c • φ) x := fun h ↦
        hd (by simpa [smul_smul, inv_mul_cancel₀ hc] using h.const_smul c⁻¹)
      simp [gradient_eq_zero_of_not_differentiableAt hd,
        gradient_eq_zero_of_not_differentiableAt hdc]

private lemma gradient_add_of_contDiff {φ ψ : Euc (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hψ : ContDiff ℝ 1 ψ) : gradient (φ + ψ) = gradient φ + gradient ψ := by
  ext x i
  simp [gradient, fderiv_add (hφ.differentiable one_ne_zero x) (hψ.differentiable one_ne_zero x)]

private lemma continuous_gradient_of_contDiff {φ : Euc (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (gradient φ) :=
  (InnerProductSpace.toDual ℝ (Euc (Fin n))).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)

private lemma tsupport_gradient_subset (φ : Euc (Fin n) → ℝ) :
    tsupport (gradient φ) ⊆ tsupport φ := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport φ); by_contra hx'
  exact hx (by rw [(notMem_tsupport_iff_eventuallyEq.mp hx').gradient_eq]; simp)

private lemma dist_gradient_eq_dist_fderiv (φ ψ : Euc (Fin n) → ℝ) (x : Euc (Fin n)) :
    dist (gradient φ x) (gradient ψ x) = dist (fderiv ℝ φ x) (fderiv ℝ ψ x) :=
  (InnerProductSpace.toDual ℝ (Euc (Fin n))).symm.dist_map (fderiv ℝ φ x) (fderiv ℝ ψ x)

private lemma norm_innerSL_le_one :
    ‖(innerSL ℝ : Euc (Fin n) →L[ℝ] Euc (Fin n) →L[ℝ] ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_; rw [one_mul]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun v ↦ by
    simpa using abs_real_inner_le_norm u v

private lemma integrable_gradient_vectorMeasure (F : VecM n) {φ : Euc (Fin n) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) : F.Integrable (gradient φ) :=
  (continuous_gradient_of_contDiff hφ).integrable_of_hasCompactSupport
    (hc.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_gradient_subset φ))

private lemma abs_integral_gradient_sub_le (F : VecM n) {φ ψ : Euc (Fin n) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ) (hψ : ContDiff ℝ 1 ψ)
    (hcψ : HasCompactSupport ψ) {C : ℝ} (hC : ∀ x, ‖gradient φ x - gradient ψ x‖ ≤ C) :
    |∫ᵛ x, gradient φ x ∂[innerSL ℝ; F] - ∫ᵛ x, gradient ψ x ∂[innerSL ℝ; F]| ≤
      max C 0 * F.variation.real univ := by
  rw [← VectorMeasure.integral_fun_sub (integrable_gradient_vectorMeasure F hφ hcφ)
    (integrable_gradient_vectorMeasure F hψ hcψ), ← Real.norm_eq_abs]
  exact (VectorMeasure.norm_integral_le_of_norm_le_const
    (ae_of_all _ fun x ↦ (hC x).trans (le_max_left _ _))).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left norm_innerSL_le_one (le_max_right _ _))
      measureReal_nonneg).trans_eq (by ring))

private lemma abs_integral_signedMeasure_sub_le (σ : SignM n) {φ ψ : Euc (Fin n) → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ) (hψ : Continuous ψ)
    (hcψ : HasCompactSupport ψ) {C : ℝ} (hC : ∀ x, |φ x - ψ x| ≤ C) :
    |∫ᵛ x, φ x ∂[mulRR; σ] - ∫ᵛ x, ψ x ∂[mulRR; σ]| ≤ max C 0 * σ.variation.real univ := by
  rw [← VectorMeasure.integral_fun_sub (hφ.integrable_of_hasCompactSupport hcφ)
    (hψ.integrable_of_hasCompactSupport hcψ), ← Real.norm_eq_abs]
  have hmul : ‖mulRR‖ ≤ 1 := by simp
  exact (VectorMeasure.norm_integral_le_of_norm_le_const
    (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le ((hC x).trans (le_max_left _ _)))).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (le_max_right _ _))
      measureReal_nonneg).trans_eq (by ring))

private lemma isConcentratedOn_restrict_withDensityᵥ (ν : Measure (Euc (Fin n)))
    {Ω : Set (Euc (Fin n))} (hΩ : MeasurableSet Ω) (f : Euc (Fin n) → Euc (Fin n)) :
    IsConcentratedOn ((ν.restrict Ω).withDensityᵥ f) Ω := by
  rw [isConcentratedOn_iff]
  refine nonpos_iff_eq_zero.mp <| (Measure.variation_withDensityᵥ_le _ _ _).trans ?_
  rw [withDensity_apply _ hΩ.compl, Measure.restrict_restrict hΩ.compl, compl_inter_self,
    setLIntegral_empty]

end GradientHelpers

/-! ### 2. Extended divergence-measure fields and Riesz representation -/

section ExtendedDivMeasure
variable {n : ℕ}

/-- The distributional divergence total variation $|\mathrm{div}\,\mathbf{F}|(\Omega)$ of an
$\mathbb{R}^n$-valued vector measure `F` on `Ω` (Definition 2.3, Eq. 2.8). -/
noncomputable def divTotalVariation (Ω : Set (Euc (Fin n))) (F : VecM n) : ℝ≥0∞ :=
  ⨆ (φ : Euc (Fin n) → ℝ) (_ : ContDiff ℝ 1 φ) (_ : HasCompactSupport φ) (_ : tsupport φ ⊆ Ω)
    (_ : ∀ x, |φ x| ≤ 1), ENNReal.ofReal (∫ᵛ x, gradient φ x ∂[innerSL ℝ; F])

theorem divTotalVariation_def (Ω : Set (Euc (Fin n))) (F : VecM n) :
    divTotalVariation Ω F = ⨆ (φ : Euc (Fin n) → ℝ) (_ : ContDiff ℝ 1 φ) (_ : HasCompactSupport φ)
      (_ : tsupport φ ⊆ Ω) (_ : ∀ x, |φ x| ≤ 1),
      ENNReal.ofReal (∫ᵛ x, gradient φ x ∂[innerSL ℝ; F]) := (rfl)

@[simp] theorem divTotalVariation_zero (Ω : Set (Euc (Fin n))) :
    divTotalVariation Ω (0 : VecM n) = 0 := by simp [divTotalVariation]

theorem le_divTotalVariation {Ω : Set (Euc (Fin n))} {F : VecM n} {φ : Euc (Fin n) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hsupp : tsupport φ ⊆ Ω)
    (hbdd : ∀ x, |φ x| ≤ 1) :
    ENNReal.ofReal (∫ᵛ x, gradient φ x ∂[innerSL ℝ; F]) ≤ divTotalVariation Ω F :=
  le_iSup_of_le φ <| le_iSup_of_le hφ <| le_iSup_of_le hc <| le_iSup_of_le hsupp <|
    le_iSup_of_le hbdd le_rfl

theorem enorm_integral_gradient_le_divTotalVariation {Ω : Set (Euc (Fin n))} {F : VecM n}
    {φ : Euc (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hsupp : tsupport φ ⊆ Ω) (hbdd : ∀ x, |φ x| ≤ 1) :
    ‖∫ᵛ x, gradient φ x ∂[innerSL ℝ; F]‖ₑ ≤ divTotalVariation Ω F := by
  rw [Real.eNorm_eq_ofReal_abs]
  rcases le_total 0 (∫ᵛ x, gradient φ x ∂[innerSL ℝ; F]) with hpos | hneg
  · rw [abs_of_nonneg hpos]; exact le_divTotalVariation hφ hc hsupp hbdd
  · have hneg_int : -(∫ᵛ x, gradient φ x ∂[innerSL ℝ; F]) =
        ∫ᵛ x, gradient (-φ) x ∂[innerSL ℝ; F] := by
      rw [gradient_neg_fun, VectorMeasure.integral_neg]
    rw [abs_of_nonpos hneg, hneg_int]
    exact le_divTotalVariation hφ.neg hc.neg ((tsupport_neg φ).trans_subset hsupp)
      fun x ↦ by simpa using hbdd x

@[simp] theorem divTotalVariation_neg (Ω : Set (Euc (Fin n))) (F : VecM n) :
    divTotalVariation Ω (-F) = divTotalVariation Ω F := by
  have hle (G : VecM n) : divTotalVariation Ω (-G) ≤ divTotalVariation Ω G :=
    iSup_le fun φ ↦ iSup_le fun hφ ↦ iSup_le fun hc ↦ iSup_le fun hsupp ↦ iSup_le fun hbdd ↦ by
      have heq : -(∫ᵛ x, gradient φ x ∂[innerSL ℝ; G]) = ∫ᵛ x, gradient (-φ) x ∂[innerSL ℝ; G] := by
        rw [gradient_neg_fun, VectorMeasure.integral_neg]
      rw [VectorMeasure.integral_neg_vectorMeasure, heq]
      exact le_divTotalVariation hφ.neg hc.neg ((tsupport_neg φ).trans_subset hsupp)
        fun x ↦ by simpa using hbdd x
  exact le_antisymm (hle F) (by simpa using hle (-F))

theorem divTotalVariation_smul (Ω : Set (Euc (Fin n))) (c : ℝ) (F : VecM n) :
    divTotalVariation Ω (c • F) = ‖c‖ₑ * divTotalVariation Ω F := by
  have hle (a : ℝ) (G : VecM n) : divTotalVariation Ω (a • G) ≤ ‖a‖ₑ * divTotalVariation Ω G :=
    iSup_le fun φ ↦ iSup_le fun hφ ↦ iSup_le fun hc ↦ iSup_le fun hsupp ↦ iSup_le fun hbdd ↦ by
      rw [VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul]
      refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
      rw [← Real.eNorm_eq_ofReal_abs, eNorm_mul]
      exact mul_le_mul_right (enorm_integral_gradient_le_divTotalVariation hφ hc hsupp hbdd) _
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul]; simp
  refine le_antisymm (hle c F) ?_
  have hc0 : ‖c‖ₑ ≠ 0 := by simp [hc]
  calc ‖c‖ₑ * divTotalVariation Ω F
    _ = ‖c‖ₑ * divTotalVariation Ω (c⁻¹ • (c • F)) := by
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    _ ≤ ‖c‖ₑ * (‖c⁻¹‖ₑ * divTotalVariation Ω (c • F)) := mul_le_mul_right (hle c⁻¹ (c • F)) _
    _ = divTotalVariation Ω (c • F) := by
        rw [eNorm_inv hc, ← mul_assoc, ENNReal.mul_inv_cancel hc0 eNorm_ne_top, one_mul]

theorem divTotalVariation_add_le (Ω : Set (Euc (Fin n))) (F₁ F₂ : VecM n) :
    divTotalVariation Ω (F₁ + F₂) ≤ divTotalVariation Ω F₁ + divTotalVariation Ω F₂ :=
  iSup_le fun _ ↦ iSup_le fun hφ ↦ iSup_le fun hc ↦ iSup_le fun hsupp ↦ iSup_le fun hbdd ↦ by
    rw [VectorMeasure.integral_add_vectorMeasure (integrable_gradient_vectorMeasure F₁ hφ hc)
      (integrable_gradient_vectorMeasure F₂ hφ hc)]
    exact ENNReal.ofReal_add_le.trans (add_le_add (le_divTotalVariation hφ hc hsupp hbdd)
      (le_divTotalVariation hφ hc hsupp hbdd))

theorem divTotalVariation_mono {Ω' Ω : Set (Euc (Fin n))} (h : Ω' ⊆ Ω) (F : VecM n) :
    divTotalVariation Ω' F ≤ divTotalVariation Ω F :=
  iSup_le fun _ ↦ iSup_le fun hφ ↦ iSup_le fun hc ↦ iSup_le fun hsupp ↦ iSup_le fun hbdd ↦
    le_divTotalVariation hφ hc (hsupp.trans h) hbdd

/-- By mollification on open sets, the $C_{\mathrm{c}}^1(\Omega)$ supremum defining
`divTotalVariation` coincides with the $C_{\mathrm{c}}^\infty(\Omega)$ supremum. -/
theorem divTotalVariation_eq_iSup_smooth {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω) (F : VecM n) :
    divTotalVariation Ω F = ⨆ (φ : Euc (Fin n) → ℝ) (_ : ContDiff ℝ ∞ φ) (_ : HasCompactSupport φ)
      (_ : tsupport φ ⊆ Ω) (_ : ∀ x, |φ x| ≤ 1),
      ENNReal.ofReal (∫ᵛ x, gradient φ x ∂[innerSL ℝ; F]) := by
  refine le_antisymm ?_ (iSup_le fun _ ↦ iSup_le fun hφ ↦ iSup_le fun hc ↦
    iSup_le fun hsupp ↦ iSup_le fun hbdd ↦ le_divTotalVariation (hφ.of_le (by simp)) hc hsupp hbdd)
  refine iSup_le fun φ ↦ iSup_le fun hφ ↦ iSup_le fun hc ↦ iSup_le fun hsupp ↦
    iSup_le fun hbdd ↦ ?_
  obtain ⟨δ, hδ, hδΩ⟩ := hc.isCompact.exists_cthickening_subset_open hΩ hsupp
  obtain ⟨M, hM⟩ := (continuous_gradient_of_contDiff hφ).bounded_above_of_compact_support
    (hc.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_gradient_subset φ))
  let M' : ℝ := max M 0
  have hM'x (x : Euc (Fin n)) : ‖gradient φ x‖ ≤ M' := (hM x).trans (le_max_left _ _)
  have happrox (k : ℕ) : ∃ ψ : Euc (Fin n) → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Ω ∧ (∀ x, |ψ x| ≤ 1) ∧
      |∫ᵛ x, gradient ψ x ∂[innerSL ℝ; F] - ∫ᵛ x, gradient φ x ∂[innerSL ℝ; F]| ≤
        (1 / ((k : ℝ) + 1)) * ((1 + M') * F.variation.real univ) := by
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    have h1ε : 0 < 1 + ε := by linarith
    obtain ⟨ψ₀, hψ₀_supp, hψ₀_dist⟩ := hφ.exists_testFunction_dist_le_and_dist_fderiv_le
      (Ω := ⟨Ω, hΩ⟩) hc.isCompact subset_rfl hδ hδΩ hε
    let ψ : Euc (Fin n) → ℝ := (1 + ε)⁻¹ • (ψ₀ : Euc (Fin n) → ℝ)
    have hψ_cd : ContDiff ℝ ∞ ψ := ψ₀.contDiff.const_smul (1 + ε)⁻¹
    have hψ_supp : tsupport ψ ⊆ Ω := (tsupport_smul_subset_right (fun _ : Euc (Fin n) ↦ (1 + ε)⁻¹)
      (ψ₀ : Euc (Fin n) → ℝ)).trans (hψ₀_supp.trans hδΩ)
    refine ⟨ψ, hψ_cd, ψ₀.hasCompactSupport.smul_left, hψ_supp, fun x ↦ ?_, ?_⟩
    · simp only [ψ, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr h1ε)]
      rw [inv_mul_le_one₀ h1ε]; have hd := (hψ₀_dist x).1; rw [Real.dist_eq] at hd
      linarith [abs_sub_abs_le_abs_sub (ψ₀ x) (φ x), hbdd x]
    · have hgrad_diff (x : Euc (Fin n)) : ‖gradient ψ x - gradient φ x‖ ≤ ε * (1 + M') := by
        have h1 : (1 + ε)⁻¹ + ε * (1 + ε)⁻¹ = 1 := by rw [← one_add_mul, mul_inv_cancel₀ h1ε.ne']
        have hsplit : gradient ψ x - gradient φ x =
            (1 + ε)⁻¹ • (gradient ψ₀ x - gradient φ x) - (ε * (1 + ε)⁻¹) • gradient φ x := by
          ext i; have hi := congrArg (· * (gradient φ x).ofLp i) h1
          simp only [ψ, gradient_smul_fun, Pi.smul_apply, PiLp.sub_apply, PiLp.smul_apply,
            smul_eq_mul] at hi ⊢; linarith
        have hd : ‖gradient ψ₀ x - gradient φ x‖ ≤ ε := by
          rw [← dist_eq_norm, dist_gradient_eq_dist_fderiv]; exact (hψ₀_dist x).2
        have hinv_le : (1 + ε)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        rw [hsplit]; refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (by positivity)]
        exact (add_le_add (mul_le_mul hinv_le hd (norm_nonneg _) zero_le_one)
          (mul_le_mul (mul_le_of_le_one_right hε.le hinv_le) (hM'x x) (norm_nonneg _)
            hε.le)).trans_eq (by ring)
      have habs := abs_integral_gradient_sub_le F (hψ_cd.of_le (by simp))
        ψ₀.hasCompactSupport.smul_left hφ hc hgrad_diff
      rw [max_eq_left (by positivity)] at habs; exact habs.trans_eq (mul_assoc _ _ _)
  choose ψ hψ_cd hψ_hc hψ_supp hψ_bdd hψ_err using happrox
  have htend : Tendsto (fun k ↦ ∫ᵛ x, gradient (ψ k) x ∂[innerSL ℝ; F]) atTop
      (𝓝 (∫ᵛ x, gradient φ x ∂[innerSL ℝ; F])) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (Real.norm_eq_abs _).trans_le (hψ_err k)) ?_
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
      ((1 + M') * F.variation.real univ)
  exact le_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp htend) fun k ↦
    le_iSup_of_le (ψ k) <| le_iSup_of_le (hψ_cd k) <| le_iSup_of_le (hψ_hc k) <|
      le_iSup_of_le (hψ_supp k) <| le_iSup_of_le (hψ_bdd k) le_rfl

/-- An $\mathbb{R}^n$-valued vector measure `F` belongs to $\mathcal{DM}^{\mathrm{ext}}(\Omega)$
(Definition 2.3) if it is concentrated on `Ω` and `divTotalVariation Ω F < ⊤`. -/
def IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) (F : VecM n) : Prop :=
  IsConcentratedOn F Ω ∧ divTotalVariation Ω F < ⊤

theorem isExtendedDivMeasure_def (Ω : Set (Euc (Fin n))) (F : VecM n) :
    IsExtendedDivMeasure Ω F = (IsConcentratedOn F Ω ∧ divTotalVariation Ω F < ⊤) := (rfl)

@[grind =] theorem isExtendedDivMeasure_iff {Ω : Set (Euc (Fin n))} {F : VecM n} :
    IsExtendedDivMeasure Ω F ↔ IsConcentratedOn F Ω ∧ divTotalVariation Ω F < ⊤ := Iff.rfl

theorem IsExtendedDivMeasure.isConcentratedOn {Ω : Set (Euc (Fin n))} {F : VecM n}
    (hF : IsExtendedDivMeasure Ω F) : IsConcentratedOn F Ω := hF.1

theorem IsExtendedDivMeasure.divTotalVariation_lt_top {Ω : Set (Euc (Fin n))} {F : VecM n}
    (hF : IsExtendedDivMeasure Ω F) : divTotalVariation Ω F < ⊤ := hF.2

@[simp] theorem isExtendedDivMeasure_zero (Ω : Set (Euc (Fin n))) :
    IsExtendedDivMeasure Ω (0 : VecM n) := ⟨isConcentratedOn_zero Ω, by simp⟩

theorem IsExtendedDivMeasure.neg {Ω : Set (Euc (Fin n))} {F : VecM n}
    (hF : IsExtendedDivMeasure Ω F) : IsExtendedDivMeasure Ω (-F) :=
  ⟨hF.1.neg, by simpa using hF.2⟩

@[simp] theorem isExtendedDivMeasure_neg_iff {Ω : Set (Euc (Fin n))} {F : VecM n} :
    IsExtendedDivMeasure Ω (-F) ↔ IsExtendedDivMeasure Ω F :=
  ⟨fun h ↦ by simpa using h.neg, IsExtendedDivMeasure.neg⟩

theorem IsExtendedDivMeasure.smul {Ω : Set (Euc (Fin n))} {F : VecM n}
    (hF : IsExtendedDivMeasure Ω F) (c : ℝ) : IsExtendedDivMeasure Ω (c • F) :=
  ⟨hF.1.smul c, (divTotalVariation_smul Ω c F).trans_lt (ENNReal.mul_lt_top eNorm_lt_top hF.2)⟩

theorem IsExtendedDivMeasure.add {Ω : Set (Euc (Fin n))} {F₁ F₂ : VecM n}
    (h₁ : IsExtendedDivMeasure Ω F₁) (h₂ : IsExtendedDivMeasure Ω F₂) :
    IsExtendedDivMeasure Ω (F₁ + F₂) :=
  ⟨h₁.1.add h₂.1,
    (divTotalVariation_add_le Ω F₁ F₂).trans_lt (ENNReal.add_lt_top.mpr ⟨h₁.2, h₂.2⟩)⟩

theorem IsExtendedDivMeasure.sub {Ω : Set (Euc (Fin n))} {F₁ F₂ : VecM n}
    (h₁ : IsExtendedDivMeasure Ω F₁) (h₂ : IsExtendedDivMeasure Ω F₂) :
    IsExtendedDivMeasure Ω (F₁ - F₂) := by simpa [sub_eq_add_neg] using h₁.add h₂.neg

private lemma signedMeasure_eq_zero_of_isConcentratedOn_of_integral_smooth_eq_zero
    {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω) (τ : SignM n) (hτ : IsConcentratedOn τ Ω)
    (htest : ∀ φ : Euc (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ᵛ x, φ x ∂[mulRR; τ] = 0) : τ = 0 := by
  let Ω₀ : Opens (Euc (Fin n)) := ⟨Ω, hΩ⟩
  refine VectorMeasure.eq_zero_of_integral_eq_zero_on_compactlySupported τ fun f ↦ ?_
  obtain ⟨C, hCc, hCΩ, hCU, hCm⟩ := hΩ.exists_iUnion_isClosed
  let K : ℕ → Set (Euc (Fin n)) := fun k ↦ C k ∩ closedBall 0 k
  have hKc (k : ℕ) : IsCompact (K k) := (isCompact_closedBall 0 k).inter_left (hCc k)
  have hKΩ (k : ℕ) : K k ⊆ Ω := inter_subset_left.trans (hCΩ k)
  have hKm : Monotone K := fun _ _ hij ↦
    inter_subset_inter (hCm hij) (closedBall_subset_closedBall (by exact_mod_cast hij))
  have hKU : ⋃ k : ℕ, K k = Ω := Subset.antisymm (iUnion_subset hKΩ) fun x hx ↦ by
    rw [← hCU, mem_iUnion] at hx; obtain ⟨m, hm⟩ := hx; obtain ⟨r, hr⟩ := exists_nat_ge ‖x‖
    exact mem_iUnion.mpr ⟨max m r, hCm (le_max_left m r) hm,
      mem_closedBall_zero_iff.mpr (hr.trans (by exact_mod_cast le_max_right m r))⟩
  choose χ hχ1 hχ01 using fun k ↦
    TestFunction.exists_eventually_eq_one (Ω := Ω₀) (n := ⊤) (hKc k) (hKΩ k)
  let g : ℕ → Euc (Fin n) → ℝ := fun k x ↦ χ k x * f x
  have hg_cont (k : ℕ) : Continuous (g k) := (χ k).continuous.mul f.continuous
  have hg_int_zero (k : ℕ) : ∫ᵛ x, g k x ∂[mulRR; τ] = 0 := by
    have hK' : IsCompact (tsupport (χ k)) := (χ k).hasCompactSupport.isCompact
    obtain ⟨δ, hδ, hδΩ⟩ := hK'.exists_cthickening_subset_open hΩ (χ k).tsupport_subset
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    rw [zero_add, Real.norm_eq_abs]; let M : ℝ := τ.variation.real univ + 1
    have hM : 0 < M := by linarith [@measureReal_nonneg _ _ τ.variation univ]
    obtain ⟨φ, -, hφ_dist⟩ := (hg_cont k).exists_testFunction_dist_le (Ω := Ω₀) hK'
      tsupport_mul_subset_left hδ hδΩ (div_pos hε hM)
    have hφ0 := htest φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset
    have hsub := abs_integral_signedMeasure_sub_le τ (hg_cont k)
      (hK'.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left)
      φ.continuous φ.hasCompactSupport (C := ε / M) fun x ↦ by
        rw [abs_sub_comm, ← Real.dist_eq]; exact hφ_dist x
    rw [hφ0, sub_zero, max_eq_left (div_pos hε hM).le] at hsub
    exact hsub.trans ((mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε.le hM.le)).trans_eq
      (div_mul_cancel₀ ε hM.ne'))
  have hf_int : τ.Integrable f := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hae_mem : ∀ᵐ x ∂τ.variation, x ∈ Ω :=
    (measure_eq_zero_iff_ae_notMem.mp (isConcentratedOn_iff.mp hτ)).mono fun _ hx ↦ not_not.mp hx
  have htend : Tendsto (fun k ↦ ∫ᵛ x, g k x ∂[mulRR; τ]) atTop
      (𝓝 (∫ᵛ x, (f : Euc (Fin n) → ℝ) x ∂[mulRR; τ])) := by
    refine VectorMeasure.tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
      (fun k ↦ (hg_cont k).aestronglyMeasurable) hf_int.norm (fun k ↦ ae_of_all _ fun x ↦ ?_) ?_
    · simp only [g, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ01 k x).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hχ01 k x).2
    · filter_upwards [hae_mem] with x hx
      rw [← hKU, mem_iUnion] at hx; obtain ⟨k₀, hk₀⟩ := hx
      refine tendsto_atTop_of_eventually_const (i₀ := k₀) fun k hk ↦ ?_
      have h1 : χ k x = 1 := (hχ1 k).self_of_nhdsSet x (hKm hk hk₀); simp [g, h1]
  exact tendsto_nhds_unique htend
    (tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ (hg_int_zero k).symm))

/-- Two signed measures concentrated on an open set `Ω` that agree on $C_{\mathrm{c}}^\infty
(\Omega)$ are equal. -/
theorem signedMeasure_eq_of_isConcentratedOn_of_integral_smooth_eq
    {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω) {σ₁ σ₂ : SignM n}
    (h₁ : IsConcentratedOn σ₁ Ω) (h₂ : IsConcentratedOn σ₂ Ω)
    (heq : ∀ φ : Euc (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ᵛ x, φ x ∂[mulRR; σ₁] = ∫ᵛ x, φ x ∂[mulRR; σ₂]) : σ₁ = σ₂ := by
  rw [← sub_eq_zero]
  refine signedMeasure_eq_zero_of_isConcentratedOn_of_integral_smooth_eq_zero hΩ (σ₁ - σ₂)
    (h₁.sub h₂) fun φ hφ hc hsupp ↦ ?_
  rw [VectorMeasure.integral_sub_vectorMeasure (hφ.continuous.integrable_of_hasCompactSupport hc)
    (hφ.continuous.integrable_of_hasCompactSupport hc), heq φ hφ hc hsupp, sub_self]

private lemma exists_signedMeasure_of_mass_lt_top {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    (T₀ : 𝓓(⟨Ω, hΩ⟩, ℝ) →ₗ[ℝ] ℝ) (hmass : Distribution.mass T₀ < ⊤) :
    ∃ σ : SignM n, IsConcentratedOn σ Ω ∧
      (∀ φ : 𝓓(⟨Ω, hΩ⟩, ℝ), ∫ᵛ x, φ x ∂[mulRR; σ] = T₀ φ) ∧
      (∀ A : Set (Euc (Fin n)), IsOpen A → A ⊆ Ω →
        σ.variation A = Distribution.localMass T₀ A) := by
  let Ω₀ : Opens (Euc (Fin n)) := ⟨Ω, hΩ⟩
  have hloc : Distribution.HasLocallyFiniteMass T₀ :=
    Distribution.hasLocallyFiniteMass_of_mass_ne_top T₀ hmass.ne
  let T : 𝓓(Ω₀, ℝ) →L[ℝ] ℝ := ⟨T₀, hloc.continuous⟩
  have hlocT : Distribution.HasLocallyFiniteMass T := hloc
  let μ₀ : Measure Ω₀ := Distribution.massMeasure T
  have : IsFiniteMeasure μ₀ := ⟨(Distribution.massMeasure_univ hlocT).trans_lt hmass⟩
  let s : Ω₀ → ℝ := fun y ↦ Distribution.polarDensity T y 1
  have hs_meas : Measurable s :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).measurable.comp Distribution.measurable_polarDensity
  have hs_norm : ∀ᵐ y ∂μ₀, ‖s y‖ = 1 := by
    filter_upwards [Distribution.ae_norm_polarDensity_eq_one hlocT] with y hy
    have hle : ‖s y‖ ≤ ‖Distribution.polarDensity T y‖ := by
      simpa [s] using (Distribution.polarDensity T y).le_opNorm (1 : ℝ)
    have hge : ‖Distribution.polarDensity T y‖ ≤ ‖s y‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (s y)) fun r ↦ by
        have hr : Distribution.polarDensity T y r = r * s y := by
          simpa [s, mul_comm] using (Distribution.polarDensity T y).map_smul r (1 : ℝ)
        rw [hr, norm_mul, mul_comm]
    exact le_antisymm (hle.trans_eq hy) (hy.symm.trans_le hge)
  have hs_int : Integrable s μ₀ :=
    Integrable.of_bound hs_meas.aestronglyMeasurable 1 (hs_norm.mono fun _ h ↦ h.le)
  have hσ₀_var : (μ₀.withDensityᵥ s).variation = μ₀ := by
    rw [Measure.variation_withDensityᵥ hs_int]
    have hae1 : (fun y ↦ ‖s y‖ₑ) =ᵐ[μ₀] 1 := hs_norm.mono fun _ hy ↦ by simp [← ofReal_norm, hy]
    rw [withDensity_congr_ae hae1, withDensity_one]
  have hemb : MeasurableEmbedding (Subtype.val : Ω₀ → Euc (Fin n)) :=
    MeasurableEmbedding.subtype_coe hΩ.measurableSet
  let σ : SignM n := (μ₀.withDensityᵥ s).map Subtype.val
  have hσ_var : σ.variation = μ₀.map Subtype.val := by rw [hemb.variation_map, hσ₀_var]
  refine ⟨σ, ?_, fun φ ↦ ?_, fun A hA _ ↦ ?_⟩
  · rw [isConcentratedOn_iff, hσ_var, Measure.map_apply hemb.measurable hΩ.measurableSet.compl]
    have hpre : (Subtype.val : Ω₀ → Euc (Fin n)) ⁻¹' Ωᶜ = ∅ := by
      ext y; exact ⟨fun hy ↦ hy y.2, False.elim⟩
    simp [hpre]
  · rw [hemb.integral_map_vectorMeasure]
    change ∫ᵛ y : Ω₀, φ y ∂[mulRR; μ₀.withDensityᵥ s] = T φ
    rw [VectorMeasure.integral_mul_withDensityᵥ hs_int,
      Distribution.apply_eq_integral_polarDensity hlocT φ]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simpa [s] using ((Distribution.polarDensity T y).map_smul (φ y) (1 : ℝ)).symm
  · rw [hσ_var, Measure.map_apply hemb.measurable hA.measurableSet]
    exact Distribution.massMeasure_preimage_coe hlocT hA

private noncomputable def divLinearFunctional {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    (F : VecM n) : 𝓓(⟨Ω, hΩ⟩, ℝ) →ₗ[ℝ] ℝ where
  toFun φ := -∫ᵛ x, gradient (φ : Euc (Fin n) → ℝ) x ∂[innerSL ℝ; F]
  map_add' φ ψ := by
    have hφ1 : ContDiff ℝ 1 (φ : Euc (Fin n) → ℝ) := φ.contDiff.of_le (by simp)
    have hψ1 : ContDiff ℝ 1 (ψ : Euc (Fin n) → ℝ) := ψ.contDiff.of_le (by simp)
    change -∫ᵛ x, gradient ((φ : Euc (Fin n) → ℝ) + (ψ : Euc (Fin n) → ℝ)) x ∂[innerSL ℝ; F] = _
    rw [gradient_add_of_contDiff hφ1 hψ1,
      VectorMeasure.integral_add (integrable_gradient_vectorMeasure F hφ1 φ.hasCompactSupport)
        (integrable_gradient_vectorMeasure F hψ1 ψ.hasCompactSupport), neg_add]
  map_smul' c φ := by
    change -∫ᵛ x, gradient (c • (φ : Euc (Fin n) → ℝ)) x ∂[innerSL ℝ; F] = _
    rw [gradient_smul_fun, VectorMeasure.integral_smul, smul_eq_mul, RingHom.id_apply, smul_eq_mul,
      mul_neg]

private lemma localMass_divLinearFunctional_eq {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω) (F : VecM n)
    {A : Set (Euc (Fin n))} (hA : IsOpen A) (hAΩ : A ⊆ Ω) :
    Distribution.localMass (divLinearFunctional hΩ F) A = divTotalVariation A F := by
  refine le_antisymm ?_ ?_
  · rw [Distribution.localMass_le_iff]; intro φ hφA hφ1
    exact (enorm_integral_gradient_le_divTotalVariation (φ.contDiff.of_le (by simp))
      φ.hasCompactSupport hφA fun x ↦ (Real.norm_eq_abs _).symm.trans_le (hφ1 x)).trans'
      (by simp [divLinearFunctional])
  · rw [divTotalVariation_eq_iSup_smooth hA F]
    refine iSup_le fun φ ↦ iSup_le fun hφ ↦ iSup_le fun hc ↦ iSup_le fun hsupp ↦
      iSup_le fun hbdd ↦ ?_
    let ψ : 𝓓(⟨Ω, hΩ⟩, ℝ) :=
      ⟨-φ, hφ.neg, hc.neg, (tsupport_neg φ).trans_subset (hsupp.trans hAΩ)⟩
    have heval : divLinearFunctional hΩ F ψ = ∫ᵛ x, gradient φ x ∂[innerSL ℝ; F] := by
      change -∫ᵛ x, gradient (-φ) x ∂[innerSL ℝ; F] = _
      rw [gradient_neg_fun, VectorMeasure.integral_neg, neg_neg]
    refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
    rw [← Real.eNorm_eq_ofReal_abs, ← heval]
    exact Distribution.enorm_le_localMass ((tsupport_neg φ).trans_subset hsupp)
      fun x ↦ by simpa [ψ, Real.norm_eq_abs] using hbdd x

private lemma integral_eq_neg_integral_gradient_contDiff_one_of_smooth
    {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω) {F : VecM n} {σ : SignM n}
    (hsmooth : ∀ φ : Euc (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ᵛ x, φ x ∂[mulRR; σ] = -∫ᵛ x, gradient φ x ∂[innerSL ℝ; F])
    {φ : Euc (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hsupp : tsupport φ ⊆ Ω) :
    ∫ᵛ x, φ x ∂[mulRR; σ] = -∫ᵛ x, gradient φ x ∂[innerSL ℝ; F] := by
  obtain ⟨δ, hδ, hδΩ⟩ := hc.isCompact.exists_cthickening_subset_open hΩ hsupp
  refine eq_of_abs_sub_le_all fun ε hε ↦ ?_
  let M : ℝ := σ.variation.real univ + F.variation.real univ + 1
  have hM : 0 < M := by
    linarith [@measureReal_nonneg _ _ σ.variation univ, @measureReal_nonneg _ _ F.variation univ]
  obtain ⟨ψ, -, hψ_dist⟩ :=
    hφ.exists_testFunction_dist_le_and_dist_fderiv_le (Ω := ⟨Ω, hΩ⟩) hc.isCompact subset_rfl
      hδ hδΩ (div_pos hε hM)
  have hψ_eq := hsmooth ψ ψ.contDiff ψ.hasCompactSupport ψ.tsupport_subset
  have h1 := abs_integral_signedMeasure_sub_le σ hφ.continuous hc ψ.continuous ψ.hasCompactSupport
    (C := ε / M) fun x ↦ by rw [abs_sub_comm, ← Real.dist_eq]; exact (hψ_dist x).1
  have h2 := abs_integral_gradient_sub_le F hφ hc (ψ.contDiff.of_le (by simp)) ψ.hasCompactSupport
    (C := ε / M) fun x ↦ by
      rw [← dist_eq_norm, dist_comm, dist_gradient_eq_dist_fderiv]; exact (hψ_dist x).2
  rw [max_eq_left (div_pos hε hM).le] at h1 h2
  have hsplit : ∫ᵛ x, φ x ∂[mulRR; σ] - (-∫ᵛ x, gradient φ x ∂[innerSL ℝ; F]) =
      (∫ᵛ x, φ x ∂[mulRR; σ] - ∫ᵛ x, ψ x ∂[mulRR; σ]) +
      (∫ᵛ x, gradient φ x ∂[innerSL ℝ; F] - ∫ᵛ x, gradient ψ x ∂[innerSL ℝ; F]) := by linarith
  have hle_sum : ε / M * σ.variation.real univ + ε / M * F.variation.real univ ≤ ε := by
    rw [← mul_add]
    exact (mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε.le hM.le)).trans_eq
      (div_mul_cancel₀ ε hM.ne')
  rw [hsplit]; exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans hle_sum

/-- **Riesz Representation Theorem for $\mathrm{div}\,\mathbf{F}$** (Definition 2.3, Eq. 2.11):
if `Ω` is open and `IsExtendedDivMeasure Ω F`, there exists a unique signed Radon measure `σ`
concentrated on `Ω` representing $\mathrm{div}\,\mathbf{F}$ against all
$\varphi \in C_{\mathrm{c}}^1(\Omega)$. -/
theorem existsUnique_divMeasure {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω) {F : VecM n}
    (hF : IsExtendedDivMeasure Ω F) :
    ∃! σ : SignM n, IsConcentratedOn σ Ω ∧
      ∀ φ : Euc (Fin n) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        ∫ᵛ x, φ x ∂[mulRR; σ] = -∫ᵛ x, gradient φ x ∂[innerSL ℝ; F] := by
  have hmass : Distribution.mass (divLinearFunctional hΩ F) < ⊤ := by
    rw [← Distribution.localMass_eq_mass_of_subset (U := Ω) subset_rfl,
      localMass_divLinearFunctional_eq hΩ F hΩ subset_rfl]; exact hF.2
  obtain ⟨σ, hσ_conc, hσ_eq, -⟩ :=
    exists_signedMeasure_of_mass_lt_top hΩ (divLinearFunctional hΩ F) hmass
  have hc1 : ∀ φ : Euc (Fin n) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ᵛ x, φ x ∂[mulRR; σ] = -∫ᵛ x, gradient φ x ∂[innerSL ℝ; F] := fun _ hφ hc hsupp ↦
    integral_eq_neg_integral_gradient_contDiff_one_of_smooth hΩ
      (fun ψ hψ hcψ hsψ ↦ hσ_eq ⟨ψ, hψ, hcψ, hsψ⟩) hφ hc hsupp
  exact ⟨σ, ⟨hσ_conc, hc1⟩, fun τ ⟨hτ_conc, hτ_c1⟩ ↦
    signedMeasure_eq_of_isConcentratedOn_of_integral_smooth_eq hΩ hτ_conc hσ_conc fun φ hφ hc hs ↦
      (hτ_c1 φ (hφ.of_le (by simp)) hc hs).trans (hσ_eq ⟨φ, hφ, hc, hs⟩).symm⟩

/-- The distributional divergence measure $\mathrm{div}\,\mathbf{F}$ on `Ω` (Definition 2.3). -/
noncomputable def divMeasure (Ω : Set (Euc (Fin n))) (F : VecM n) : SignM n := by
  classical
  exact if h : IsOpen Ω ∧ IsExtendedDivMeasure Ω F then
    (existsUnique_divMeasure h.1 h.2).choose else 0

theorem divMeasure_def (Ω : Set (Euc (Fin n))) (F : VecM n) :
    divMeasure Ω F = (by classical exact if h : IsOpen Ω ∧ IsExtendedDivMeasure Ω F then
      (existsUnique_divMeasure h.1 h.2).choose else 0) := (rfl)

theorem divMeasure_of_not {Ω : Set (Euc (Fin n))} {F : VecM n}
    (h : ¬ (IsOpen Ω ∧ IsExtendedDivMeasure Ω F)) : divMeasure Ω F = 0 := by
  classical
  unfold divMeasure
  exact dite_eq_right h

@[simp] theorem isConcentratedOn_divMeasure (Ω : Set (Euc (Fin n))) (F : VecM n) :
    IsConcentratedOn (divMeasure Ω F) Ω := by
  classical
  by_cases h : IsOpen Ω ∧ IsExtendedDivMeasure Ω F
  · unfold divMeasure; rw [dite_eq_left h]; exact (existsUnique_divMeasure h.1 h.2).choose_spec.1.1
  · rw [divMeasure_of_not h]; exact isConcentratedOn_zero Ω

/-- **Integration by parts defining $\mathrm{div}\,\mathbf{F}$** (Eq. 2.11). -/
theorem integral_divMeasure_eq_neg_integral_gradient {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {F : VecM n} (hF : IsExtendedDivMeasure Ω F) {φ : Euc (Fin n) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hsupp : tsupport φ ⊆ Ω) :
    ∫ᵛ x, φ x ∂[mulRR; divMeasure Ω F] = -∫ᵛ x, gradient φ x ∂[innerSL ℝ; F] := by
  classical
  unfold divMeasure
  rw [dite_eq_left ⟨hΩ, hF⟩]
  exact (existsUnique_divMeasure hΩ hF).choose_spec.1.2 φ hφ hc hsupp

theorem integral_divMeasure_eq_neg_integral_gradient_smooth {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {F : VecM n} (hF : IsExtendedDivMeasure Ω F) {φ : Euc (Fin n) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hsupp : tsupport φ ⊆ Ω) :
    ∫ᵛ x, φ x ∂[mulRR; divMeasure Ω F] = -∫ᵛ x, gradient φ x ∂[innerSL ℝ; F] :=
  integral_divMeasure_eq_neg_integral_gradient hΩ hF (hφ.of_le (by simp)) hc hsupp

theorem isExtendedDivMeasure_and_divMeasure_eq_of_integral_smooth_eq
    {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω) {F : VecM n} (hF_conc : IsConcentratedOn F Ω)
    {σ : SignM n} (hσ_conc : IsConcentratedOn σ Ω)
    (hrep : ∀ φ : Euc (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ᵛ x, φ x ∂[mulRR; σ] = -∫ᵛ x, gradient φ x ∂[innerSL ℝ; F]) :
    IsExtendedDivMeasure Ω F ∧ divMeasure Ω F = σ := by
  have hlt : divTotalVariation Ω F < ⊤ := by
    rw [divTotalVariation_eq_iSup_smooth hΩ F]
    refine (iSup_le fun φ ↦ iSup_le fun hφ ↦ iSup_le fun hc ↦ iSup_le fun hsupp ↦
      iSup_le fun hbdd ↦ ?_).trans_lt (measure_lt_top σ.variation univ)
    have heq : ∫ᵛ x, gradient φ x ∂[innerSL ℝ; F] = -∫ᵛ x, φ x ∂[mulRR; σ] := by
      linarith [hrep φ hφ hc hsupp]
    rw [heq]; refine (ENNReal.ofReal_le_ofReal (neg_le_abs _)).trans ?_
    rw [← Real.eNorm_eq_ofReal_abs]
    exact (VectorMeasure.eNorm_integral_le_of_eNorm_le_const (ae_of_all _ fun x ↦ by
      rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_le_one]; exact hbdd x)).trans (by simp)
  have hF : IsExtendedDivMeasure Ω F := ⟨hF_conc, hlt⟩
  exact ⟨hF, signedMeasure_eq_of_isConcentratedOn_of_integral_smooth_eq hΩ
    (isConcentratedOn_divMeasure Ω F) hσ_conc fun φ hφ hc hsupp ↦
      (integral_divMeasure_eq_neg_integral_gradient_smooth hΩ hF hφ hc hsupp).trans
        (hrep φ hφ hc hsupp).symm⟩

theorem isExtendedDivMeasure_and_divMeasure_eq_of_integral_eq
    {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω) {F : VecM n} (hF_conc : IsConcentratedOn F Ω)
    {σ : SignM n} (hσ_conc : IsConcentratedOn σ Ω)
    (hrep : ∀ φ : Euc (Fin n) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ᵛ x, φ x ∂[mulRR; σ] = -∫ᵛ x, gradient φ x ∂[innerSL ℝ; F]) :
    IsExtendedDivMeasure Ω F ∧ divMeasure Ω F = σ :=
  isExtendedDivMeasure_and_divMeasure_eq_of_integral_smooth_eq hΩ hF_conc hσ_conc
    fun φ hφ hc hsupp ↦ hrep φ (hφ.of_le (by simp)) hc hsupp

/-- On any open subset $A \subseteq \Omega$, $|\mathrm{div}\,\mathbf{F}|(A) =
\mathrm{divTotalVariation}\,A\,\mathbf{F}$ (Definition 2.3, lines 649–652). -/
theorem variation_divMeasure_open {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω) {F : VecM n}
    (hF : IsExtendedDivMeasure Ω F) {A : Set (Euc (Fin n))} (hA : IsOpen A) (hAΩ : A ⊆ Ω) :
    (divMeasure Ω F).variation A = divTotalVariation A F := by
  have hmass : Distribution.mass (divLinearFunctional hΩ F) < ⊤ := by
    rw [← Distribution.localMass_eq_mass_of_subset (U := Ω) subset_rfl,
      localMass_divLinearFunctional_eq hΩ F hΩ subset_rfl]; exact hF.2
  obtain ⟨σ, hσ_conc, hσ_eq, hσ_var⟩ :=
    exists_signedMeasure_of_mass_lt_top hΩ (divLinearFunctional hΩ F) hmass
  have hdiv_eq : divMeasure Ω F = σ :=
    signedMeasure_eq_of_isConcentratedOn_of_integral_smooth_eq hΩ
      (isConcentratedOn_divMeasure Ω F) hσ_conc fun φ hφ hc hsupp ↦
        (integral_divMeasure_eq_neg_integral_gradient_smooth hΩ hF hφ hc hsupp).trans
          (hσ_eq ⟨φ, hφ, hc, hsupp⟩).symm
  rw [hdiv_eq, hσ_var A hA hAΩ, localMass_divLinearFunctional_eq hΩ F hA hAΩ]

theorem variation_divMeasure_self {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω) {F : VecM n}
    (hF : IsExtendedDivMeasure Ω F) : (divMeasure Ω F).variation Ω = divTotalVariation Ω F :=
  variation_divMeasure_open hΩ hF hΩ subset_rfl

/-- **Outer regularity of $|\mathrm{div}\,\mathbf{F}|$** (Definition 2.3, line 653). -/
theorem variation_divMeasure_eq_iInf_isOpen (Ω : Set (Euc (Fin n))) (F : VecM n)
    (E : Set (Euc (Fin n))) : (divMeasure Ω F).variation E =
      ⨅ (A : Set (Euc (Fin n))) (_ : IsOpen A) (_ : E ⊆ A), (divMeasure Ω F).variation A := by
  rw [E.measure_eq_iInf_isOpen (divMeasure Ω F).variation]
  exact Equiv.iInf_congr (Equiv.refl _) fun _ ↦ iInf_comm

@[simp] theorem divMeasure_zero (Ω : Set (Euc (Fin n))) : divMeasure Ω (0 : VecM n) = 0 := by
  by_cases hΩ : IsOpen Ω
  · exact (isExtendedDivMeasure_and_divMeasure_eq_of_integral_smooth_eq hΩ
      (isConcentratedOn_zero Ω) (isConcentratedOn_zero Ω) fun _ _ _ _ ↦ by simp).2
  · exact divMeasure_of_not fun h ↦ hΩ h.1

@[simp] theorem divMeasure_neg (Ω : Set (Euc (Fin n))) (F : VecM n) :
    divMeasure Ω (-F) = -divMeasure Ω F := by
  by_cases h : IsOpen Ω ∧ IsExtendedDivMeasure Ω F
  · refine (isExtendedDivMeasure_and_divMeasure_eq_of_integral_smooth_eq h.1 h.2.1.neg
      (isConcentratedOn_divMeasure Ω F).neg fun φ hφ hc hsupp ↦ ?_).2
    rw [VectorMeasure.integral_neg_vectorMeasure, VectorMeasure.integral_neg_vectorMeasure,
      integral_divMeasure_eq_neg_integral_gradient_smooth h.1 h.2 hφ hc hsupp, neg_neg]
  · have h' : ¬ (IsOpen Ω ∧ IsExtendedDivMeasure Ω (-F)) := by rwa [isExtendedDivMeasure_neg_iff]
    rw [divMeasure_of_not h, divMeasure_of_not h', neg_zero]

@[simp] theorem divMeasure_smul (Ω : Set (Euc (Fin n))) (c : ℝ) (F : VecM n) :
    divMeasure Ω (c • F) = c • divMeasure Ω F := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul]; simp
  by_cases h : IsOpen Ω ∧ IsExtendedDivMeasure Ω F
  · refine (isExtendedDivMeasure_and_divMeasure_eq_of_integral_smooth_eq h.1 (h.2.1.smul c)
      ((isConcentratedOn_divMeasure Ω F).smul c) fun φ hφ hc' hsupp ↦ ?_).2
    rw [VectorMeasure.integral_smul_vectorMeasure, VectorMeasure.integral_smul_vectorMeasure,
      integral_divMeasure_eq_neg_integral_gradient_smooth h.1 h.2 hφ hc' hsupp,
      smul_eq_mul, smul_eq_mul, mul_neg]
  · have h' : ¬ (IsOpen Ω ∧ IsExtendedDivMeasure Ω (c • F)) := fun hcF ↦ h ⟨hcF.1, by
      simpa [smul_smul, inv_mul_cancel₀ hc] using hcF.2.smul c⁻¹⟩
    rw [divMeasure_of_not h, divMeasure_of_not h', smul_zero]

theorem divMeasure_add {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω) {F₁ F₂ : VecM n}
    (h₁ : IsExtendedDivMeasure Ω F₁) (h₂ : IsExtendedDivMeasure Ω F₂) :
    divMeasure Ω (F₁ + F₂) = divMeasure Ω F₁ + divMeasure Ω F₂ := by
  refine (isExtendedDivMeasure_and_divMeasure_eq_of_integral_smooth_eq hΩ (h₁.1.add h₂.1)
    ((isConcentratedOn_divMeasure Ω F₁).add (isConcentratedOn_divMeasure Ω F₂))
    fun φ hφ hc hsupp ↦ ?_).2
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  rw [VectorMeasure.integral_add_vectorMeasure (hφ.continuous.integrable_of_hasCompactSupport hc)
      (hφ.continuous.integrable_of_hasCompactSupport hc),
    VectorMeasure.integral_add_vectorMeasure
      (integrable_gradient_vectorMeasure F₁ hφ1 hc) (integrable_gradient_vectorMeasure F₂ hφ1 hc),
    integral_divMeasure_eq_neg_integral_gradient_smooth hΩ h₁ hφ hc hsupp,
    integral_divMeasure_eq_neg_integral_gradient_smooth hΩ h₂ hφ hc hsupp, neg_add]

theorem divMeasure_sub {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω) {F₁ F₂ : VecM n}
    (h₁ : IsExtendedDivMeasure Ω F₁) (h₂ : IsExtendedDivMeasure Ω F₂) :
    divMeasure Ω (F₁ - F₂) = divMeasure Ω F₁ - divMeasure Ω F₂ := by
  rw [sub_eq_add_neg, divMeasure_add hΩ h₁ h₂.neg, divMeasure_neg, ← sub_eq_add_neg]

private lemma integral_restrict_eq_of_tsupport_subset
    {E₁ E₂ G : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] G) (μ : VectorMeasure (Euc (Fin n)) E₂)
    {U : Set (Euc (Fin n))} (hU : MeasurableSet U) {f : Euc (Fin n) → E₁}
    (hf : μ.Integrable f) (hsupp : tsupport f ⊆ U) :
    ∫ᵛ x, f x ∂[B; μ.restrict U] = ∫ᵛ x, f x ∂[B; μ] := by
  have hcompl : ∫ᵛ x in Uᶜ, f x ∂[B; μ] = 0 :=
    VectorMeasure.setIntegral_eq_zero_of_forall_eq_zero fun _ hx ↦
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hsupp hmem)
  have hadd := VectorMeasure.setIntegral_add_compl (B := B) hU hf
  rwa [hcompl, add_zero] at hadd

theorem IsExtendedDivMeasure.restrict_open {Ω Ω' : Set (Euc (Fin n))} {F : VecM n}
    (hF : IsExtendedDivMeasure Ω F) (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) :
    IsExtendedDivMeasure Ω' (F.restrict Ω') := by
  refine ⟨isConcentratedOn_restrict_self F hΩ'.measurableSet, ?_⟩
  have heq : divTotalVariation Ω' (F.restrict Ω') = divTotalVariation Ω' F := by
    simp only [divTotalVariation_def]
    exact iSup_congr fun φ ↦ iSup_congr fun hφ ↦ iSup_congr fun hc ↦ iSup_congr fun hsupp ↦
      iSup_congr fun _ ↦ congrArg ENNReal.ofReal
        (integral_restrict_eq_of_tsupport_subset (innerSL ℝ) F hΩ'.measurableSet
          (integrable_gradient_vectorMeasure F hφ hc) ((tsupport_gradient_subset φ).trans hsupp))
  exact heq.trans_lt ((divTotalVariation_mono hsub F).trans_lt hF.2)

theorem divMeasure_restrict_open {Ω Ω' : Set (Euc (Fin n))} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hsub : Ω' ⊆ Ω) {F : VecM n} (hF : IsExtendedDivMeasure Ω F) :
    divMeasure Ω' (F.restrict Ω') = (divMeasure Ω F).restrict Ω' := by
  refine (isExtendedDivMeasure_and_divMeasure_eq_of_integral_smooth_eq hΩ'
    (isConcentratedOn_restrict_self F hΩ'.measurableSet)
    (isConcentratedOn_restrict_self (divMeasure Ω F) hΩ'.measurableSet)
    fun φ hφ hc hsupp ↦ ?_).2
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  rw [integral_restrict_eq_of_tsupport_subset mulRR (divMeasure Ω F) hΩ'.measurableSet
      (hφ.continuous.integrable_of_hasCompactSupport hc) hsupp,
    integral_restrict_eq_of_tsupport_subset (innerSL ℝ) F hΩ'.measurableSet
      (integrable_gradient_vectorMeasure F hφ1 hc) ((tsupport_gradient_subset φ).trans hsupp),
    integral_divMeasure_eq_neg_integral_gradient_smooth hΩ hF hφ hc (hsupp.trans hsub)]

private lemma variation_divMeasure_compl_support_eq_zero {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {F : VecM n} (hF : IsExtendedDivMeasure Ω F) :
    (divMeasure Ω F).variation (Measure.support F.variation)ᶜ = 0 := by
  let K : Set (Euc (Fin n)) := Measure.support F.variation
  have hvar_open : (divMeasure Ω F).variation (Ω ∩ Kᶜ) = 0 := by
    rw [variation_divMeasure_open hΩ hF (hΩ.inter Measure.isClosed_support.isOpen_compl)
      inter_subset_left]
    refine nonpos_iff_eq_zero.mp (iSup_le fun φ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦
      iSup_le fun hsupp ↦ iSup_le fun _ ↦ ?_)
    have hae : gradient φ =ᵐ[F.variation] 0 := by
      filter_upwards [Measure.support_mem_ae (μ := F.variation)] with x hxK
      exact image_eq_zero_of_notMem_tsupport fun hx_grad ↦
        (hsupp (tsupport_gradient_subset φ hx_grad)).2 hxK
    rw [VectorMeasure.integral_eq_zero_of_ae hae, ENNReal.ofReal_zero]
  exact measure_mono_null (fun x hx ↦ (em (x ∈ Ω)).elim (fun hxΩ ↦ Or.inl ⟨hxΩ, hx⟩) Or.inr)
    (measure_union_null hvar_open (isConcentratedOn_iff.mp (isConcentratedOn_divMeasure Ω F)))

/-- **Zero-extension of compactly supported $\mathcal{DM}^{\mathrm{ext}}$ fields**. -/
theorem isExtendedDivMeasure_and_divMeasure_eq_of_isCompact_support
    {Ω Ω' : Set (Euc (Fin n))} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') (hsub : Ω ⊆ Ω')
    {F : VecM n} (hF : IsExtendedDivMeasure Ω F)
    (hK : IsCompact (Measure.support F.variation)) (hKΩ : Measure.support F.variation ⊆ Ω) :
    IsExtendedDivMeasure Ω' F ∧ divMeasure Ω' F = divMeasure Ω F := by
  obtain ⟨χ, hχ1, -⟩ := TestFunction.exists_eventually_eq_one (Ω := ⟨Ω, hΩ⟩) (n := ⊤) hK hKΩ
  let W : Set (Euc (Fin n)) := interior {x | χ x = 1}
  have hKW : Measure.support F.variation ⊆ W := subset_interior_iff_mem_nhdsSet.mpr hχ1
  have hF_W : F.variation Wᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hKW) Measure.measure_compl_support
  have hdiv_W : (divMeasure Ω F).variation Wᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hKW)
      (variation_divMeasure_compl_support_eq_zero hΩ hF)
  refine isExtendedDivMeasure_and_divMeasure_eq_of_integral_smooth_eq hΩ'
    (hF.1.mono hsub) ((isConcentratedOn_divMeasure Ω F).mono hsub) fun φ hφ _ _ ↦ ?_
  let ψ : Euc (Fin n) → ℝ := fun x ↦ χ x * φ x
  have hψ_eq_div : ψ =ᵐ[(divMeasure Ω F).variation] φ := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hdiv_W] with x hxW
    have h1 : χ x = 1 := interior_subset (not_not.mp hxW); simp [ψ, h1]
  have hgrad_eq : gradient ψ =ᵐ[F.variation] gradient φ := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hF_W] with x hxW
    have hev : ψ =ᶠ[𝓝 x] φ := by
      filter_upwards [isOpen_interior.mem_nhds (not_not.mp hxW)] with y hy
      have h1 : χ y = 1 := interior_subset hy; simp [ψ, h1]
    exact hev.gradient_eq
  rw [← VectorMeasure.integral_congr_ae hψ_eq_div, ← VectorMeasure.integral_congr_ae hgrad_eq,
    integral_divMeasure_eq_neg_integral_gradient_smooth hΩ hF (χ.contDiff.mul hφ)
      χ.hasCompactSupport.mul_right (tsupport_mul_subset_left.trans χ.tsupport_subset)]

/-- The $\mathcal{DM}^{\mathrm{ext}}(\Omega)$ norm $|\mathbf{F}|(\Omega) +
|\mathrm{div}\,\mathbf{F}|(\Omega)$ (Definition 2.3, line 670). -/
noncomputable def extDivMeasureNorm (Ω : Set (Euc (Fin n))) (F : VecM n) : ℝ :=
  (F.variation Ω).toReal + ((divMeasure Ω F).variation Ω).toReal

theorem extDivMeasureNorm_def (Ω : Set (Euc (Fin n))) (F : VecM n) :
    extDivMeasureNorm Ω F = (F.variation Ω).toReal + ((divMeasure Ω F).variation Ω).toReal := (rfl)

theorem extDivMeasureNorm_nonneg (Ω : Set (Euc (Fin n))) (F : VecM n) :
    0 ≤ extDivMeasureNorm Ω F := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

@[simp] theorem extDivMeasureNorm_zero (Ω : Set (Euc (Fin n))) :
    extDivMeasureNorm Ω (0 : VecM n) = 0 := by simp [extDivMeasureNorm]

@[simp] theorem extDivMeasureNorm_neg (Ω : Set (Euc (Fin n))) (F : VecM n) :
    extDivMeasureNorm Ω (-F) = extDivMeasureNorm Ω F := by simp [extDivMeasureNorm]

theorem extDivMeasureNorm_smul (Ω : Set (Euc (Fin n))) (c : ℝ) (F : VecM n) :
    extDivMeasureNorm Ω (c • F) = |c| * extDivMeasureNorm Ω F := by
  rw [extDivMeasureNorm_def, extDivMeasureNorm_def, divMeasure_smul,
    VectorMeasure.variation_smul, VectorMeasure.variation_smul, smul_apply, smul_apply]
  simp [Real.norm_eq_abs, mul_add]

theorem extDivMeasureNorm_add_le {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω) {F₁ F₂ : VecM n}
    (h₁ : IsExtendedDivMeasure Ω F₁) (h₂ : IsExtendedDivMeasure Ω F₂) :
    extDivMeasureNorm Ω (F₁ + F₂) ≤ extDivMeasureNorm Ω F₁ + extDivMeasureNorm Ω F₂ := by
  rw [extDivMeasureNorm_def, extDivMeasureNorm_def, extDivMeasureNorm_def, divMeasure_add hΩ h₁ h₂]
  have ht1 : ((F₁ + F₂).variation Ω).toReal ≤
      (F₁.variation Ω).toReal + (F₂.variation Ω).toReal :=
    ENNReal.toReal_le_add (VectorMeasure.variation_add_le (μ := F₁) (ν := F₂) Ω)
      (measure_ne_top _ _) (measure_ne_top _ _)
  have ht2 : ((divMeasure Ω F₁ + divMeasure Ω F₂).variation Ω).toReal ≤
      ((divMeasure Ω F₁).variation Ω).toReal + ((divMeasure Ω F₂).variation Ω).toReal :=
    ENNReal.toReal_le_add
      (VectorMeasure.variation_add_le (μ := divMeasure Ω F₁) (ν := divMeasure Ω F₂) Ω)
      (measure_ne_top _ _) (measure_ne_top _ _)
  linarith

theorem extDivMeasureNorm_eq_zero_iff {Ω : Set (Euc (Fin n))} {F : VecM n}
    (hF : IsConcentratedOn F Ω) : extDivMeasureNorm Ω F = 0 ↔ F = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  rw [extDivMeasureNorm_def] at h0
  have hvarΩ_toReal : (F.variation Ω).toReal = 0 :=
    le_antisymm (by linarith [ENNReal.toReal_nonneg (a := (divMeasure Ω F).variation Ω)])
      ENNReal.toReal_nonneg
  have hvarΩ : F.variation Ω = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp hvarΩ_toReal |>.resolve_right (measure_ne_top _ _)
  have hvar_univ : F.variation univ = 0 :=
    measure_mono_null (fun x _ ↦ em (x ∈ Ω)) (measure_union_null hvarΩ (isConcentratedOn_iff.mp hF))
  exact VectorMeasure.ext fun A _ ↦ eNorm_eq_zero.mp <| nonpos_iff_eq_zero.mp <|
    (F.eNorm_measure_le_variation A).trans ((measure_mono (subset_univ A)).trans_eq hvar_univ)

end ExtendedDivMeasure

/-! ### 3. $L^p$-divergence-measure vector fields $\mathcal{DM}^p(\Omega)$ -/

section LpDivMeasure
variable {n : ℕ}

/-- The distributional divergence total variation $|\mathrm{div}\,f|(\Omega)$ of a vector field
$f : \mathbb{R}^n \to \mathbb{R}^n$ on `Ω` (Definition 2.3, Eqs. 2.8–2.9). -/
noncomputable def lpDivTotalVariation (Ω : Set (Euc (Fin n)))
    (f : Euc (Fin n) → Euc (Fin n)) : ℝ≥0∞ :=
  ⨆ (φ : Euc (Fin n) → ℝ) (_ : ContDiff ℝ 1 φ) (_ : HasCompactSupport φ) (_ : tsupport φ ⊆ Ω)
    (_ : ∀ x, |φ x| ≤ 1), ENNReal.ofReal (∫ x in Ω, ⟪gradient φ x, f x⟫)

theorem lpDivTotalVariation_def (Ω : Set (Euc (Fin n))) (f : Euc (Fin n) → Euc (Fin n)) :
    lpDivTotalVariation Ω f = ⨆ (φ : Euc (Fin n) → ℝ) (_ : ContDiff ℝ 1 φ) (_ : HasCompactSupport φ)
      (_ : tsupport φ ⊆ Ω) (_ : ∀ x, |φ x| ≤ 1),
      ENNReal.ofReal (∫ x in Ω, ⟪gradient φ x, f x⟫) := (rfl)

/-- Membership in $\mathcal{DM}^p(\Omega)$ ($1 \le p \le \infty$, Definition 2.3). -/
def IsLpDivMeasure (Ω : Set (Euc (Fin n))) (p : ℝ≥0∞) (f : Euc (Fin n) → Euc (Fin n)) : Prop :=
  1 ≤ p ∧ MemLp f p (volume.restrict Ω) ∧ lpDivTotalVariation Ω f < ⊤

theorem isLpDivMeasure_def (Ω : Set (Euc (Fin n))) (p : ℝ≥0∞) (f : Euc (Fin n) → Euc (Fin n)) :
    IsLpDivMeasure Ω p f =
      (1 ≤ p ∧ MemLp f p (volume.restrict Ω) ∧ lpDivTotalVariation Ω f < ⊤) := (rfl)

@[grind =] theorem isLpDivMeasure_iff {Ω : Set (Euc (Fin n))} {p : ℝ≥0∞}
    {f : Euc (Fin n) → Euc (Fin n)} :
    IsLpDivMeasure Ω p f ↔ 1 ≤ p ∧ MemLp f p (volume.restrict Ω) ∧ lpDivTotalVariation Ω f < ⊤ :=
  Iff.rfl

/-- **Equation (2.9)** (`\label{eq:lp_product_represenation}`). -/
theorem integral_gradient_withDensityᵥ_eq {Ω : Set (Euc (Fin n))}
    {f : Euc (Fin n) → Euc (Fin n)} (hf : IntegrableOn f Ω volume)
    {φ : Euc (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∫ᵛ x, gradient φ x ∂[innerSL ℝ; (volume.restrict Ω).withDensityᵥ f] =
      ∫ x in Ω, ⟪gradient φ x, f x⟫ := by
  rw [VectorMeasure.integral_withDensityᵥ (innerSL ℝ) hf
    (integrable_gradient_vectorMeasure _ hφ hc)]; rfl

theorem divTotalVariation_withDensityᵥ_eq {Ω : Set (Euc (Fin n))}
    {f : Euc (Fin n) → Euc (Fin n)} (hf : IntegrableOn f Ω volume) :
    divTotalVariation Ω ((volume.restrict Ω).withDensityᵥ f) = lpDivTotalVariation Ω f := by
  simp only [divTotalVariation_def, lpDivTotalVariation_def]
  exact iSup_congr fun _ ↦ iSup_congr fun hφ ↦ iSup_congr fun hc ↦ iSup_congr fun _ ↦
    iSup_congr fun _ ↦ congrArg ENNReal.ofReal (integral_gradient_withDensityᵥ_eq hf hφ hc)

theorem isLpDivMeasure_iff_isExtendedDivMeasure_withDensityᵥ
    {Ω : Set (Euc (Fin n))} (hΩ : MeasurableSet Ω) {p : ℝ≥0∞}
    {f : Euc (Fin n) → Euc (Fin n)} (hf : IntegrableOn f Ω volume) :
    IsLpDivMeasure Ω p f ↔ 1 ≤ p ∧ MemLp f p (volume.restrict Ω) ∧
      IsExtendedDivMeasure Ω ((volume.restrict Ω).withDensityᵥ f) := by
  rw [isLpDivMeasure_iff, isExtendedDivMeasure_iff, divTotalVariation_withDensityᵥ_eq hf]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ ⟨isConcentratedOn_restrict_withDensityᵥ volume hΩ f, h⟩, fun h ↦ h.2⟩

theorem isLpDivMeasure_iff_of_volume_ne_top {Ω : Set (Euc (Fin n))} (hΩ : MeasurableSet Ω)
    (hfin : volume Ω ≠ ⊤) {p : ℝ≥0∞} {f : Euc (Fin n) → Euc (Fin n)} :
    IsLpDivMeasure Ω p f ↔ 1 ≤ p ∧ MemLp f p (volume.restrict Ω) ∧
      IsExtendedDivMeasure Ω ((volume.restrict Ω).withDensityᵥ f) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hfin.lt_top⟩
  exact ⟨fun h ↦ (isLpDivMeasure_iff_isExtendedDivMeasure_withDensityᵥ hΩ
      (h.2.1.integrable h.1)).mp h,
    fun ⟨hp, hm, hext⟩ ↦ (isLpDivMeasure_iff_isExtendedDivMeasure_withDensityᵥ hΩ
      (hm.integrable hp)).mpr ⟨hp, hm, hext⟩⟩

private lemma setIntegral_gradient_eq_withDensityᵥ_compact {Ω K : Set (Euc (Fin n))}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Euc (Fin n) → Euc (Fin n)}
    (hf : MemLp f p (volume.restrict Ω)) {φ : Euc (Fin n) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hsupp : tsupport φ ⊆ K) :
    ∫ x in Ω, ⟪gradient φ x, f x⟫ =
      ∫ᵛ x, gradient φ x ∂[innerSL ℝ; (volume.restrict K).withDensityᵥ f] := by
  have : IsFiniteMeasure ((volume : Measure (Euc (Fin n))).restrict K) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hK.measure_lt_top⟩
  have hfK : IntegrableOn f K volume :=
    (hf.mono_measure (Measure.restrict_mono hKΩ le_rfl)).integrable hp
  rw [integral_gradient_withDensityᵥ_eq hfK hφ hc,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun hx ↦
        hxΩ (hKΩ (hsupp (tsupport_gradient_subset φ hx))), inner_zero_left],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxK ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun hx ↦
        hxK (hsupp (tsupport_gradient_subset φ hx)), inner_zero_left]]

private noncomputable def lpDivLinearFunctional {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Euc (Fin n) → Euc (Fin n)}
    (hf : MemLp f p (volume.restrict Ω)) : 𝓓(⟨Ω, hΩ⟩, ℝ) →ₗ[ℝ] ℝ where
  toFun φ := -∫ x in Ω, ⟪gradient (φ : Euc (Fin n) → ℝ) x, f x⟫
  map_add' φ ψ := by
    let K : Set (Euc (Fin n)) := tsupport (φ : Euc (Fin n) → ℝ) ∪ tsupport (ψ : Euc (Fin n) → ℝ)
    have hK : IsCompact K := φ.hasCompactSupport.isCompact.union ψ.hasCompactSupport.isCompact
    have hKΩ : K ⊆ Ω := union_subset φ.tsupport_subset ψ.tsupport_subset
    have hφ1 : ContDiff ℝ 1 (φ : Euc (Fin n) → ℝ) := φ.contDiff.of_le (by simp)
    have hψ1 : ContDiff ℝ 1 (ψ : Euc (Fin n) → ℝ) := ψ.contDiff.of_le (by simp)
    have hsum : (↑(φ + ψ) : Euc (Fin n) → ℝ) = (φ : Euc (Fin n) → ℝ) + (ψ : Euc (Fin n) → ℝ) := rfl
    rw [hsum, setIntegral_gradient_eq_withDensityᵥ_compact
        (φ := (φ : Euc (Fin n) → ℝ) + (ψ : Euc (Fin n) → ℝ)) hK hKΩ hp hf (hφ1.add hψ1)
        (φ.hasCompactSupport.add ψ.hasCompactSupport) (tsupport_add _ _),
      setIntegral_gradient_eq_withDensityᵥ_compact hK hKΩ hp hf hφ1 φ.hasCompactSupport
        subset_union_left,
      setIntegral_gradient_eq_withDensityᵥ_compact hK hKΩ hp hf hψ1 ψ.hasCompactSupport
        subset_union_right, gradient_add_of_contDiff hφ1 hψ1,
      VectorMeasure.integral_add (integrable_gradient_vectorMeasure _ hφ1 φ.hasCompactSupport)
        (integrable_gradient_vectorMeasure _ hψ1 ψ.hasCompactSupport), neg_add]
  map_smul' c φ := by
    change -∫ x in Ω, ⟪gradient (c • (φ : Euc (Fin n) → ℝ)) x, f x⟫ = _
    simp_rw [gradient_smul_fun, Pi.smul_apply, real_inner_smul_left]
    rw [integral_const_mul, RingHom.id_apply, smul_eq_mul, mul_neg]

/-- Riesz representation for $\mathrm{div}\,f$ when $f \in \mathcal{DM}^p(\Omega)$ (Eq. 2.10). -/
theorem existsUnique_lpDivMeasure {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω) {p : ℝ≥0∞}
    {f : Euc (Fin n) → Euc (Fin n)} (hf : IsLpDivMeasure Ω p f) :
    ∃! σ : SignM n, IsConcentratedOn σ Ω ∧
      ∀ φ : Euc (Fin n) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        ∫ᵛ x, φ x ∂[mulRR; σ] = -∫ x in Ω, ⟪gradient φ x, f x⟫ := by
  have hmass : Distribution.mass (lpDivLinearFunctional hΩ hf.1 hf.2.1) < ⊤ := by
    refine (Distribution.mass_le_iff.mpr fun φ hφ1 ↦ ?_).trans_lt hf.2.2
    have hφ_c1 : ContDiff ℝ 1 (φ : Euc (Fin n) → ℝ) := φ.contDiff.of_le (by simp)
    change ‖-∫ x in Ω, ⟪gradient (φ : Euc (Fin n) → ℝ) x, f x⟫‖ₑ ≤ _
    rw [eNorm_neg, Real.eNorm_eq_ofReal_abs]
    rcases le_total 0 (∫ x in Ω, ⟪gradient (φ : Euc (Fin n) → ℝ) x, f x⟫) with hp' | hn'
    · rw [abs_of_nonneg hp']
      exact le_iSup_of_le φ <| le_iSup_of_le hφ_c1 <| le_iSup_of_le φ.hasCompactSupport <|
        le_iSup_of_le φ.tsupport_subset <|
        le_iSup_of_le (fun x ↦ (Real.norm_eq_abs _).symm.trans_le (hφ1 x)) le_rfl
    · have hneg_eq : -(∫ x in Ω, ⟪gradient (φ : Euc (Fin n) → ℝ) x, f x⟫) =
          ∫ x in Ω, ⟪gradient (-(φ : Euc (Fin n) → ℝ)) x, f x⟫ := by
        simp_rw [gradient_neg_fun, Pi.neg_apply, inner_neg_left, integral_neg]
      rw [abs_of_nonpos hn', hneg_eq]
      exact le_iSup_of_le (-φ) <| le_iSup_of_le hφ_c1.neg <| le_iSup_of_le φ.hasCompactSupport.neg
        <| le_iSup_of_le ((tsupport_neg _).trans_subset φ.tsupport_subset)
        <| le_iSup_of_le (fun x ↦ by simpa [Real.norm_eq_abs] using hφ1 x) le_rfl
  obtain ⟨σ, hσ_conc, hσ_eq, -⟩ :=
    exists_signedMeasure_of_mass_lt_top hΩ (lpDivLinearFunctional hΩ hf.1 hf.2.1) hmass
  have hc1 : ∀ φ : Euc (Fin n) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ᵛ x, φ x ∂[mulRR; σ] = -∫ x in Ω, ⟪gradient φ x, f x⟫ := fun φ hφ hc hsupp ↦ by
    obtain ⟨δ, hδ, hδΩ⟩ := hc.isCompact.exists_cthickening_subset_open hΩ hsupp
    have hWL : thickening (δ / 2) (tsupport φ) ⊆ cthickening δ (tsupport φ) :=
      thickening_subset_cthickening_of_le (by linarith) _
    rw [setIntegral_gradient_eq_withDensityᵥ_compact hc.isCompact.cthickening hδΩ hf.1 hf.2.1
      hφ hc (self_subset_cthickening _)]
    exact integral_eq_neg_integral_gradient_contDiff_one_of_smooth isOpen_thickening
      (fun ψ hψ hcψ hsψ ↦ (hσ_eq ⟨ψ, hψ, hcψ, hsψ.trans (hWL.trans hδΩ)⟩).trans <|
        congrArg Neg.neg <| setIntegral_gradient_eq_withDensityᵥ_compact hc.isCompact.cthickening
          hδΩ hf.1 hf.2.1 (hψ.of_le (by simp)) hcψ (hsψ.trans hWL))
      hφ hc (self_subset_thickening (half_pos hδ) _)
  exact ⟨σ, ⟨hσ_conc, hc1⟩, fun τ ⟨hτ_conc, hτ_c1⟩ ↦
    signedMeasure_eq_of_isConcentratedOn_of_integral_smooth_eq hΩ hτ_conc hσ_conc fun φ hφ hc hs ↦
      (hτ_c1 φ (hφ.of_le (by simp)) hc hs).trans (hc1 φ (hφ.of_le (by simp)) hc hs).symm⟩

/-- The distributional divergence measure $\mathrm{div}\,f$ of $f \in \mathcal{DM}^p(\Omega)$, and
`0` outside that domain. -/
noncomputable def lpDivMeasure (Ω : Set (Euc (Fin n))) (p : ℝ≥0∞)
    (f : Euc (Fin n) → Euc (Fin n)) : SignM n := by
  classical
  exact if h : IsOpen Ω ∧ IsLpDivMeasure Ω p f then
    (existsUnique_lpDivMeasure h.1 h.2).choose else 0

theorem lpDivMeasure_def (Ω : Set (Euc (Fin n))) (p : ℝ≥0∞) (f : Euc (Fin n) → Euc (Fin n)) :
    lpDivMeasure Ω p f = (by classical exact if h : IsOpen Ω ∧ IsLpDivMeasure Ω p f then
      (existsUnique_lpDivMeasure h.1 h.2).choose else 0) := (rfl)

/-- **Equation (2.10)**: integration-by-parts formula for $f \in \mathcal{DM}^p(\Omega)$. -/
theorem integral_lpDivMeasure_eq_neg_setIntegral_gradient {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {p : ℝ≥0∞} {f : Euc (Fin n) → Euc (Fin n)} (hf : IsLpDivMeasure Ω p f)
    {φ : Euc (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hsupp : tsupport φ ⊆ Ω) :
    ∫ᵛ x, φ x ∂[mulRR; lpDivMeasure Ω p f] = -∫ x in Ω, ⟪gradient φ x, f x⟫ := by
  classical
  unfold lpDivMeasure
  rw [dite_eq_left ⟨hΩ, hf⟩]
  exact (existsUnique_lpDivMeasure hΩ hf).choose_spec.1.2 φ hφ hc hsupp

theorem lpDivMeasure_eq_divMeasure_withDensityᵥ {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {p : ℝ≥0∞} {f : Euc (Fin n) → Euc (Fin n)} (hf : IsLpDivMeasure Ω p f)
    (hint : IntegrableOn f Ω volume) :
    lpDivMeasure Ω p f = divMeasure Ω ((volume.restrict Ω).withDensityᵥ f) := by
  classical
  have hext : IsExtendedDivMeasure Ω ((volume.restrict Ω).withDensityᵥ f) :=
    ((isLpDivMeasure_iff_isExtendedDivMeasure_withDensityᵥ hΩ.measurableSet hint).mp hf).2.2
  have hconc : IsConcentratedOn (lpDivMeasure Ω p f) Ω := by
    unfold lpDivMeasure
    rw [dite_eq_left ⟨hΩ, hf⟩]
    exact (existsUnique_lpDivMeasure hΩ hf).choose_spec.1.1
  refine signedMeasure_eq_of_isConcentratedOn_of_integral_smooth_eq hΩ hconc
    (isConcentratedOn_divMeasure _ _) fun φ hφ hc hs ↦ ?_
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  rw [integral_lpDivMeasure_eq_neg_setIntegral_gradient hΩ hf hφ1 hc hs,
    integral_divMeasure_eq_neg_integral_gradient hΩ hext hφ1 hc hs,
    integral_gradient_withDensityᵥ_eq hint hφ1 hc]

/-- The $\mathcal{DM}^p(\Omega)$ norm $\|f\|_{L^p(\Omega)} + |\mathrm{div}\,f|(\Omega)$
(Definition 2.3, line 667). -/
noncomputable def lpDivMeasureNorm (Ω : Set (Euc (Fin n))) (p : ℝ≥0∞)
    (f : Euc (Fin n) → Euc (Fin n)) : ℝ :=
  (eLpNorm f p (volume.restrict Ω)).toReal + ((lpDivMeasure Ω p f).variation Ω).toReal

theorem lpDivMeasureNorm_def (Ω : Set (Euc (Fin n))) (p : ℝ≥0∞) (f : Euc (Fin n) → Euc (Fin n)) :
    lpDivMeasureNorm Ω p f =
      (eLpNorm f p (volume.restrict Ω)).toReal + ((lpDivMeasure Ω p f).variation Ω).toReal := (rfl)

theorem lpDivMeasureNorm_nonneg (Ω : Set (Euc (Fin n))) (p : ℝ≥0∞)
    (f : Euc (Fin n) → Euc (Fin n)) : 0 ≤ lpDivMeasureNorm Ω p f :=
  add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

end LpDivMeasure

/-! ### 4. Distributional normal traces and measure representation (Definition 2.4 & Lemma 2.6) -/

section NormalTrace
variable {n : ℕ}

private noncomputable def vecMeasureBilinLinear (Ω : Opens (Euc (Fin n)))
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ)
    (μ : VectorMeasure (Euc (Fin n)) E₂) [IsFiniteMeasure μ.variation] : 𝓓(Ω, E₁) →ₗ[ℝ] ℝ where
  toFun ψ := ∫ᵛ x, ψ x ∂[B; μ]
  map_add' ψ₁ ψ₂ := VectorMeasure.integral_add
    (ψ₁.continuous.integrable_of_hasCompactSupport ψ₁.hasCompactSupport)
    (ψ₂.continuous.integrable_of_hasCompactSupport ψ₂.hasCompactSupport)
  map_smul' c ψ := by
    simpa [RingHom.id_apply] using VectorMeasure.integral_fun_smul μ B c (ψ : Euc (Fin n) → E₁)

private lemma continuous_vecMeasureBilinLinear (Ω : Opens (Euc (Fin n)))
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ)
    (μ : VectorMeasure (Euc (Fin n)) E₂) [IsFiniteMeasure μ.variation] :
    Continuous (vecMeasureBilinLinear Ω B μ) := by
  have hle : Distribution.mass (vecMeasureBilinLinear Ω B μ) ≤ 1 * ‖B‖ₑ * μ.variation univ :=
    Distribution.mass_le_iff.mpr fun ψ hψ1 ↦
      VectorMeasure.eNorm_integral_le_of_eNorm_le_const (ae_of_all _ fun x ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_le_one]; exact hψ1 x)
  have hlt : 1 * ‖B‖ₑ * μ.variation univ < ⊤ := by
    rw [one_mul]; exact ENNReal.mul_lt_top eNorm_lt_top (measure_lt_top μ.variation univ)
  exact (Distribution.hasLocallyFiniteMass_of_mass_ne_top _ (hle.trans_lt hlt).ne).continuous

/-- The order-zero distribution in $\mathcal{D}'(\Omega)$ induced by a finite signed measure `σ`. -/
noncomputable def signedMeasureDist (Ω : Opens (Euc (Fin n))) (σ : SignM n) : 𝓓'(Ω, ℝ) where
  toFun := vecMeasureBilinLinear Ω mulRR σ
  map_add' := (vecMeasureBilinLinear Ω mulRR σ).map_add
  map_smul' := (vecMeasureBilinLinear Ω mulRR σ).map_smul
  cont := continuous_vecMeasureBilinLinear Ω mulRR σ

@[simp] theorem signedMeasureDist_apply (Ω : Opens (Euc (Fin n))) (σ : SignM n) (φ : 𝓓(Ω, ℝ)) :
    signedMeasureDist Ω σ φ = ∫ᵛ x, φ x ∂[mulRR; σ] := (rfl)

/-- The distributional divergence $\mathrm{div}\,\mathbf{F} \in \mathcal{D}'(\Omega)$ of any finite
vector measure $\mathbf{F}$ on $\mathbb{R}^n$. -/
noncomputable def divDist (Ω : Opens (Euc (Fin n))) (F : VecM n) : 𝓓'(Ω, ℝ) where
  toFun := divLinearFunctional Ω.isOpen F
  map_add' := (divLinearFunctional Ω.isOpen F).map_add
  map_smul' := (divLinearFunctional Ω.isOpen F).map_smul
  cont := by
    let gradCLM : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, Euc (Fin n)) :=
      (TestFunction.postcompCLM
        (InnerProductSpace.toDual ℝ (Euc (Fin n))).symm.toContinuousLinearMap).comp
        (TestFunction.fderivCLM ℝ ⊤ ⊤)
    have heq : (divLinearFunctional Ω.isOpen F : 𝓓(Ω, ℝ) → ℝ) =
        fun φ ↦ -vecMeasureBilinLinear Ω (innerSL ℝ) F (gradCLM φ) := rfl
    rw [heq]; exact ((continuous_vecMeasureBilinLinear Ω (innerSL ℝ) F).comp gradCLM.continuous).neg

@[simp] theorem divDist_apply (Ω : Opens (Euc (Fin n))) (F : VecM n) (φ : 𝓓(Ω, ℝ)) :
    divDist Ω F φ = -∫ᵛ x, gradient (φ : Euc (Fin n) → ℝ) x ∂[innerSL ℝ; F] := (rfl)

theorem divDist_eq_signedMeasureDist_divMeasure (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) :
    divDist Ω F = signedMeasureDist Ω (divMeasure (Ω : Set (Euc (Fin n))) F) := by
  ext φ
  exact (integral_divMeasure_eq_neg_integral_gradient_smooth Ω.isOpen hF
    φ.contDiff φ.hasCompactSupport φ.tsupport_subset).symm

/-- **Interior normal trace pairing** $\langle \mathbf{F} \cdot \nu, \varphi \rangle_{\partial E}$
(Definition 2.4, Eq. 2.12 `\label{normal_trace}`). -/
noncomputable def normalTraceC1 (Ω : Set (Euc (Fin n))) (F : VecM n) (E : Set (Euc (Fin n)))
    (φ : Euc (Fin n) → ℝ) : ℝ :=
  -∫ᵛ x, E.indicator (gradient φ) x ∂[innerSL ℝ; F] -
    ∫ᵛ x, E.indicator φ x ∂[mulRR; divMeasure Ω F]

theorem normalTraceC1_def (Ω : Set (Euc (Fin n))) (F : VecM n) (E : Set (Euc (Fin n)))
    (φ : Euc (Fin n) → ℝ) : normalTraceC1 Ω F E φ =
      -∫ᵛ x, E.indicator (gradient φ) x ∂[innerSL ℝ; F] -
        ∫ᵛ x, E.indicator φ x ∂[mulRR; divMeasure Ω F] := (rfl)

theorem normalTraceC1_eq_restrict (Ω : Set (Euc (Fin n))) (F : VecM n) {E : Set (Euc (Fin n))}
    (hE : MeasurableSet E) (φ : Euc (Fin n) → ℝ) : normalTraceC1 Ω F E φ =
      -∫ᵛ x, gradient φ x ∂[innerSL ℝ; F.restrict E] -
        ∫ᵛ x, φ x ∂[mulRR; (divMeasure Ω F).restrict E] := by
  rw [normalTraceC1_def, VectorMeasure.integral_indicator hE, VectorMeasure.integral_indicator hE]

/-- **Distributional normal trace** $\langle \mathbf{F} \cdot \nu, \cdot \rangle_{\partial E} \in
\mathcal{D}'(\Omega)$ (Definition 2.4, Eq. 2.13 `\label{eq:normaltrace_eq}`). -/
noncomputable def normalTraceDist (Ω : Opens (Euc (Fin n))) (F : VecM n)
    (E : Set (Euc (Fin n))) : 𝓓'(Ω, ℝ) :=
  divDist Ω (F.restrict E) - signedMeasureDist Ω ((divMeasure (Ω : Set (Euc (Fin n))) F).restrict E)

/-- **Equation (2.13)** (`\label{eq:normaltrace_eq}`). -/
theorem normalTraceDist_def (Ω : Opens (Euc (Fin n))) (F : VecM n) (E : Set (Euc (Fin n))) :
    normalTraceDist Ω F E = divDist Ω (F.restrict E) -
      signedMeasureDist Ω ((divMeasure (Ω : Set (Euc (Fin n))) F).restrict E) := (rfl)

@[simp] theorem normalTraceDist_apply (Ω : Opens (Euc (Fin n))) (F : VecM n)
    {E : Set (Euc (Fin n))} (hE : MeasurableSet E) (φ : 𝓓(Ω, ℝ)) :
    normalTraceDist Ω F E φ = normalTraceC1 (Ω : Set (Euc (Fin n))) F E φ := by
  rw [normalTraceC1_eq_restrict _ _ hE]; rfl

/-- Measure representation of the normal trace $\langle \mathbf{F} \cdot \nu, \cdot
\rangle_{\partial E}$ on `Ω` by a signed Radon measure `ν` concentrated on `Ω` (Definition 2.4). -/
def HasNormalTraceMeasure (Ω : Set (Euc (Fin n))) (F : VecM n) (E : Set (Euc (Fin n)))
    (ν : SignM n) : Prop :=
  IsConcentratedOn ν Ω ∧ ∀ φ : Euc (Fin n) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    tsupport φ ⊆ Ω → normalTraceC1 Ω F E φ = ∫ᵛ x, φ x ∂[mulRR; ν]

theorem hasNormalTraceMeasure_def (Ω : Set (Euc (Fin n))) (F : VecM n) (E : Set (Euc (Fin n)))
    (ν : SignM n) : HasNormalTraceMeasure Ω F E ν = (IsConcentratedOn ν Ω ∧
      ∀ φ : Euc (Fin n) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        normalTraceC1 Ω F E φ = ∫ᵛ x, φ x ∂[mulRR; ν]) := (rfl)

@[grind =] theorem hasNormalTraceMeasure_iff {Ω : Set (Euc (Fin n))} {F : VecM n}
    {E : Set (Euc (Fin n))} {ν : SignM n} : HasNormalTraceMeasure Ω F E ν ↔ IsConcentratedOn ν Ω ∧
      ∀ φ : Euc (Fin n) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        normalTraceC1 Ω F E φ = ∫ᵛ x, φ x ∂[mulRR; ν] := Iff.rfl

theorem HasNormalTraceMeasure.unique {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω) {F : VecM n}
    {E : Set (Euc (Fin n))} {ν₁ ν₂ : SignM n}
    (h₁ : HasNormalTraceMeasure Ω F E ν₁) (h₂ : HasNormalTraceMeasure Ω F E ν₂) : ν₁ = ν₂ :=
  signedMeasure_eq_of_isConcentratedOn_of_integral_smooth_eq hΩ h₁.1 h₂.1 fun φ hφ hc hs ↦
    (h₁.2 φ (hφ.of_le (by simp)) hc hs).symm.trans (h₂.2 φ (hφ.of_le (by simp)) hc hs)

/-- **Lemma 2.6 (characterization with explicit trace formula)** (`main.tex` lines 714–732). -/
theorem hasNormalTraceMeasure_iff_eq_divMeasure_sub {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {F : VecM n} (hF : IsExtendedDivMeasure Ω F) {E : Set (Euc (Fin n))} (hE : MeasurableSet E)
    {ν : SignM n} : HasNormalTraceMeasure Ω F E ν ↔ IsExtendedDivMeasure Ω (F.restrict E) ∧
      ν = divMeasure Ω (F.restrict E) - (divMeasure Ω F).restrict E := by
  refine ⟨fun ⟨hν_conc, hν_eq⟩ ↦ ?_, fun ⟨hFE, hν⟩ ↦ ?_⟩
  · have hσ_conc := hν_conc.add ((isConcentratedOn_divMeasure Ω F).restrict E)
    have hrep : ∀ φ : Euc (Fin n) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        ∫ᵛ x, φ x ∂[mulRR; ν + (divMeasure Ω F).restrict E] =
          -∫ᵛ x, gradient φ x ∂[innerSL ℝ; F.restrict E] := fun φ hφ hc hsupp ↦ by
      rw [VectorMeasure.integral_add_vectorMeasure
          (hφ.continuous.integrable_of_hasCompactSupport hc)
          (hφ.continuous.integrable_of_hasCompactSupport hc),
        ← hν_eq φ hφ hc hsupp, normalTraceC1_eq_restrict Ω F hE φ]; ring
    obtain ⟨hFE, hdiv⟩ :=
      isExtendedDivMeasure_and_divMeasure_eq_of_integral_eq hΩ (hF.1.restrict E) hσ_conc hrep
    exact ⟨hFE, eq_sub_iff_add_eq.mpr hdiv.symm⟩
  · subst hν
    refine ⟨(isConcentratedOn_divMeasure Ω (F.restrict E)).sub
      ((isConcentratedOn_divMeasure Ω F).restrict E), fun φ hφ hc hsupp ↦ ?_⟩
    rw [VectorMeasure.integral_sub_vectorMeasure (hφ.continuous.integrable_of_hasCompactSupport hc)
        (hφ.continuous.integrable_of_hasCompactSupport hc),
      integral_divMeasure_eq_neg_integral_gradient hΩ hFE hφ hc hsupp,
      normalTraceC1_eq_restrict Ω F hE φ]

/-- **Lemma 2.6** (`main.tex` lines 714–732): `(∃ ν, HasNormalTraceMeasure Ω F E ν) ↔
IsExtendedDivMeasure Ω (F.restrict E)`. -/
theorem exists_hasNormalTraceMeasure_iff {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω) {F : VecM n}
    (hF : IsExtendedDivMeasure Ω F) {E : Set (Euc (Fin n))} (hE : MeasurableSet E) :
    (∃ ν, HasNormalTraceMeasure Ω F E ν) ↔ IsExtendedDivMeasure Ω (F.restrict E) := by
  simp_rw [hasNormalTraceMeasure_iff_eq_divMeasure_sub hΩ hF hE]
  exact ⟨fun ⟨_, hFE, _⟩ ↦ hFE, fun hFE ↦ ⟨_, hFE, rfl⟩⟩

end NormalTrace

end Papers.arxiv_2410_09214
