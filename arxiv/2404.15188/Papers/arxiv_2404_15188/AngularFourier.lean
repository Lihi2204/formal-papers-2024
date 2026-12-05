module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Myroshnychenko, K. Tatarko, V. Yaskin,
   "Answers to questions of Grünbaum and Loewner", arXiv:2404.15188,
   https://arxiv.org/abs/2404.15188, DOI: https://doi.org/10.1016/j.aim.2024.110081. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import PaperLib.Analysis.OperatorIdeal.HomogeneousFourier.PrincipalSymbol

import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Angular Fourier Transform on Schwartz Space and Homogeneous Functions

Formalizes the foundational angular Fourier transform machinery under standard Lean axioms on
`EuclideanSpace ℝ (Fin n)`:

1. **Angular Fourier transform on Schwartz functions and tempered distributions**:
   `schwartzNegCLM`, `angularFourierSchwartz`, `angularFourierDist`, `IsEvenDist`, and
   double-transform inversion `angularFourierDist_angularFourierDist_of_even`.
2. **Homogeneous functions as tempered distributions and smooth homogeneous Fourier transform**:
   `integrable_schwartz_mul_homog`, `homogTemperedDist`, `isEvenDist_homogTemperedDist`,
   `homogFourier`, linearity (`homogFourier_const_mul`, `homogFourier_neg`, `homogFourier_add`,
   `homogFourier_sub`), smoothness (`contDiffOn_homogFourier`), homogeneity
   (`homogFourier_smul_pos`), and parity properties (`homogPrincipalSymbol_of_even`,
   `homogFourier_neg_arg_of_even`).

## Main declarations

- `Papers.arxiv_2404_15188.schwartzNegCLM`
- `Papers.arxiv_2404_15188.angularFourierSchwartz`
- `Papers.arxiv_2404_15188.angularFourierDist`
- `Papers.arxiv_2404_15188.IsEvenDist`
- `Papers.arxiv_2404_15188.angularFourierDist_angularFourierDist_of_even`
- `Papers.arxiv_2404_15188.integrable_schwartz_mul_homog`
- `Papers.arxiv_2404_15188.homogTemperedDist`
- `Papers.arxiv_2404_15188.homogFourier`
- `Papers.arxiv_2404_15188.contDiffOn_homogFourier`
- `Papers.arxiv_2404_15188.homogFourier_smul_pos`
- `Papers.arxiv_2404_15188.homogPrincipalSymbol_of_even`
- `Papers.arxiv_2404_15188.homogFourier_neg_arg_of_even`

## Source correspondence

`main.tex`, Section 2 (`Preliminaries`, lines 129–136):
- Lines 129–134 (Schwartz and distributional Fourier transform, even inversion):
  `angularFourierSchwartz`, `angularFourierDist`, `IsEvenDist`,
  `angularFourierDist_angularFourierDist_of_even`.
- Lines 135–136 (homogeneous tempered distributions and smooth homogeneous Fourier transform):
  `homogTemperedDist`, `homogFourier`, `contDiffOn_homogFourier`, `homogFourier_smul_pos`,
  `homogPrincipalSymbol_of_even`, `homogFourier_neg_arg_of_even`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff ENNReal FourierTransform InnerProductSpace NNReal Pointwise Real
  RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2404_15188

/-! ### Section 1: Angular Fourier transform on Schwartz space and tempered distributions -/

/-- Negation $x \mapsto -x$ as a continuous $\mathbb{C}$-linear automorphism of Schwartz space. -/
def schwartzNegCLM (n : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n))).toContinuousLinearEquiv

@[simp, grind =]
theorem schwartzNegCLM_apply {n : ℕ} (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x : EuclideanSpace ℝ (Fin n)) :
    schwartzNegCLM n φ x = φ (-x) := by rfl

@[simp, grind =]
theorem schwartzNegCLM_schwartzNegCLM {n : ℕ} (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    schwartzNegCLM n (schwartzNegCLM n φ) = φ := by
  ext x
  simp

/-- The angular Fourier transform $\widehat{\varphi}(x) = \int_{\mathbb{R}^n} \varphi(y)
e^{-i\langle x, y\rangle}\,dy$ as a continuous $\mathbb{C}$-linear map on Schwartz space. -/
def angularFourierSchwartz {n : ℕ} :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft
      (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero (mul_pos two_pos Real.pi_pos).ne')))).comp
    (SchwartzMap.fourierTransformCLM ℂ)

/-- Definitional unfolding of `angularFourierSchwartz`. -/
theorem angularFourierSchwartz_def {n : ℕ} :
    angularFourierSchwartz (n := n) =
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft
          (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero (mul_pos two_pos Real.pi_pos).ne')))).comp
        (SchwartzMap.fourierTransformCLM ℂ) := by rfl

/-- Evaluation of `angularFourierSchwartz` via the rescaled unit-frequency Fourier transform. -/
theorem angularFourierSchwartz_eq_fourier {n : ℕ} (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x : EuclideanSpace ℝ (Fin n)) :
    angularFourierSchwartz φ x = (𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ((2 * Real.pi)⁻¹ • x) := by
  rfl

/-- Pointwise integral formula for the angular Fourier transform on Schwartz space:
$\widehat{\varphi}(x) = \int_{\mathbb{R}^n} \varphi(y) e^{-i\langle x, y\rangle}\,dy$. -/
theorem angularFourierSchwartz_apply {n : ℕ} (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x : EuclideanSpace ℝ (Fin n)) :
    angularFourierSchwartz φ x =
      ∫ y : EuclideanSpace ℝ (Fin n),
        φ y * Complex.exp (-Complex.I * (⟪x, y⟫_ℝ : ℂ)) := by
  rw [angularFourierSchwartz_eq_fourier]
  have hcoe : ((𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : EuclideanSpace ℝ (Fin n) → ℂ) =
      𝓕 (φ : EuclideanSpace ℝ (Fin n) → ℂ) := SchwartzMap.fourier_coe φ
  rw [congrFun hcoe ((2 * Real.pi)⁻¹ • x), Real.fourier_eq]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [Circle.smul_def, smul_eq_mul, mul_comm (_ : ℂ) (φ y), Real.fourierChar_apply]
  congr 2
  rw [real_inner_smul_right, real_inner_comm]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  push_cast
  field_simp [hpi]

/-- Applying the angular Fourier transform twice on Schwartz space yields $(2\pi)^n \varphi(-x)$. -/
@[simp, grind =]
theorem angularFourierSchwartz_angularFourierSchwartz {n : ℕ}
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n)) :
    angularFourierSchwartz (angularFourierSchwartz φ) x =
      ((2 * Real.pi : ℂ) ^ n) * φ (-x) := by
  rw [angularFourierSchwartz_eq_fourier]
  have hcoe1 : ((𝓕 (angularFourierSchwartz φ) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
      EuclideanSpace ℝ (Fin n) → ℂ) =
      𝓕 (angularFourierSchwartz φ : EuclideanSpace ℝ (Fin n) → ℂ) :=
    SchwartzMap.fourier_coe _
  have hcoe2 : (angularFourierSchwartz φ : EuclideanSpace ℝ (Fin n) → ℂ) =
      fun z ↦ 𝓕 (φ : EuclideanSpace ℝ (Fin n) → ℂ) ((2 * Real.pi)⁻¹ • z) := by
    ext z
    rw [angularFourierSchwartz_eq_fourier]
    exact congrFun (SchwartzMap.fourier_coe φ) _
  rw [congrFun hcoe1 ((2 * Real.pi)⁻¹ • x), hcoe2, TauCeti.fourier_comp_smul,
    finrank_euclideanSpace_fin, inv_inv, smul_smul,
    mul_inv_cancel₀ (mul_pos two_pos Real.pi_pos).ne', one_smul]
  have hinv : 𝓕 (𝓕 (φ : EuclideanSpace ℝ (Fin n) → ℂ)) x = φ (-x) := by
    have h1 := congrFun (φ.continuous.fourierInv_fourier_eq φ.integrable
      (𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)).integrable) (-x)
    rwa [Real.fourierInv_eq_fourier_neg, neg_neg] at h1
  rw [hinv, inv_pow, abs_inv, abs_of_pos (pow_pos (mul_pos two_pos Real.pi_pos) n), inv_inv,
    Complex.real_smul]
  push_cast
  rfl

/-- Operator-level double angular Fourier identity on Schwartz space. -/
theorem angularFourierSchwartz_comp_self {n : ℕ} (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    angularFourierSchwartz (angularFourierSchwartz φ) =
      ((2 * Real.pi : ℂ) ^ n) • schwartzNegCLM n φ := by
  ext x
  simp

/-- The angular Fourier transform on tempered distributions, defined by duality
$\langle \widehat{T}, \varphi \rangle = \langle T, \widehat{\varphi} \rangle$. -/
def angularFourierDist {n : ℕ}
    (T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ angularFourierSchwartz T

/-- Definitional unfolding of `angularFourierDist`. -/
theorem angularFourierDist_def {n : ℕ} (T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :
    angularFourierDist T = PointwiseConvergenceCLM.precomp ℂ angularFourierSchwartz T := by rfl

@[simp, grind =]
theorem angularFourierDist_apply {n : ℕ} (T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    angularFourierDist T φ = T (angularFourierSchwartz φ) := by rfl

/-- A tempered distribution $T \in \mathcal{S}'(\mathbb{R}^n)$ is *even* if it is invariant under
reflection of test functions: $\langle T, \varphi \circ (-\mathrm{id}) \rangle =
\langle T, \varphi \rangle$. -/
def IsEvenDist {n : ℕ} (T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) : Prop :=
  ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), T (schwartzNegCLM n φ) = T φ

/-- Definitional unfolding of `IsEvenDist`. -/
theorem isEvenDist_def {n : ℕ} (T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :
    IsEvenDist T ↔ ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), T (schwartzNegCLM n φ) = T φ :=
  Iff.rfl

@[simp, grind =]
theorem isEvenDist_iff {n : ℕ} {T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)} :
    IsEvenDist T ↔ ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), T (schwartzNegCLM n φ) = T φ :=
  Iff.rfl

/-- For every even tempered distribution $T$ on $\mathbb{R}^n$, applying the angular distributional
Fourier transform twice multiplies $T$ by $(2\pi)^n$. -/
theorem angularFourierDist_angularFourierDist_of_even {n : ℕ}
    {T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)} (hT : IsEvenDist T) :
    angularFourierDist (angularFourierDist T) = ((2 * Real.pi : ℂ) ^ n) • T := by
  ext φ
  rw [angularFourierDist_apply, angularFourierDist_apply, angularFourierSchwartz_comp_self,
    map_smul, hT φ]
  rfl

/-! ### Section 2: Homogeneous tempered distributions and smooth homogeneous Fourier transform -/

/-- Canonical unit-to-double-radius smooth bump on `EuclideanSpace ℝ (Fin n)`. -/
def stdBump (n : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- Definitional unfolding of `stdBump`. -/
theorem stdBump_def (n : ℕ) :
    stdBump n = ⟨1, 2, zero_lt_one, one_lt_two⟩ := by rfl

/-- The unit sphere in $\mathbb{R}^n$ is contained in $\mathbb{R}^n \setminus \{0\}$. -/
theorem sphere_subset_compl_zero (n : ℕ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
  fun _ hω h0 ↦ by simp [Set.mem_singleton_iff.mp h0] at hω

/-- A function continuous on $\mathbb{R}^n \setminus \{0\}$ and positively homogeneous of degree
$-k$ satisfies $|f(x)| \le M \|x\|^{-k}$ on $\mathbb{R}^n \setminus \{0\}$. -/
theorem exists_norm_bound_of_homog {n : ℕ} {k : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : ContinuousOn f {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hf_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, f (t • x) = t ^ (-k) * f x) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → |f x| ≤ M * ‖x‖ ^ (-k) := by
  obtain ⟨Mf, hMf⟩ := ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).image_of_continuousOn
    (hf_cont.mono (sphere_subset_compl_zero n))).isBounded.subset_closedBall 0
  refine ⟨max Mf 0, le_max_right _ _, fun x hx ↦ ?_⟩
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
  have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hx_pos.ne']
  have hfu_ball : f u ∈ Metric.closedBall (0 : ℝ) Mf := hMf ⟨u, hu_mem, rfl⟩
  have hfu_le : |f u| ≤ Mf := by simpa [Metric.mem_closedBall, dist_zero_right] using hfu_ball
  have hfu : |f u| ≤ max Mf 0 := hfu_le.trans (le_max_left _ _)
  have heq : f x = ‖x‖ ^ (-k) * f u := by
    conv_lhs => rw [← smul_inv_smul₀ hx_pos.ne' x]
    exact hf_hom ‖x‖ hx_pos u (smul_ne_zero (inv_ne_zero hx_pos.ne') hx)
  rw [heq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right hfu (Real.rpow_pos_of_pos hx_pos _).le

private lemma integrable_norm_rpow_indicator_ball_add_compl {n : ℕ} [NeZero n] {k : ℝ}
    (hk_pos : 0 < k) (hk_lt : k < (n : ℝ)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).indicator (fun z ↦ ‖z‖ ^ (-k)) x +
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ.indicator
          (fun z ↦ ‖z‖ ^ (-(n : ℝ) - 1 - k)) x) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [NeZero.pos n])
  have hint1 : Integrable ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).indicator
      (fun z ↦ ‖z‖ ^ (-k))) := by
    rw [integrable_indicator_iff isClosed_closedBall.measurableSet]
    have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2 :=
      Metric.closedBall_subset_ball one_lt_two
    refine (TauCeti.integrableOn_norm_rpow_ball (R := 2) ?_).mono_set hsub
    rw [finrank_euclideanSpace_fin]; linarith
  have hint2 : Integrable ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ.indicator
      (fun z ↦ ‖z‖ ^ (-(n : ℝ) - 1 - k))) := by
    rw [integrable_indicator_iff isClosed_closedBall.measurableSet.compl,
      TauCeti.integrableOn_norm_rpow_compl_closedBall_iff zero_lt_one,
      finrank_euclideanSpace_fin]
    linarith
  exact hint1.add hint2

/-- Every function continuous on $\mathbb{R}^n \setminus \{0\}$ and positively homogeneous of
degree $-k$ ($0 < k < n$) is integrable against every Schwartz test function. -/
theorem integrable_schwartz_mul_homog {n : ℕ} {k : ℝ} (hk_pos : 0 < k) (hk_lt : k < (n : ℝ))
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : ContinuousOn f {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hf_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, f (t • x) = t ^ (-k) * f x)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ φ x * (f x : ℂ)) := by
  have hn_pos : 0 < n := by
    by_contra h; push Not at h; interval_cases n; simp at hk_lt; linarith
  have : NeZero n := ⟨hn_pos.ne'⟩
  obtain ⟨M, hM_nn, hM_bd⟩ := exists_norm_bound_of_homog hf_cont hf_hom
  have h0_ae : ({(0 : EuclideanSpace ℝ (Fin n))} : Set _)ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
  have hmeas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ φ x * (f x : ℂ)) volume := by
    have h0_mem : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
        x ∈ ({(0 : EuclideanSpace ℝ (Fin n))} : Set _)ᶜ := h0_ae
    rw [← Measure.restrict_eq_self_of_ae_mem h0_mem]
    exact (φ.continuous.continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn hf_cont)).aestronglyMeasurable
      isOpen_compl_singleton.measurableSet
  let S : ℝ := SchwartzMap.seminorm ℂ 0 0 φ + SchwartzMap.seminorm ℂ (n + 1) 0 φ
  have hdom := (integrable_norm_rpow_indicator_ball_add_compl hk_pos hk_lt).const_mul (M * S)
  refine hdom.mono' hmeas ?_
  filter_upwards [h0_ae] with x hx0
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hS0 : ‖φ x‖ ≤ S :=
    (SchwartzMap.norm_le_seminorm ℂ φ x).trans
      (le_add_of_nonneg_right (apply_nonneg (SchwartzMap.seminorm ℂ (n + 1) 0) φ))
  have hSn : ‖x‖ ^ (n + 1) * ‖φ x‖ ≤ S :=
    (SchwartzMap.norm_pow_mul_le_seminorm ℂ φ (n + 1) x).trans
      (le_add_of_nonneg_left (apply_nonneg (SchwartzMap.seminorm ℂ 0 0) φ))
  by_cases hx1 : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
  · rw [Set.indicator_of_mem hx1, Set.indicator_of_notMem (not_not.mpr hx1), add_zero]
    calc ‖φ x‖ * |f x| ≤ S * (M * ‖x‖ ^ (-k)) :=
          mul_le_mul hS0 (hM_bd x hx0) (abs_nonneg _)
            ((norm_nonneg (φ x)).trans hS0)
      _ = M * S * ‖x‖ ^ (-k) := by ring
  · rw [Set.indicator_of_notMem hx1, Set.indicator_of_mem (Set.mem_compl hx1), zero_add]
    have hφ_le : ‖φ x‖ ≤ S * ‖x‖ ^ (-(n : ℝ) - 1) := by
      rw [show -(n : ℝ) - 1 = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg hx_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
        le_div_iff₀ (pow_pos hx_pos (n + 1)), mul_comm]
      exact hSn
    calc ‖φ x‖ * |f x| ≤ (S * ‖x‖ ^ (-(n : ℝ) - 1)) * (M * ‖x‖ ^ (-k)) :=
          mul_le_mul hφ_le (hM_bd x hx0) (abs_nonneg _)
            (mul_nonneg ((norm_nonneg (φ x)).trans hS0) (by positivity))
      _ = M * S * (‖x‖ ^ (-(n : ℝ) - 1) * ‖x‖ ^ (-k)) := by ring
      _ = M * S * ‖x‖ ^ (-(n : ℝ) - 1 - k) := by
          rw [← Real.rpow_add hx_pos, show -(n : ℝ) - 1 + -k = -(n : ℝ) - 1 - k by ring]

private lemma exists_homog_schwartz_bound {n : ℕ} {k : ℝ}
    (hk_pos : 0 < k) (hk_lt : k < (n : ℝ))
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : ContinuousOn f {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hf_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, f (t • x) = t ^ (-k) * f x) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        ‖∫ x, φ x * (f x : ℂ)‖ ≤
          C * s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n)) ℂ) φ := by
  have hn_pos : 0 < n := by
    by_contra h; push Not at h; interval_cases n; simp at hk_lt; linarith
  have : NeZero n := ⟨hn_pos.ne'⟩
  obtain ⟨M, hM_nn, hM_bd⟩ := exists_norm_bound_of_homog hf_cont hf_hom
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).indicator (fun z ↦ ‖z‖ ^ (-k)) x +
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ.indicator
        (fun z ↦ ‖z‖ ^ (-(n : ℝ) - 1 - k)) x
  have hw_int : Integrable w := integrable_norm_rpow_indicator_ball_add_compl hk_pos hk_lt
  have hw_nn : ∀ x, 0 ≤ w x := fun x ↦ add_nonneg
    (Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) x)
    (Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) x)
  refine ⟨{(0, 0), (n + 1, 0)}, 2 * M * ∫ x, w x,
    mul_nonneg (mul_nonneg two_pos.le hM_nn) (integral_nonneg hw_nn), fun φ ↦ ?_⟩
  let s_fin : Finset (ℕ × ℕ) := {(0, 0), (n + 1, 0)}
  let P : ℝ := s_fin.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n)) ℂ) φ
  have hP0 : SchwartzMap.seminorm ℂ 0 0 φ ≤ P := by
    have hmem : ((0 : ℕ), (0 : ℕ)) ∈ s_fin := Finset.mem_insert_self _ _
    exact Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ _ _) hmem) φ
  have hPn : SchwartzMap.seminorm ℂ (n + 1) 0 φ ≤ P := by
    have hmem : (n + 1, (0 : ℕ)) ∈ s_fin := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ _ _) hmem) φ
  have hP_nn : 0 ≤ P := (apply_nonneg (SchwartzMap.seminorm ℂ 0 0) φ).trans hP0
  have h0_ae : ({(0 : EuclideanSpace ℝ (Fin n))} : Set _)ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
  calc ‖∫ x, φ x * (f x : ℂ)‖
      ≤ ∫ x, ‖φ x * (f x : ℂ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (2 * M * P) * w x := by
        refine integral_mono_ae
          (integrable_schwartz_mul_homog hk_pos hk_lt hf_cont hf_hom φ).norm
          (hw_int.const_mul _) ?_
        filter_upwards [h0_ae] with x hx0
        have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        by_cases hx1 : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
        · have hx1c : x ∉ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ :=
            fun hc ↦ hc hx1
          have hw_eq : w x = ‖x‖ ^ (-k) := by
            simp [w, Set.indicator_of_mem hx1, Set.indicator_of_notMem hx1c]
          rw [hw_eq]
          have hφ0 : ‖φ x‖ ≤ 2 * P :=
            ((SchwartzMap.norm_le_seminorm ℂ φ x).trans hP0).trans (by linarith)
          calc ‖φ x‖ * |f x| ≤ (2 * P) * (M * ‖x‖ ^ (-k)) :=
                mul_le_mul hφ0 (hM_bd x hx0) (abs_nonneg _)
                  ((norm_nonneg (φ x)).trans hφ0)
            _ = 2 * M * P * ‖x‖ ^ (-k) := by ring
        · have hw_eq : w x = ‖x‖ ^ (-(n : ℝ) - 1 - k) := by
            simp [w, Set.indicator_of_notMem hx1, Set.indicator_of_mem (Set.mem_compl hx1)]
          rw [hw_eq]
          have hφn : ‖φ x‖ ≤ 2 * P * ‖x‖ ^ (-(n : ℝ) - 1) := by
            rw [show -(n : ℝ) - 1 = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_neg hx_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
              le_div_iff₀ (pow_pos hx_pos (n + 1)), mul_comm]
            exact ((SchwartzMap.norm_pow_mul_le_seminorm ℂ φ (n + 1) x).trans hPn).trans
              (by linarith)
          calc ‖φ x‖ * |f x| ≤ (2 * P * ‖x‖ ^ (-(n : ℝ) - 1)) * (M * ‖x‖ ^ (-k)) :=
                mul_le_mul hφn (hM_bd x hx0) (abs_nonneg _) (by positivity)
            _ = 2 * M * P * (‖x‖ ^ (-(n : ℝ) - 1) * ‖x‖ ^ (-k)) := by ring
            _ = 2 * M * P * ‖x‖ ^ (-(n : ℝ) - 1 - k) := by
                rw [← Real.rpow_add hx_pos, show -(n : ℝ) - 1 + -k = -(n : ℝ) - 1 - k by ring]
    _ = (2 * M * ∫ x, w x) * P := by rw [integral_const_mul]; ring

/-- Bundled tempered distribution $T_f \in \mathcal{S}'(\mathbb{R}^n)$ given by integration against
a function $f : \mathbb{R}^n \to \mathbb{R}$ continuous on $\mathbb{R}^n \setminus \{0\}$ and
positively homogeneous of degree $-k$ ($0 < k < n$). -/
def homogTemperedDist {n : ℕ} {k : ℝ} (hk_pos : 0 < k) (hk_lt : k < (n : ℝ))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf_cont : ContinuousOn f {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hf_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, f (t • x) = t ^ (-k) * f x) :
    𝓢'(EuclideanSpace ℝ (Fin n), ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) ℂ
    (SchwartzMap.mkCLMtoNormedSpace (σ := RingHom.id ℂ) (fun φ ↦ ∫ x, φ x * (f x : ℂ))
      (by
        intro φ ψ
        simp_rw [add_apply, add_mul]
        exact integral_add (integrable_schwartz_mul_homog hk_pos hk_lt hf_cont hf_hom φ)
          (integrable_schwartz_mul_homog hk_pos hk_lt hf_cont hf_hom ψ))
      (by
        intro c φ
        simp_rw [smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
        exact integral_const_mul c _)
      (by exact exists_homog_schwartz_bound hk_pos hk_lt hf_cont hf_hom))

/-- Definitional evaluation of `homogTemperedDist` as a Lebesgue integral. -/
theorem homogTemperedDist_def {n : ℕ} {k : ℝ} (hk_pos : 0 < k) (hk_lt : k < (n : ℝ))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf_cont : ContinuousOn f {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hf_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, f (t • x) = t ^ (-k) * f x)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    homogTemperedDist hk_pos hk_lt f hf_cont hf_hom φ =
      ∫ x : EuclideanSpace ℝ (Fin n), φ x * (f x : ℂ) := by rfl

@[simp, grind =]
theorem homogTemperedDist_apply {n : ℕ} {k : ℝ} (hk_pos : 0 < k) (hk_lt : k < (n : ℝ))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf_cont : ContinuousOn f {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hf_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, f (t • x) = t ^ (-k) * f x)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    homogTemperedDist hk_pos hk_lt f hf_cont hf_hom φ =
      ∫ x : EuclideanSpace ℝ (Fin n), φ x * (f x : ℂ) := by rfl

/-- If $f$ is even on $\mathbb{R}^n$, then its associated homogeneous tempered distribution is
even. -/
theorem isEvenDist_homogTemperedDist {n : ℕ} {k : ℝ} (hk_pos : 0 < k) (hk_lt : k < (n : ℝ))
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : ContinuousOn f {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hf_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, f (t • x) = t ^ (-k) * f x)
    (hf_even : ∀ x, f (-x) = f x) :
    IsEvenDist (homogTemperedDist hk_pos hk_lt f hf_cont hf_hom) := by
  intro φ
  rw [homogTemperedDist_apply, homogTemperedDist_apply]
  have hchg := integral_neg_eq_self
    (fun x : EuclideanSpace ℝ (Fin n) ↦ φ x * (f x : ℂ)) volume
  simpa [schwartzNegCLM_apply, hf_even] using hchg

/-- The real-valued smooth homogeneous angular Fourier transform $\widehat{f}(\xi)$ on
$\mathbb{R}^n$, defined as the real part of the principal Fourier symbol
`MeasureTheory.homogPrincipalSymbol` of $x \mapsto (f(x) : \mathbb{C})$. -/
def homogFourier {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (MeasureTheory.homogPrincipalSymbol (fun x ↦ (f x : ℂ)) ξ).re

/-- Definitional unfolding of `homogFourier`. -/
theorem homogFourier_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    homogFourier f ξ = (MeasureTheory.homogPrincipalSymbol (fun x ↦ (f x : ℂ)) ξ).re := by rfl

@[simp, grind =]
theorem homogFourier_zero_arg {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    homogFourier f 0 = 0 := by
  simp [homogFourier_def]

@[simp, grind =]
theorem homogFourier_zero_fun {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    homogFourier (0 : EuclideanSpace ℝ (Fin n) → ℝ) ξ = 0 := by
  have h0 : (fun x : EuclideanSpace ℝ (Fin n) ↦ (((0 : EuclideanSpace ℝ (Fin n) → ℝ) x : ℝ) : ℂ)) =
      (0 : EuclideanSpace ℝ (Fin n) → ℂ) := by ext x; simp
  rw [homogFourier_def, h0, MeasureTheory.homogPrincipalSymbol_zero_fun, Complex.zero_re]

private lemma contDiffOn_complex_ofReal_comp {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f {(0 : EuclideanSpace ℝ (Fin n))}ᶜ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦ (f x : ℂ))
      {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn hf

/-- Complexifying a positively $\alpha$-homogeneous real-valued function preserves positive
$\alpha$-homogeneity with respect to real scalar multiplication. -/
theorem homog_complex_ofReal_comp {n : ℕ} {α : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, f (t • x) = t ^ α * f x) :
    ∀ t : ℝ, 0 < t → ∀ x ≠ (0 : EuclideanSpace ℝ (Fin n)),
      (f (t • x) : ℂ) = (t ^ α) • (f x : ℂ) := fun t ht x hx ↦ by
  rw [hf_hom t ht x hx, Complex.real_smul, Complex.ofReal_mul]

/-- Smooth compactly supported radial cutoff approximation to `homogFourier f ξ` ($\xi \neq 0$)
for smooth $\alpha$-homogeneous $f$ ($\alpha > -n$). -/
theorem tendsto_homogFourier_cutoff {n : ℕ} [NeZero n] {α : ℝ} (hα : -(n : ℝ) < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_smooth : ContDiffOn ℝ (⊤ : ℕ∞) f {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hf_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, f (t • x) = t ^ α * f x)
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hζ_supp : HasCompactSupport ζ) (hζ_smooth : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζ_one : ζ =ᶠ[𝓝 0] 1) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    Tendsto (fun R : ℝ ↦
      (∫ x : EuclideanSpace ℝ (Fin n),
        Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • (ζ (R⁻¹ • x) • (f x : ℂ))).re)
      atTop (𝓝 (homogFourier f ξ)) :=
  (Complex.continuous_re.tendsto _).comp
    (MeasureTheory.tendsto_fourier_cutoff_inv_smul_homogPrincipalSymbol hα
      (contDiffOn_complex_ofReal_comp hf_smooth) (homog_complex_ofReal_comp hf_hom)
      hζ_supp hζ_smooth hζ_one hξ)

/-- Scalar linearity of `homogFourier`: $\widehat{c f} = c \widehat{f}$ for smooth
$\alpha$-homogeneous $f$ ($\alpha > -n$). -/
theorem homogFourier_const_mul {n : ℕ} [NeZero n] {α : ℝ} (hα : -(n : ℝ) < α)
    (c : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_smooth : ContDiffOn ℝ (⊤ : ℕ∞) f {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hf_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, f (t • x) = t ^ α * f x)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    homogFourier (fun x ↦ c * f x) ξ = c * homogFourier f ξ := by
  let L : ℂ →L[ℂ] ℂ := ContinuousLinearMap.lsmul ℂ ℂ (c : ℂ)
  have hL := L.map_homogPrincipalSymbol hα (contDiffOn_complex_ofReal_comp hf_smooth)
    (homog_complex_ofReal_comp hf_hom) ξ
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ ((c * f x : ℝ) : ℂ)) =
      fun x ↦ L (f x : ℂ) := by ext x; simp [L]
  rw [homogFourier_def, heq, ← hL, homogFourier_def]
  simp [L]

/-- Negation linearity of `homogFourier`. -/
theorem homogFourier_neg {n : ℕ} [NeZero n] {α : ℝ} (hα : -(n : ℝ) < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_smooth : ContDiffOn ℝ (⊤ : ℕ∞) f {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hf_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, f (t • x) = t ^ α * f x)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    homogFourier (fun x ↦ -f x) ξ = -homogFourier f ξ := by
  simpa using homogFourier_const_mul hα (-1) hf_smooth hf_hom ξ

/-- Additivity of `homogFourier` on smooth $\alpha$-homogeneous functions ($\alpha > -n$). -/
theorem homogFourier_add {n : ℕ} [NeZero n] {α : ℝ} (hα : -(n : ℝ) < α)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_smooth : ContDiffOn ℝ (⊤ : ℕ∞) f {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hf_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, f (t • x) = t ^ α * f x)
    (hg_smooth : ContDiffOn ℝ (⊤ : ℕ∞) g {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hg_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, g (t • x) = t ^ α * g x)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    homogFourier (fun x ↦ f x + g x) ξ = homogFourier f ξ + homogFourier g ξ := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · have hlim_f := tendsto_homogFourier_cutoff hα hf_smooth hf_hom
      (stdBump n).hasCompactSupport (stdBump n).contDiff (stdBump n).eventuallyEq_one hξ
    have hlim_g := tendsto_homogFourier_cutoff hα hg_smooth hg_hom
      (stdBump n).hasCompactSupport (stdBump n).contDiff (stdBump n).eventuallyEq_one hξ
    have hlim_fg := tendsto_homogFourier_cutoff hα (hf_smooth.add hg_smooth)
      (fun t ht x hx ↦ by rw [hf_hom t ht x hx, hg_hom t ht x hx]; ring)
      (stdBump n).hasCompactSupport (stdBump n).contDiff (stdBump n).eventuallyEq_one hξ
    refine tendsto_nhds_unique hlim_fg ((hlim_f.add hlim_g).congr' ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hsupp : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) ↦ stdBump n (R⁻¹ • x)) :=
      (stdBump n).hasCompactSupport.comp_homeomorph
        (Homeomorph.smul (Units.mk0 R⁻¹ (inv_ne_zero hR.ne')))
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ stdBump n (R⁻¹ • x)) :=
      (stdBump n).continuous.comp (continuous_id.const_smul R⁻¹)
    have hint_f : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • (stdBump n (R⁻¹ • x) • (f x : ℂ))) := by
      have h1 := MeasureTheory.integrable_cutoff_smul_homog hα
        (contDiffOn_complex_ofReal_comp hf_smooth).continuousOn
        (homog_complex_ofReal_comp hf_hom) hsupp hcont
      refine h1.norm.mono' (((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
          Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ))).aestronglyMeasurable).smul
          h1.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
      rw [norm_smul, show -Complex.I * (⟪x, ξ⟫_ℝ : ℂ) = ((-⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hint_g : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • (stdBump n (R⁻¹ • x) • (g x : ℂ))) := by
      have h1 := MeasureTheory.integrable_cutoff_smul_homog hα
        (contDiffOn_complex_ofReal_comp hg_smooth).continuousOn
        (homog_complex_ofReal_comp hg_hom) hsupp hcont
      refine h1.norm.mono' (((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
          Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ))).aestronglyMeasurable).smul
          h1.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
      rw [norm_smul, show -Complex.I * (⟪x, ξ⟫_ℝ : ℂ) = ((-⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [← Complex.add_re, ← integral_add hint_f hint_g]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    push_cast
    rw [smul_add, smul_add]

/-- Subtractivity of `homogFourier` on smooth $\alpha$-homogeneous functions ($\alpha > -n$). -/
theorem homogFourier_sub {n : ℕ} [NeZero n] {α : ℝ} (hα : -(n : ℝ) < α)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_smooth : ContDiffOn ℝ (⊤ : ℕ∞) f {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hf_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, f (t • x) = t ^ α * f x)
    (hg_smooth : ContDiffOn ℝ (⊤ : ℕ∞) g {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hg_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, g (t • x) = t ^ α * g x)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    homogFourier (fun x ↦ f x - g x) ξ = homogFourier f ξ - homogFourier g ξ := by
  rw [show (fun x ↦ f x - g x) = fun x ↦ f x + (-g x) by ext x; ring,
    homogFourier_add hα hf_smooth hf_hom hg_smooth.neg
      (fun t ht x hx ↦ by rw [hg_hom t ht x hx]; ring),
    homogFourier_neg hα hg_smooth hg_hom, sub_eq_add_neg]

/-- Smoothness of `homogFourier f` on $\mathbb{R}^n \setminus \{0\}$ for smooth
$\alpha$-homogeneous $f$ ($\alpha > -n$). -/
theorem contDiffOn_homogFourier {n : ℕ} [NeZero n] {α : ℝ} (hα : -(n : ℝ) < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_smooth : ContDiffOn ℝ (⊤ : ℕ∞) f {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hf_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, f (t • x) = t ^ α * f x) :
    ContDiffOn ℝ (⊤ : ℕ∞) (homogFourier f) {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
  Complex.reCLM.contDiff.comp_contDiffOn
    (MeasureTheory.contDiffOn_homogPrincipalSymbol hα
      (contDiffOn_complex_ofReal_comp hf_smooth) (homog_complex_ofReal_comp hf_hom))

/-- Positive homogeneity of `homogFourier f`: if $f$ has degree $-k$ ($k < n$), then
$\widehat{f}$ has degree $-n + k$ on $\mathbb{R}^n \setminus \{0\}$. -/
theorem homogFourier_smul_pos {n : ℕ} [NeZero n] {k : ℝ} (hk_lt : k < (n : ℝ))
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_smooth : ContDiffOn ℝ (⊤ : ℕ∞) f {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hf_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, f (t • x) = t ^ (-k) * f x)
    {t : ℝ} (ht : 0 < t) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    homogFourier f (t • ξ) = t ^ (-(n : ℝ) + k) * homogFourier f ξ := by
  have hα : -(n : ℝ) < -k := by linarith
  rw [homogFourier_def, MeasureTheory.homogPrincipalSymbol_smul hα
      (contDiffOn_complex_ofReal_comp hf_smooth) (homog_complex_ofReal_comp hf_hom) ht hξ,
    show -(n : ℝ) - -k = -(n : ℝ) + k by ring, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← homogFourier_def]

/-- Norm of `stdBump n` depends only on `‖x‖`, so `stdBump n (-x) = stdBump n x`. -/
private lemma stdBump_neg (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    stdBump n (-x) = stdBump n x := by
  rw [ContDiffBump.apply, ContDiffBump.apply, sub_zero, sub_zero, smul_neg,
    ContDiffBumpBase.symmetric]

/-- Cut-off Fourier integral of an even real function with an even cutoff has zero imaginary part
and is an even function of $\xi$. -/
private lemma cutoff_fourier_im_eq_zero_and_even {n : ℕ} [NeZero n] {α : ℝ} (hα : -(n : ℝ) < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : ContinuousOn f {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hf_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, f (t • x) = t ^ α * f x)
    (hf_even : ∀ x, f (-x) = f x)
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hζ_supp : HasCompactSupport ζ) (hζ_cont : Continuous ζ) (hζ_even : ∀ x, ζ (-x) = ζ x)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    (∫ x : EuclideanSpace ℝ (Fin n),
      Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • (ζ x • (f x : ℂ))).im = 0 ∧
    (∫ x : EuclideanSpace ℝ (Fin n),
      Complex.exp (-Complex.I * (⟪x, -ξ⟫_ℝ : ℂ)) • (ζ x • (f x : ℂ))) =
    (∫ x : EuclideanSpace ℝ (Fin n),
      Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • (ζ x • (f x : ℂ))) := by
  have hint_w : ∀ η : EuclideanSpace ℝ (Fin n), Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (-Complex.I * (⟪x, η⟫_ℝ : ℂ)) • (ζ x • (f x : ℂ))) := fun η ↦ by
    have h1 := MeasureTheory.integrable_cutoff_smul_homog hα
      (Φ := fun x ↦ (f x : ℂ)) (Complex.continuous_ofReal.comp_continuousOn hf_cont)
      (homog_complex_ofReal_comp hf_hom) hζ_supp hζ_cont
    refine h1.norm.mono' (((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
        Complex.exp (-Complex.I * (⟪x, η⟫_ℝ : ℂ))).aestronglyMeasurable).smul
        h1.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
    rw [norm_smul, show -Complex.I * (⟪x, η⟫_ℝ : ℂ) = ((-⟪x, η⟫_ℝ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  have heven_int : (∫ x : EuclideanSpace ℝ (Fin n),
      Complex.exp (-Complex.I * (⟪x, -ξ⟫_ℝ : ℂ)) • (ζ x • (f x : ℂ))) =
    (∫ x : EuclideanSpace ℝ (Fin n),
      Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • (ζ x • (f x : ℂ))) := by
    rw [← integral_neg_eq_self _ volume]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [inner_neg_left, inner_neg_right, neg_neg, hζ_even x, hf_even x]
  refine ⟨?_, heven_int⟩
  have him : (∫ x : EuclideanSpace ℝ (Fin n),
      Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • (ζ x • (f x : ℂ))).im =
      ∫ x : EuclideanSpace ℝ (Fin n),
        (Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • (ζ x • (f x : ℂ))).im := by
    simpa using (Complex.imCLM.integral_comp_comm (hint_w ξ)).symm
  have hneg := integral_neg_eq_self
    (fun x : EuclideanSpace ℝ (Fin n) ↦
      (Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • (ζ x • (f x : ℂ))).im) volume
  have hodd : ∀ x : EuclideanSpace ℝ (Fin n),
      (Complex.exp (-Complex.I * (⟪-x, ξ⟫_ℝ : ℂ)) • (ζ (-x) • (f (-x) : ℂ))).im =
        -(Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • (ζ x • (f x : ℂ))).im := fun x ↦ by
    rw [hζ_even x, hf_even x, inner_neg_left]
    simp only [Complex.real_smul, smul_eq_mul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero]
    have h1 : -Complex.I * ((-⟪x, ξ⟫_ℝ : ℝ) : ℂ) = ((⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : -Complex.I * (⟪x, ξ⟫_ℝ : ℂ) = ((-⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, h2, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    ring
  simp_rw [hodd, integral_neg] at hneg
  linarith

/-- For a smooth even $\alpha$-homogeneous real function $f$ ($\alpha > -n$), the principal Fourier
symbol is purely real and equals `(homogFourier f ξ : ℂ)`. -/
theorem homogPrincipalSymbol_of_even {n : ℕ} [NeZero n] {α : ℝ} (hα : -(n : ℝ) < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_smooth : ContDiffOn ℝ (⊤ : ℕ∞) f {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hf_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, f (t • x) = t ^ α * f x)
    (hf_even : ∀ x, f (-x) = f x) (ξ : EuclideanSpace ℝ (Fin n)) :
    MeasureTheory.homogPrincipalSymbol (fun x ↦ (f x : ℂ)) ξ = (homogFourier f ξ : ℂ) := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · apply Complex.ext
    · rfl
    · simp only [Complex.ofReal_im]
      have hlim := (Complex.continuous_im.tendsto _).comp
        (MeasureTheory.tendsto_fourier_cutoff_inv_smul_homogPrincipalSymbol hα
          (contDiffOn_complex_ofReal_comp hf_smooth) (homog_complex_ofReal_comp hf_hom)
          (stdBump n).hasCompactSupport (stdBump n).contDiff (stdBump n).eventuallyEq_one hξ)
      refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      dsimp only [Function.comp_apply]
      symm
      exact (cutoff_fourier_im_eq_zero_and_even hα hf_smooth.continuousOn hf_hom hf_even
        (ζ := fun x ↦ stdBump n (R⁻¹ • x))
        ((stdBump n).hasCompactSupport.comp_homeomorph
          (Homeomorph.smul (Units.mk0 R⁻¹ (inv_ne_zero hR.ne'))))
        ((stdBump n).continuous.comp (continuous_id.const_smul R⁻¹))
        (fun x ↦ by rw [smul_neg, stdBump_neg]) ξ).1

/-- If $f$ is smooth on $\mathbb{R}^n \setminus \{0\}$, $\alpha$-homogeneous ($\alpha > -n$), and
even, then `homogFourier f` is also even. -/
theorem homogFourier_neg_arg_of_even {n : ℕ} [NeZero n] {α : ℝ} (hα : -(n : ℝ) < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_smooth : ContDiffOn ℝ (⊤ : ℕ∞) f {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hf_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, f (t • x) = t ^ α * f x)
    (hf_even : ∀ x, f (-x) = f x) (ξ : EuclideanSpace ℝ (Fin n)) :
    homogFourier f (-ξ) = homogFourier f ξ := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · have hlim1 := tendsto_homogFourier_cutoff hα hf_smooth hf_hom
      (stdBump n).hasCompactSupport (stdBump n).contDiff (stdBump n).eventuallyEq_one
      (neg_ne_zero.mpr hξ)
    have hlim2 := tendsto_homogFourier_cutoff hα hf_smooth hf_hom
      (stdBump n).hasCompactSupport (stdBump n).contDiff (stdBump n).eventuallyEq_one hξ
    refine tendsto_nhds_unique hlim1 (hlim2.congr' ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact congrArg Complex.re
      (cutoff_fourier_im_eq_zero_and_even hα hf_smooth.continuousOn hf_hom hf_even
        (ζ := fun x ↦ stdBump n (R⁻¹ • x))
        ((stdBump n).hasCompactSupport.comp_homeomorph
          (Homeomorph.smul (Units.mk0 R⁻¹ (inv_ne_zero hR.ne'))))
        ((stdBump n).continuous.comp (continuous_id.const_smul R⁻¹))
        (fun x ↦ by rw [smul_neg, stdBump_neg]) ξ).2.symm

end Papers.arxiv_2404_15188

end
