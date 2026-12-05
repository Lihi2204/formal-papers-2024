module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Assèkè Y. Tissinam, Abudulaï Issa, Yaogan
   Mensah, "Weighted Gelfand pairs, weighted spherical Fourier transform and multipliers",
   arXiv:2406.03613, https://arxiv.org/abs/2406.03613. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03613.WeightedGelfandPair

import TauCeti.MeasureTheory.Integral.PeakFunction

/-!
# Weighted Spherical Functions and Weighted Spherical Fourier Transform

This module formalizes Section 3.2 of *Weighted Gelfand pairs, weighted spherical Fourier transform
and multipliers* (`arXiv:2406.03613`): the character functional $\chi_{\varphi,\omega}$,
$\omega$-spherical functions $S_\omega(G, K)$ and bounded $\omega$-spherical functions
$S^b_\omega(G, K)$, the integral functional-equation characterization, the
eigenfunction characterization (`\label{numero 1}`/`\label{numero 2}`, together with the missing
normalization hypothesis $\omega(e) = 1$ and explicit counterexamples on `(Multiplicative ℝ, ⊥)`),
representation of non-zero characters of $\mathcal{L}^1_\omega(K \setminus G / K)$, the weighted
spherical Fourier transform $\mathcal{F}^\omega$, its multiplicativity, and its
injectivity / equivalence with semisimplicity of $\mathcal{L}^1_\omega(K \setminus G / K)$.

## Main declarations

* `Papers.arxiv_2406_03613.weightedCharacterFunctional`,
  `Papers.arxiv_2406_03613.IsWeightedSpherical`,
  `Papers.arxiv_2406_03613.IsBoundedWeightedSpherical`,
  `Papers.arxiv_2406_03613.BoundedWeightedSpherical`: the character functional
  $\chi_{\varphi,\omega}$, $\omega$-spherical functions $S_\omega(G, K)$, and bounded
  $\omega$-spherical functions $S^b_\omega(G, K)$.
* `Papers.arxiv_2406_03613.isWeightedSpherical_iff_integral_mul`: Theorem `\label{sphe}`,
  $\int_K \mathcal{M}_\omega\varphi(xky)\,dk =
  \mathcal{M}_\omega\varphi(x)\mathcal{M}_\omega\varphi(y)$.
* `Papers.arxiv_2406_03613.isWeightedSpherical_iff_apply_one_eq_inv_and_weightedConvFun`,
  `Papers.arxiv_2406_03613.isWeightedSpherical_iff_apply_one_and_weightedConvFun`,
  `Papers.arxiv_2406_03613.exists_counterexample_spherical_apply_one_without_weight_one`,
  `Papers.arxiv_2406_03613.exists_counterexample_conv_eigenfunction_without_weight_one`:
  general and $\omega(e)=1$-repaired eigenfunction characterizations plus counterexamples showing
  the necessity of $\omega(e)=1$.
* `Papers.arxiv_2406_03613.exists_boundedWeightedSpherical_of_character`: every nonzero character
  of $\mathcal{L}^1_\omega(K \setminus G / K)$ arises from some $\varphi \in S^b_\omega(G, K)$.
* `Papers.arxiv_2406_03613.weightedSphericalFourier`,
  `Papers.arxiv_2406_03613.weightedSphericalFourier_mul`,
  `Papers.arxiv_2406_03613.weightedSphericalFourier_injective`,
  `Papers.arxiv_2406_03613.nonUnitalJacobson_weightedBiInvariantL1_eq_bot`,
  `Papers.arxiv_2406_03613.weightedSphericalFourier_injective_iff_semisimple`: weighted
  spherical Fourier transform $\mathcal{F}^\omega$, multiplicativity, and
  injectivity / semisimplicity.

## Source correspondence

* `main.tex`: Section 3.2 (Definition of $\omega$-spherical
  function, unlabelled eigenfunction theorem, character theorem, Definition of
  $\mathcal{F}^\omega$, and `\label{injective}`).

## Formalization Notes

* `main.tex`, lines 473–479: the theorem omits $\omega(e) = 1$, which line 482 of its proof
  explicitly uses. On `(Multiplicative ℝ, ⊥, ω ≡ 2)`, $\varphi \equiv 1/2$ is $\omega$-spherical
  with $\varphi(e) = 1/2 \neq 1$, and $\psi \equiv 1$ satisfies $\psi(e) = 1$ and
  $f \ast_\omega \psi = (2 \int f)\psi$ without being $\omega$-spherical. Both the unnormalized
  general characterization ($\varphi(e) = \omega(e)^{-1}$) and the repaired theorem assuming
  `ω 1 = 1` are proved here.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory MeasureTheory.Measure Set TauCeti Topology
open scoped CompactlySupported ENNReal NNReal Pointwise

namespace Papers.arxiv_2406_03613

/-! ### 1. Character Functional and `ω`-Spherical Functions (`S_ω(G, K)`, `S^b_ω(G, K)`) -/

section WeightedSphericalDef

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- The linear functional `χ_{φ,ω}(f) = ∫ x, 𝓜_ω f x * 𝓜_ω φ x⁻¹ ∂μ` on `C_c(G, ℂ)`. -/
def weightedCharacterFunctional (μ : Measure G) (ω : Weight G) (φ : G → ℂ)
    (f : C_c(G, ℂ)) : ℂ :=
  ∫ x, mulWeight ω f x * mulWeight ω φ x⁻¹ ∂μ

lemma weightedCharacterFunctional_def (μ : Measure G) (ω : Weight G) (φ : G → ℂ)
    (f : C_c(G, ℂ)) :
    weightedCharacterFunctional μ ω φ f =
      ∫ x, mulWeight ω f x * mulWeight ω φ x⁻¹ ∂μ := rfl

@[simp, grind =]
lemma weightedCharacterFunctional_apply (μ : Measure G) (ω : Weight G) (φ : G → ℂ)
    (f : C_c(G, ℂ)) :
    weightedCharacterFunctional μ ω φ f =
      ∫ x, ((ω x : ℂ) * f x) * ((ω x⁻¹ : ℂ) * φ x⁻¹) ∂μ := by
  simp [weightedCharacterFunctional_def, mulWeight_apply, Complex.real_smul]

lemma integrable_mulWeight_mul_mulWeight_inv [ContinuousInv G] [OpensMeasurableSpace G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (ω : Weight G) {φ : G → ℂ} (hφ : Continuous φ) (f : C_c(G, ℂ)) :
    Integrable (fun x => mulWeight ω f x * mulWeight ω φ x⁻¹) μ :=
  ((continuous_mulWeight f.continuous).mul
    ((continuous_mulWeight hφ).comp continuous_inv)).integrable_of_hasCompactSupport
    (hasCompactSupport_mulWeight f.hasCompactSupport).mul_right

lemma weightedCharacterFunctional_zero (μ : Measure G) (ω : Weight G) (φ : G → ℂ) :
    weightedCharacterFunctional μ ω φ 0 = 0 := by
  rw [weightedCharacterFunctional_def]; simp

lemma weightedCharacterFunctional_add [ContinuousInv G] [OpensMeasurableSpace G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (ω : Weight G) {φ : G → ℂ} (hφ : Continuous φ) (f g : C_c(G, ℂ)) :
    weightedCharacterFunctional μ ω φ (f + g) =
      weightedCharacterFunctional μ ω φ f + weightedCharacterFunctional μ ω φ g := by
  rw [weightedCharacterFunctional_def, weightedCharacterFunctional_def,
    weightedCharacterFunctional_def]
  have hpt : (fun x => mulWeight ω (⇑(f + g)) x * mulWeight ω φ x⁻¹) =
      fun x => mulWeight ω f x * mulWeight ω φ x⁻¹ +
        mulWeight ω g x * mulWeight ω φ x⁻¹ := by
    ext x
    simp [mulWeight_apply, Complex.real_smul]
    ring
  rw [hpt]
  exact integral_add (integrable_mulWeight_mul_mulWeight_inv μ ω hφ f)
    (integrable_mulWeight_mul_mulWeight_inv μ ω hφ g)

lemma weightedCharacterFunctional_smul (μ : Measure G) (ω : Weight G) (φ : G → ℂ)
    (c : ℂ) (f : C_c(G, ℂ)) :
    weightedCharacterFunctional μ ω φ (c • f) =
      c * weightedCharacterFunctional μ ω φ f := by
  rw [weightedCharacterFunctional_def, weightedCharacterFunctional_def]
  have hpt : (fun x => mulWeight ω (⇑(c • f)) x * mulWeight ω φ x⁻¹) =
      fun x => c * (mulWeight ω f x * mulWeight ω φ x⁻¹) := by
    ext x
    simp [mulWeight_apply, Complex.real_smul]
    ring
  rw [hpt, integral_const_mul]

section IsWeightedSphericalSec

variable [IsTopologicalGroup G] [OpensMeasurableSpace G]

/-- **Definition (Weighted spherical function)**: a nonzero continuous `K`-bi-invariant function
`φ : G → ℂ` is an *`ω`-spherical function* (`φ ∈ S_ω(G, K)`) if `χ_{φ,ω}` is multiplicative on
`C_c(K \ G / K)` under `weightedConvCc μ ω`. -/
def IsWeightedSpherical (K : Subgroup G) (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (ω : Weight G) (φ : G → ℂ) : Prop :=
  φ ≠ 0 ∧ Continuous φ ∧ TauCeti.IsBiInvariant K φ ∧
    ∀ f g : C_c(G, ℂ), TauCeti.IsBiInvariant K f → TauCeti.IsBiInvariant K g →
      weightedCharacterFunctional μ ω φ (weightedConvCc μ ω f g) =
        weightedCharacterFunctional μ ω φ f * weightedCharacterFunctional μ ω φ g

lemma isWeightedSpherical_def (K : Subgroup G) (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (ω : Weight G) (φ : G → ℂ) :
    IsWeightedSpherical K μ ω φ = (φ ≠ 0 ∧ Continuous φ ∧ TauCeti.IsBiInvariant K φ ∧
      ∀ f g : C_c(G, ℂ), TauCeti.IsBiInvariant K f → TauCeti.IsBiInvariant K g →
        weightedCharacterFunctional μ ω φ (weightedConvCc μ ω f g) =
          weightedCharacterFunctional μ ω φ f * weightedCharacterFunctional μ ω φ g) :=
  rfl

@[simp, grind =]
theorem isWeightedSpherical_iff (K : Subgroup G) (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (ω : Weight G) {φ : G → ℂ} :
    IsWeightedSpherical K μ ω φ ↔ φ ≠ 0 ∧ Continuous φ ∧ TauCeti.IsBiInvariant K φ ∧
      ∀ f g : C_c(G, ℂ), TauCeti.IsBiInvariant K f → TauCeti.IsBiInvariant K g →
        weightedCharacterFunctional μ ω φ (weightedConvCc μ ω f g) =
          weightedCharacterFunctional μ ω φ f * weightedCharacterFunctional μ ω φ g :=
  Iff.rfl

theorem IsWeightedSpherical.ne_zero {K : Subgroup G} {μ : Measure G}
    [IsFiniteMeasureOnCompacts μ] {ω : Weight G} {φ : G → ℂ}
    (hφ : IsWeightedSpherical K μ ω φ) : φ ≠ 0 := hφ.1

theorem IsWeightedSpherical.continuous {K : Subgroup G} {μ : Measure G}
    [IsFiniteMeasureOnCompacts μ] {ω : Weight G} {φ : G → ℂ}
    (hφ : IsWeightedSpherical K μ ω φ) : Continuous φ := hφ.2.1

theorem IsWeightedSpherical.isBiInvariant {K : Subgroup G} {μ : Measure G}
    [IsFiniteMeasureOnCompacts μ] {ω : Weight G} {φ : G → ℂ}
    (hφ : IsWeightedSpherical K μ ω φ) : TauCeti.IsBiInvariant K φ := hφ.2.2.1

theorem IsWeightedSpherical.map_weightedConvCc {K : Subgroup G} {μ : Measure G}
    [IsFiniteMeasureOnCompacts μ] {ω : Weight G} {φ : G → ℂ}
    (hφ : IsWeightedSpherical K μ ω φ) {f g : C_c(G, ℂ)}
    (hf : TauCeti.IsBiInvariant K f) (hg : TauCeti.IsBiInvariant K g) :
    weightedCharacterFunctional μ ω φ (weightedConvCc μ ω f g) =
      weightedCharacterFunctional μ ω φ f * weightedCharacterFunctional μ ω φ g :=
  hφ.2.2.2 f g hf hg

/-- **Bounded `ω`-spherical function predicate (`S^b_ω(G, K)`)**: `φ` is `ω`-spherical and
`𝓜_ω φ` is bounded on `G`. -/
def IsBoundedWeightedSpherical (K : Subgroup G) (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (ω : Weight G) (φ : G → ℂ) : Prop :=
  IsWeightedSpherical K μ ω φ ∧ ∃ C : ℝ, ∀ x : G, ‖mulWeight ω φ x‖ ≤ C

lemma isBoundedWeightedSpherical_def (K : Subgroup G) (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] (ω : Weight G) (φ : G → ℂ) :
    IsBoundedWeightedSpherical K μ ω φ =
      (IsWeightedSpherical K μ ω φ ∧ ∃ C : ℝ, ∀ x : G, ‖mulWeight ω φ x‖ ≤ C) :=
  rfl

@[simp, grind =]
theorem isBoundedWeightedSpherical_iff (K : Subgroup G) (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] (ω : Weight G) {φ : G → ℂ} :
    IsBoundedWeightedSpherical K μ ω φ ↔
      IsWeightedSpherical K μ ω φ ∧ ∃ C : ℝ, ∀ x : G, ‖mulWeight ω φ x‖ ≤ C :=
  Iff.rfl

theorem isBoundedWeightedSpherical_iff_isBounded_range (K : Subgroup G) (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] (ω : Weight G) {φ : G → ℂ} :
    IsBoundedWeightedSpherical K μ ω φ ↔
      IsWeightedSpherical K μ ω φ ∧ Bornology.IsBounded (Set.range (mulWeight ω φ)) := by
  rw [isBoundedWeightedSpherical_iff]
  constructor
  · rintro ⟨h, C, hC⟩
    refine ⟨h, (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mpr ⟨C, ?_⟩⟩
    rintro _ ⟨x, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hC x
  · rintro ⟨h, hb⟩
    obtain ⟨C, hC⟩ := hb.exists_norm_le
    exact ⟨h, C, fun x => hC _ ⟨x, rfl⟩⟩

end IsWeightedSphericalSec

end WeightedSphericalDef

/-- Bundled element of `S^b_ω(G, K)`: a bounded continuous `ω`-spherical function on `(G, K, ω)`. -/
@[ext]
structure BoundedWeightedSpherical {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [OpensMeasurableSpace G]
    (K : Subgroup G) (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (ω : Weight G) where
  /-- Underlying complex-valued function on `G`. -/
  toFun : G → ℂ
  /-- Proof that `toFun` is a bounded `ω`-spherical function. -/
  isBoundedWeightedSpherical' : IsBoundedWeightedSpherical K μ ω toFun

namespace BoundedWeightedSpherical

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [OpensMeasurableSpace G]
  {K : Subgroup G} {μ : Measure G} [IsFiniteMeasureOnCompacts μ] {ω : Weight G}

instance : FunLike (BoundedWeightedSpherical K μ ω) G ℂ where
  coe φ := φ.toFun
  coe_injective φ₁ φ₂ h := by cases φ₁; cases φ₂; congr

lemma coe_mk (φ : G → ℂ) (hφ : IsBoundedWeightedSpherical K μ ω φ) :
    ((⟨φ, hφ⟩ : BoundedWeightedSpherical K μ ω) : G → ℂ) = φ := rfl

lemma isBoundedWeightedSpherical (φ : BoundedWeightedSpherical K μ ω) :
    IsBoundedWeightedSpherical K μ ω φ := φ.isBoundedWeightedSpherical'

lemma isWeightedSpherical (φ : BoundedWeightedSpherical K μ ω) :
    IsWeightedSpherical K μ ω φ := φ.isBoundedWeightedSpherical'.1

lemma ne_zero (φ : BoundedWeightedSpherical K μ ω) : (φ : G → ℂ) ≠ 0 :=
  φ.isWeightedSpherical.ne_zero

lemma continuous (φ : BoundedWeightedSpherical K μ ω) : Continuous (φ : G → ℂ) :=
  φ.isWeightedSpherical.continuous

lemma isBiInvariant (φ : BoundedWeightedSpherical K μ ω) : TauCeti.IsBiInvariant K (φ : G → ℂ) :=
  φ.isWeightedSpherical.isBiInvariant

lemma exists_norm_mulWeight_le (φ : BoundedWeightedSpherical K μ ω) :
    ∃ C : ℝ, ∀ x : G, ‖mulWeight ω (φ : G → ℂ) x‖ ≤ C :=
  φ.isBoundedWeightedSpherical'.2

lemma exists_nonneg_norm_mulWeight_le (φ : BoundedWeightedSpherical K μ ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : G, ‖mulWeight ω (φ : G → ℂ) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := φ.exists_norm_mulWeight_le
  exact ⟨max C 0, le_max_right C 0, fun x => (hC x).trans (le_max_left C 0)⟩

end BoundedWeightedSpherical

/-! ### 2. Functional Equation Characterization -/

section FunctionalEquation

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

private lemma eq_zero_of_continuous_forall_integral_cc_mul_eq_zero {μ : Measure G}
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    {Φ : G → ℂ} (hΦ : Continuous Φ)
    (hint : ∀ u : C_c(G, ℝ), ∫ x, (u x : ℂ) * Φ x ∂μ = 0) (x₀ : G) :
    Φ x₀ = 0 := by
  by_contra hne
  let g : G → ℝ := fun x => Complex.re (starRingEnd ℂ (Φ x₀) * Φ x)
  have hg_cont : Continuous g := by
    simp only [g]; exact Complex.continuous_re.comp (continuous_const.mul hΦ)
  have hg_pos : 0 < g x₀ := by
    simp only [g, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
    rw [← sq, ← sq]
    by_contra! h
    apply hne
    apply Complex.ext
    · simp only [Complex.zero_re]; nlinarith [sq_nonneg (Φ x₀).re, sq_nonneg (Φ x₀).im]
    · simp only [Complex.zero_im]; nlinarith [sq_nonneg (Φ x₀).re, sq_nonneg (Φ x₀).im]
  have hU : {x : G | 0 < g x} ∈ 𝓝 x₀ :=
    (isOpen_lt continuous_const hg_cont).mem_nhds hg_pos
  obtain ⟨u, hu_nn, hu_supp, hu_int⟩ :=
    TauCeti.exists_nonneg_tsupport_subset_integral_eq_one μ hU
  have h0 := congrArg Complex.re (congrArg (starRingEnd ℂ (Φ x₀) * ·) (hint u))
  rw [mul_zero, Complex.zero_re] at h0
  have hint_ug : Integrable (fun x => (u x : ℂ) * (starRingEnd ℂ (Φ x₀) * Φ x)) μ :=
    ((Complex.continuous_ofReal.comp u.continuous).mul
      (continuous_const.mul hΦ)).integrable_of_hasCompactSupport
      (u.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  have hre : Complex.re (starRingEnd ℂ (Φ x₀) * ∫ x, (u x : ℂ) * Φ x ∂μ) =
      ∫ x, u x * g x ∂μ := by
    rw [← integral_const_mul]
    have hmul : (fun x => starRingEnd ℂ (Φ x₀) * ((u x : ℂ) * Φ x)) =
        fun x => (u x : ℂ) * (starRingEnd ℂ (Φ x₀) * Φ x) := funext fun x => by ring
    rw [hmul]
    change Complex.reCLM (∫ x, (u x : ℂ) * (starRingEnd ℂ (Φ x₀) * Φ x) ∂μ) =
      ∫ x, u x * g x ∂μ
    rw [← Complex.reCLM.integral_comp_comm hint_ug]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change Complex.re ((u x : ℂ) * (starRingEnd ℂ (Φ x₀) * Φ x)) = u x * g x
    simp [g, Complex.mul_re]
  rw [hre] at h0
  have hnn (x : G) : 0 ≤ u x * g x := by
    by_cases hx : x ∈ tsupport u
    · exact mul_nonneg (hu_nn x) (le_of_lt (hu_supp hx))
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hne_pt : ∃ y : G, u y * g y ≠ 0 := by
    by_contra! hall
    have huz (y : G) : u y = 0 := by
      by_cases hy : y ∈ tsupport u
      · exact (mul_eq_zero.mp (hall y)).resolve_right (ne_of_gt (hu_supp hy))
      · exact image_eq_zero_of_notMem_tsupport hy
    have hz : ∫ x, u x ∂μ = 0 := by simp [huz]
    linarith [hu_int]
  obtain ⟨y, hy⟩ := hne_pt
  have hi_real : Integrable (fun x => u x * g x) μ :=
    (u.continuous.mul hg_cont).integrable_of_hasCompactSupport u.hasCompactSupport.mul_right
  exact (MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero (u.continuous.mul hg_cont)
    hi_real hnn hy).ne' h0

lemma integral_biInvariantAverageCc_mul_eq {μ : Measure G} [μ.IsHaarMeasure]
    (K : Subgroup G) [CompactSpace K] {H : G → ℂ} (hHc : Continuous H)
    (hHbi : TauCeti.IsBiInvariant K H) (u : C_c(G, ℂ)) :
    ∫ y, biInvariantAverageCc K u y * H y ∂μ = ∫ y, u y * H y ∂μ := by
  have hK : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  let F : G → K → ℂ := fun y k₁ => (∫ k₂ : K, u ((k₁ : G) * y * (k₂ : G)) ∂haarProb K) * H y
  have hFc : Continuous (uncurry F) := by
    have hi : Continuous fun p : G × K =>
        ∫ k₂ : K, u ((p.2 : G) * p.1 * (k₂ : G)) ∂haarProb K := by
      refine TauCeti.continuous_integral_of_compact_support (haarProb K) isCompact_univ ?_
        fun _ _ _ => trivial
      simp only [uncurry_def]; fun_prop
    change Continuous fun p : G × K =>
      (∫ k₂ : K, u ((p.2 : G) * p.1 * (k₂ : G)) ∂haarProb K) * H p.1
    exact hi.mul (hHc.comp continuous_fst)
  have hFs : HasCompactSupport (uncurry F) := by
    refine (((hK.mul u.hasCompactSupport).mul hK).closure.prod isCompact_univ).closure_of_subset
      ?_
    rintro ⟨y, k₁⟩ hne
    have hne1 : (∫ k₂ : K, u ((k₁ : G) * y * (k₂ : G)) ∂haarProb K) ≠ 0 :=
      left_ne_zero_of_mul hne
    have hne2 : ∃ k₂ : K, u ((k₁ : G) * y * (k₂ : G)) ≠ 0 := by
      by_contra! hall; exact hne1 (by simp [hall])
    obtain ⟨k₂, hk₂⟩ := hne2
    refine ⟨subset_closure (Set.mem_mul.mpr ⟨((k₁⁻¹ : K) : G) * ((k₁ : G) * y * (k₂ : G)),
      Set.mem_mul.mpr ⟨(k₁⁻¹ : K), k₁⁻¹.2, (k₁ : G) * y * (k₂ : G), subset_tsupport _ hk₂, rfl⟩,
      (k₂⁻¹ : K), k₂⁻¹.2, ?_⟩), Set.mem_univ _⟩
    simp only [Subgroup.coe_inv]; group
  have h1 : (∫ y, biInvariantAverageCc K u y * H y ∂μ) =
      ∫ y, ∫ k₁ : K, F y k₁ ∂haarProb K ∂μ := by
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only; rw [biInvariantAverageCc_apply, ← integral_mul_const]
  rw [h1, integral_integral_swap_of_hasCompactSupport hFc hFs]
  have hinner (k₁ : K) : ∫ y, F y k₁ ∂μ = ∫ y, u y * H y ∂μ := by
    let F₂ : G → K → ℂ := fun y k₂ => u ((k₁ : G) * y * (k₂ : G)) * H y
    have hF₂c : Continuous (uncurry F₂) := by simp only [F₂, uncurry_def]; fun_prop
    have hF₂s : HasCompactSupport (uncurry F₂) := by
      refine (((hK.mul u.hasCompactSupport).mul hK).closure.prod isCompact_univ).closure_of_subset
        ?_
      rintro ⟨y, k₂⟩ hne
      refine ⟨subset_closure (Set.mem_mul.mpr ⟨((k₁⁻¹ : K) : G) * ((k₁ : G) * y * (k₂ : G)),
        Set.mem_mul.mpr ⟨(k₁⁻¹ : K), k₁⁻¹.2, (k₁ : G) * y * (k₂ : G),
          subset_tsupport _ (left_ne_zero_of_mul hne), rfl⟩,
        (k₂⁻¹ : K), k₂⁻¹.2, ?_⟩), Set.mem_univ _⟩
      simp only [Subgroup.coe_inv]; group
    have hsplit : (∫ y, F y k₁ ∂μ) = ∫ y, ∫ k₂ : K, F₂ y k₂ ∂haarProb K ∂μ := by
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only [F, F₂, ← integral_mul_const]
    rw [hsplit, integral_integral_swap_of_hasCompactSupport hF₂c hF₂s]
    have hfix (k₂ : K) : ∫ y, F₂ y k₂ ∂μ = ∫ y, u y * H y ∂μ := by
      have hHinv (y : G) : H y = H ((k₁ : G) * y * (k₂ : G)) := (hHbi.apply y k₁ k₂).symm
      have hsub : (fun y : G => F₂ y k₂) =
          fun y : G => u ((k₁ : G) * (y * (k₂ : G))) * H ((k₁ : G) * (y * (k₂ : G))) := by
        ext y; simp only [F₂, mul_assoc]; rw [← mul_assoc, ← hHinv]
      rw [hsub]
      have hr := TauCeti.integral_mul_right_eq_modularCharacter_smul (μ := μ)
        (f := fun y : G => u ((k₁ : G) * y) * H ((k₁ : G) * y)) (by fun_prop)
        ((u.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft (k₁ : G))).mul_right) (k₂ : G)
      rw [modularCharacter_eq_one_of_mem_compact K k₂, NNReal.coe_one, one_smul] at hr
      rw [hr]
      exact integral_mul_left_eq_self (fun y => u y * H y) (k₁ : G)
    simp [hfix]
  simp [hinner]

private lemma weightedCharacterFunctional_weightedConvCc_sub_mul {K : Subgroup G} [CompactSpace K]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {ω : Weight G}
    (hgp : IsWeightedGelfandPair G K μ ω) {φ : G → ℂ} (hφc : Continuous φ)
    {f g : C_c(G, ℂ)} (hg : TauCeti.IsBiInvariant K g) :
    weightedCharacterFunctional μ ω φ (weightedConvCc μ ω f g) -
      weightedCharacterFunctional μ ω φ f * weightedCharacterFunctional μ ω φ g =
      ∫ y, mulWeight ω f y⁻¹ * ∫ x, mulWeight ω g x⁻¹ *
        ((∫ k : K, mulWeight ω φ (x * (k : G) * y) ∂haarProb K) -
          mulWeight ω φ x * mulWeight ω φ y) ∂μ ∂μ := by
  have hω : ω.IsBiInvariant K := hgp.isBiInvariant_weight
  have huni : MeasureTheory.IsUnimodularGroup G := hgp.isUnimodularGroup
  let f₁ : C_c(G, ℂ) := mulWeightCc ω f
  let g₁ : C_c(G, ℂ) := mulWeightCc ω g
  let Φ : G → ℂ := mulWeight ω φ
  have hg₁ : TauCeti.IsBiInvariant K g₁ := (isBiInvariant_mulWeightCc_iff (E := ℂ) hω).2 hg
  have hΦc : Continuous Φ := continuous_mulWeight hφc
  have hF_supp : HasCompactSupport (uncurry fun x y : G => f₁ y * g₁ (y⁻¹ * x) * Φ x⁻¹) := by
    refine ((f₁.hasCompactSupport.mul g₁.hasCompactSupport).prod
      f₁.hasCompactSupport).closure_of_subset ?_
    rintro ⟨x, y⟩ hne
    have hfy : f₁ y ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
    have hgx : g₁ (y⁻¹ * x) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
    exact ⟨Set.mem_mul.mpr ⟨y, subset_tsupport _ hfy, y⁻¹ * x, subset_tsupport _ hgx,
      mul_inv_cancel_left y x⟩, subset_tsupport _ hfy⟩
  have hleft1 : weightedCharacterFunctional μ ω φ (weightedConvCc μ ω f g) =
      ∫ x, ∫ y, f₁ y * g₁ (y⁻¹ * x) * Φ x⁻¹ ∂μ ∂μ := by
    rw [weightedCharacterFunctional_def]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change mulWeightCc ω (weightedConvCc μ ω f g) x * Φ x⁻¹ =
      ∫ y, f₁ y * g₁ (y⁻¹ * x) * Φ x⁻¹ ∂μ
    rw [mulWeightCc_weightedConvCc, MeasureTheory.haarConv_apply, ← integral_mul_const]
  rw [hleft1, integral_integral_swap_of_hasCompactSupport (by simp only [uncurry_def]; fun_prop)
    hF_supp]
  have hinner_cov (y : G) :
      (∫ x, f₁ y * g₁ (y⁻¹ * x) * Φ x⁻¹ ∂μ) =
        f₁ y * ∫ s, g₁ s * (∫ k : K, Φ (s⁻¹ * (k : G) * y⁻¹) ∂haarProb K) ∂μ := by
    have hpt : (fun x : G => f₁ y * g₁ (y⁻¹ * x) * Φ x⁻¹) =
        fun x : G => f₁ y * (g₁ (y⁻¹ * x) * Φ x⁻¹) := funext fun x => mul_assoc _ _ _
    rw [hpt, integral_const_mul]
    congr 1
    rw [← integral_mul_left_eq_self (fun x : G => g₁ (y⁻¹ * x) * Φ x⁻¹) y]
    simp_rw [inv_mul_cancel_left, mul_inv_rev]
    have hk_eq (k : K) : (∫ s, g₁ s * Φ (s⁻¹ * y⁻¹) ∂μ) =
        ∫ s, g₁ s * Φ (s⁻¹ * (k : G) * y⁻¹) ∂μ := by
      rw [← integral_mul_left_eq_self (fun s : G => g₁ s * Φ (s⁻¹ * (k : G) * y⁻¹)) (k : G)]
      refine integral_congr_ae (.of_forall fun s => ?_)
      dsimp only
      rw [hg₁.mul_left s k, show ((k : G) * s)⁻¹ * (k : G) * y⁻¹ = s⁻¹ * y⁻¹ by group]
    have hconst : (∫ s, g₁ s * Φ (s⁻¹ * y⁻¹) ∂μ) =
        ∫ k : K, ∫ s, g₁ s * Φ (s⁻¹ * (k : G) * y⁻¹) ∂μ ∂haarProb K := by
      simp_rw [← hk_eq]; simp
    rw [hconst]
    have hcK : Continuous (uncurry fun k : K => fun s : G => g₁ s * Φ (s⁻¹ * (k : G) * y⁻¹)) := by
      simp only [uncurry_def]; fun_prop
    have hsK : HasCompactSupport (uncurry fun k : K => fun s : G =>
        g₁ s * Φ (s⁻¹ * (k : G) * y⁻¹)) := by
      refine (isCompact_univ.prod g₁.hasCompactSupport).closure_of_subset ?_
      rintro ⟨k, s⟩ hne
      exact ⟨Set.mem_univ k, subset_tsupport _ (left_ne_zero_of_mul hne)⟩
    rw [integral_integral_swap_of_hasCompactSupport hcK hsK]
    refine integral_congr_ae (.of_forall fun s => ?_)
    change (∫ k : K, g₁ s * Φ (s⁻¹ * (k : G) * y⁻¹) ∂haarProb K) = _
    rw [integral_const_mul]
  simp_rw [hinner_cov]
  have hprod : weightedCharacterFunctional μ ω φ f * weightedCharacterFunctional μ ω φ g =
      ∫ y, f₁ y * ∫ s, g₁ s * (Φ s⁻¹ * Φ y⁻¹) ∂μ ∂μ := by
    rw [weightedCharacterFunctional_def, weightedCharacterFunctional_def, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun y => ?_)
    change mulWeight ω f y * Φ y⁻¹ * (∫ s, mulWeight ω g s * Φ s⁻¹ ∂μ) =
      f₁ y * ∫ s, g₁ s * (Φ s⁻¹ * Φ y⁻¹) ∂μ
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun s => ?_)
    change mulWeight ω f y * Φ y⁻¹ * (mulWeight ω g s * Φ s⁻¹) =
      f₁ y * (g₁ s * (Φ s⁻¹ * Φ y⁻¹))
    dsimp only [f₁, g₁, mulWeightCc_apply]
    simp only [mulWeight_apply, Complex.real_smul]
    ring
  rw [hprod]
  have hcont_avg (y : G) :
      Continuous fun s : G => ∫ k : K, Φ (s⁻¹ * (k : G) * y⁻¹) ∂haarProb K := by
    refine TauCeti.continuous_integral_of_compact_support (haarProb K) isCompact_univ ?_
      fun _ _ _ => trivial
    simp only [uncurry_def]; fun_prop
  have hi_L : Integrable (fun y : G =>
      f₁ y * ∫ s, g₁ s * (∫ k : K, Φ (s⁻¹ * (k : G) * y⁻¹) ∂haarProb K) ∂μ) μ := by
    have hc2 : Continuous fun y : G =>
        ∫ s, g₁ s * (∫ k : K, Φ (s⁻¹ * (k : G) * y⁻¹) ∂haarProb K) ∂μ := by
      refine TauCeti.continuous_integral_of_compact_support μ g₁.hasCompactSupport ?_
        fun _ _ h => subset_tsupport _ (left_ne_zero_of_mul h)
      have huc : Continuous fun p : G × G =>
          ∫ k : K, Φ (p.2⁻¹ * (k : G) * p.1⁻¹) ∂haarProb K := by
        refine TauCeti.continuous_integral_of_compact_support (haarProb K) isCompact_univ ?_
          fun _ _ _ => trivial
        simp only [uncurry_def]; fun_prop
      simp only [uncurry_def]; exact (g₁.continuous.comp continuous_snd).mul huc
    exact (f₁.continuous.mul hc2).integrable_of_hasCompactSupport f₁.hasCompactSupport.mul_right
  have hi_R : Integrable (fun y : G => f₁ y * ∫ s, g₁ s * (Φ s⁻¹ * Φ y⁻¹) ∂μ) μ := by
    have hc2 : Continuous fun y : G => ∫ s, g₁ s * (Φ s⁻¹ * Φ y⁻¹) ∂μ := by
      refine TauCeti.continuous_integral_of_compact_support μ g₁.hasCompactSupport ?_
        fun _ _ h => subset_tsupport _ (left_ne_zero_of_mul h)
      simp only [uncurry_def]; fun_prop
    exact (f₁.continuous.mul hc2).integrable_of_hasCompactSupport f₁.hasCompactSupport.mul_right
  rw [← integral_sub hi_L hi_R]
  let D : G → G → ℂ := fun x y =>
    (∫ k : K, Φ (x * (k : G) * y) ∂haarProb K) - Φ x * Φ y
  have hDc : Continuous (uncurry D) := by
    have hcK : Continuous fun p : G × G =>
        ∫ k : K, Φ (p.1 * (k : G) * p.2) ∂haarProb K := by
      refine TauCeti.continuous_integral_of_compact_support (haarProb K) isCompact_univ ?_
        fun _ _ _ => trivial
      simp only [uncurry_def]; fun_prop
    exact hcK.sub ((hΦc.comp continuous_fst).mul (hΦc.comp continuous_snd))
  have hsub1 : (fun y : G =>
      f₁ y * ∫ s, g₁ s * (∫ k : K, Φ (s⁻¹ * (k : G) * y⁻¹) ∂haarProb K) ∂μ -
      f₁ y * ∫ s, g₁ s * (Φ s⁻¹ * Φ y⁻¹) ∂μ) =
      fun y : G => f₁ y * ∫ s, g₁ s * D s⁻¹ y⁻¹ ∂μ := by
    ext y
    have hi1 : Integrable (fun s => g₁ s * ∫ k : K, Φ (s⁻¹ * (k : G) * y⁻¹) ∂haarProb K) μ :=
      (g₁.continuous.mul (hcont_avg y)).integrable_of_hasCompactSupport
        g₁.hasCompactSupport.mul_right
    have hi2 : Integrable (fun s => g₁ s * (Φ s⁻¹ * Φ y⁻¹)) μ :=
      (g₁.continuous.mul ((hΦc.comp continuous_inv).mul
        continuous_const)).integrable_of_hasCompactSupport g₁.hasCompactSupport.mul_right
    rw [← mul_sub, ← integral_sub hi1 hi2]
    congr 1; refine integral_congr_ae (.of_forall fun s => ?_); simp [D, mul_sub]
  rw [hsub1]
  have houter_inv := TauCeti.integral_inv_eq_integral_modularCharacter_smul (μ := μ)
    (f := fun y : G => f₁ y⁻¹ * ∫ s, g₁ s * D s⁻¹ y ∂μ) (by
      have hc2 : Continuous fun y : G => ∫ s, g₁ s * D s⁻¹ y ∂μ := by
        refine TauCeti.continuous_integral_of_compact_support μ g₁.hasCompactSupport ?_
          fun _ _ h => subset_tsupport _ (left_ne_zero_of_mul h)
        simp only [uncurry_def]
        exact (g₁.continuous.comp continuous_snd).mul
          (hDc.comp ((continuous_inv.comp continuous_snd).prodMk continuous_fst))
      exact (f₁.continuous.comp continuous_inv).mul hc2)
    ((f₁.hasCompactSupport.comp_homeomorph (Homeomorph.inv G)).mul_right)
  have huni_pt : (fun y : G => (Measure.modularCharacter y : ℝ) •
      (f₁ y⁻¹ * ∫ s, g₁ s * D s⁻¹ y ∂μ)) = fun y : G => f₁ y⁻¹ * ∫ s, g₁ s * D s⁻¹ y ∂μ := by
    ext y; rw [huni y, NNReal.coe_one, one_smul]
  rw [huni_pt] at houter_inv
  have houter_eq : (∫ y, f₁ y * ∫ s, g₁ s * D s⁻¹ y⁻¹ ∂μ ∂μ) =
      ∫ y, f₁ y⁻¹ * ∫ s, g₁ s * D s⁻¹ y ∂μ ∂μ := by
    simpa only [inv_inv] using houter_inv
  rw [houter_eq]
  refine integral_congr_ae (.of_forall fun y => ?_)
  change f₁ y⁻¹ * ∫ s, g₁ s * D s⁻¹ y ∂μ = mulWeight ω f y⁻¹ * ∫ x, mulWeight ω g x⁻¹ * D x y ∂μ
  congr 1
  have hinner_inv := TauCeti.integral_inv_eq_integral_modularCharacter_smul (μ := μ)
    (f := fun x : G => g₁ x⁻¹ * D x y)
    ((g₁.continuous.comp continuous_inv).mul (hDc.comp (continuous_id.prodMk continuous_const)))
    ((g₁.hasCompactSupport.comp_homeomorph (Homeomorph.inv G)).mul_right)
  have huni_pt2 : (fun x : G => (Measure.modularCharacter x : ℝ) • (g₁ x⁻¹ * D x y)) =
      fun x : G => g₁ x⁻¹ * D x y := by
    ext x; rw [huni x, NNReal.coe_one, one_smul]
  rw [huni_pt2] at hinner_inv
  simpa only [inv_inv, g₁, mulWeightCc_apply, mulWeight_apply] using hinner_inv

/-- **Theorem**: for a weighted Gelfand pair `(G, K, ω)` and a nonzero continuous
`K`-bi-invariant function `φ : G → ℂ`, `φ` is `ω`-spherical iff
`∫ k : K, 𝓜_ω φ (x * k * y) ∂haarProb K = 𝓜_ω φ x * 𝓜_ω φ y` for all `x, y : G`. -/
theorem isWeightedSpherical_iff_integral_mul {K : Subgroup G} [CompactSpace K]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {ω : Weight G}
    (hgp : IsWeightedGelfandPair G K μ ω) {φ : G → ℂ}
    (hφ0 : φ ≠ 0) (hφc : Continuous φ) (hφbi : TauCeti.IsBiInvariant K φ) :
    IsWeightedSpherical K μ ω φ ↔
      ∀ x y : G, (∫ k : K, mulWeight ω φ (x * (k : G) * y) ∂haarProb K) =
        mulWeight ω φ x * mulWeight ω φ y := by
  have hω : ω.IsBiInvariant K := hgp.isBiInvariant_weight
  constructor
  · intro hsp x y
    let Φ : G → ℂ := mulWeight ω φ
    let D : G → G → ℂ := fun a b =>
      (∫ k : K, Φ (a * (k : G) * b) ∂haarProb K) - Φ a * Φ b
    have hΦc : Continuous Φ := continuous_mulWeight hφc
    have hΦbi : TauCeti.IsBiInvariant K Φ := (isBiInvariant_mulWeight_iff (E := ℂ) hω).2 hφbi
    have hD_cont : Continuous (uncurry D) := by
      have hcK : Continuous fun p : G × G => ∫ k : K, Φ (p.1 * (k : G) * p.2) ∂haarProb K := by
        refine TauCeti.continuous_integral_of_compact_support (haarProb K) isCompact_univ ?_
          fun _ _ _ => trivial
        simp only [uncurry_def]; fun_prop
      exact hcK.sub ((hΦc.comp continuous_fst).mul (hΦc.comp continuous_snd))
    have hD_bi_left (b : G) : TauCeti.IsBiInvariant K (fun a => D a b) := by
      rw [TauCeti.isBiInvariant_iff]
      intro a k₁ k₂
      have h1 : (∫ k : K, Φ (((k₁ : G) * a * (k₂ : G)) * (k : G) * b) ∂haarProb K) =
          ∫ k : K, Φ (a * (k : G) * b) ∂haarProb K := by
        have hpt (k : K) : Φ (((k₁ : G) * a * (k₂ : G)) * (k : G) * b) =
            Φ (a * ((k₂ * k : K) : G) * b) := by
          rw [show ((k₁ : G) * a * (k₂ : G)) * (k : G) * b =
              (k₁ : G) * (a * ((k₂ * k : K) : G) * b) by
            simp [Subgroup.coe_mul, mul_assoc], hΦbi.mul_left _ k₁]
        simp_rw [hpt]
        exact integral_mul_left_eq_self (fun k : K => Φ (a * (k : G) * b)) k₂
      change (∫ k : K, Φ (((k₁ : G) * a * (k₂ : G)) * (k : G) * b) ∂haarProb K) -
          Φ ((k₁ : G) * a * (k₂ : G)) * Φ b =
        (∫ k : K, Φ (a * (k : G) * b) ∂haarProb K) - Φ a * Φ b
      rw [h1, hΦbi.apply a k₁ k₂]
    have hD_bi_right (a : G) : TauCeti.IsBiInvariant K (fun b => D a b) := by
      rw [TauCeti.isBiInvariant_iff]
      intro b k₁ k₂
      have h1 : (∫ k : K, Φ (a * (k : G) * ((k₁ : G) * b * (k₂ : G))) ∂haarProb K) =
          ∫ k : K, Φ (a * (k : G) * b) ∂haarProb K := by
        have hpt (k : K) : Φ (a * (k : G) * ((k₁ : G) * b * (k₂ : G))) =
            Φ (a * ((k * k₁ : K) : G) * b) := by
          rw [show a * (k : G) * ((k₁ : G) * b * (k₂ : G)) =
              (a * ((k * k₁ : K) : G) * b) * (k₂ : G) by
            simp [Subgroup.coe_mul, mul_assoc], hΦbi.mul_right _ k₂]
        simp_rw [hpt]
        exact integral_mul_right_eq_self (fun k : K => Φ (a * (k : G) * b)) k₁
      change (∫ k : K, Φ (a * (k : G) * ((k₁ : G) * b * (k₂ : G))) ∂haarProb K) -
          Φ a * Φ ((k₁ : G) * b * (k₂ : G)) =
        (∫ k : K, Φ (a * (k : G) * b) ∂haarProb K) - Φ a * Φ b
      rw [h1, hΦbi.apply b k₁ k₂]
    have htest (u v : C_c(G, ℝ)) :
        ∫ b : G, (u b : ℂ) * ∫ a : G, (v a : ℂ) * D a b ∂μ ∂μ = 0 := by
      let uℂ : C_c(G, ℂ) := ⟨⟨fun z => (u z : ℂ), Complex.continuous_ofReal.comp u.continuous⟩,
        u.hasCompactSupport.comp_left Complex.ofReal_zero⟩
      let vℂ : C_c(G, ℂ) := ⟨⟨fun z => (v z : ℂ), Complex.continuous_ofReal.comp v.continuous⟩,
        v.hasCompactSupport.comp_left Complex.ofReal_zero⟩
      let f : C_c(G, ℂ) := divWeightCc ω (compInvCc (biInvariantAverageCc K uℂ))
      let g : C_c(G, ℂ) := divWeightCc ω (compInvCc (biInvariantAverageCc K vℂ))
      have hfbi : TauCeti.IsBiInvariant K f :=
        (isBiInvariant_divWeightCc_iff (E := ℂ) hω).mpr
          ((isBiInvariant_biInvariantAverageCc K uℂ).comp_inv)
      have hgbi : TauCeti.IsBiInvariant K g :=
        (isBiInvariant_divWeightCc_iff (E := ℂ) hω).mpr
          ((isBiInvariant_biInvariantAverageCc K vℂ).comp_inv)
      have hzero := sub_eq_zero.mpr (hsp.map_weightedConvCc hfbi hgbi)
      rw [weightedCharacterFunctional_weightedConvCc_sub_mul hgp hφc hgbi] at hzero
      have hfu (b : G) : mulWeight ω f b⁻¹ = biInvariantAverageCc K uℂ b := by
        change mulWeight ω (divWeightCc ω (compInvCc (biInvariantAverageCc K uℂ))) b⁻¹ = _
        simp [mulWeight_apply, divWeightCc_apply, Complex.real_smul, ω.ne_zero]
      have hgv (a : G) : mulWeight ω g a⁻¹ = biInvariantAverageCc K vℂ a := by
        change mulWeight ω (divWeightCc ω (compInvCc (biInvariantAverageCc K vℂ))) a⁻¹ = _
        simp [mulWeight_apply, divWeightCc_apply, Complex.real_smul, ω.ne_zero]
      simp_rw [hfu, hgv] at hzero
      let H₁ : G → ℂ := fun b => ∫ a : G, biInvariantAverageCc K vℂ a * D a b ∂μ
      have hH₁c : Continuous H₁ := by
        refine TauCeti.continuous_integral_of_compact_support μ
          (biInvariantAverageCc K vℂ).hasCompactSupport ?_
          fun _ _ h => subset_tsupport _ (left_ne_zero_of_mul h)
        simp only [uncurry_def]
        exact ((biInvariantAverageCc K vℂ).continuous.comp continuous_snd).mul
          (hD_cont.comp (continuous_snd.prodMk continuous_fst))
      have hH₁bi : TauCeti.IsBiInvariant K H₁ := by
        rw [TauCeti.isBiInvariant_iff]
        intro b k₁ k₂
        change (∫ a : G, biInvariantAverageCc K vℂ a * D a ((k₁ : G) * b * (k₂ : G)) ∂μ) =
          ∫ a : G, biInvariantAverageCc K vℂ a * D a b ∂μ
        refine integral_congr_ae (.of_forall fun a => ?_)
        dsimp only; rw [(hD_bi_right a).apply b k₁ k₂]
      rw [integral_biInvariantAverageCc_mul_eq K hH₁c hH₁bi uℂ] at hzero
      have heq_inner (b : G) :
          H₁ b = ∫ a : G, vℂ a * D a b ∂μ :=
        integral_biInvariantAverageCc_mul_eq K
          (hD_cont.comp (continuous_id.prodMk continuous_const)) (hD_bi_left b) vℂ
      change ∫ b : G, uℂ b * H₁ b ∂μ = 0 at hzero
      simp_rw [heq_inner] at hzero
      exact hzero
    have hinner_zero (v : C_c(G, ℝ)) (b : G) : ∫ a : G, (v a : ℂ) * D a b ∂μ = 0 :=
      eq_zero_of_continuous_forall_integral_cc_mul_eq_zero (by
        refine TauCeti.continuous_integral_of_compact_support μ v.hasCompactSupport ?_
          fun _ _ h => subset_tsupport _ (fun hv0 => h (by simp [hv0]))
        simp only [uncurry_def]
        exact (Complex.continuous_ofReal.comp (v.continuous.comp continuous_snd)).mul
          (hD_cont.comp (continuous_snd.prodMk continuous_fst)))
        (fun u => htest u v) b
    have hD_zero : D x y = 0 :=
      eq_zero_of_continuous_forall_integral_cc_mul_eq_zero
        (hD_cont.comp (continuous_id.prodMk continuous_const)) (fun v => hinner_zero v y) x
    exact sub_eq_zero.mp hD_zero
  · intro heq
    refine ⟨hφ0, hφc, hφbi, fun f g _hf hg => ?_⟩
    rw [← sub_eq_zero,
      weightedCharacterFunctional_weightedConvCc_sub_mul hgp hφc hg]
    have hzero (x y : G) :
        (∫ k : K, mulWeight ω φ (x * (k : G) * y) ∂haarProb K) -
          mulWeight ω φ x * mulWeight ω φ y = 0 :=
      sub_eq_zero.mpr (heq x y)
    simp_rw [hzero]; simp

/-- Specializing `\label{sphe}` to `ω = 1` recovers the classical spherical-function equation. -/
theorem isWeightedSpherical_one_iff_integral_mul {K : Subgroup G} [CompactSpace K]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    (hgp : IsClassicalGelfandPair G K μ) {φ : G → ℂ}
    (hφ0 : φ ≠ 0) (hφc : Continuous φ) (hφbi : TauCeti.IsBiInvariant K φ) :
    IsWeightedSpherical K μ (1 : Weight G) φ ↔
      ∀ x y : G, (∫ k : K, φ (x * (k : G) * y) ∂haarProb K) = φ x * φ y := by
  have hgp' : IsWeightedGelfandPair G K μ (1 : Weight G) :=
    (isWeightedGelfandPair_one_iff K μ).mpr hgp
  simpa only [mulWeight_one] using isWeightedSpherical_iff_integral_mul hgp' hφ0 hφc hφbi

end FunctionalEquation

/-! ### 3. Eigenfunction Characterization (`main.tex` L473–509) and Erratum 1 -/

section EigenfunctionCharacterization

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [BorelSpace G] in
private lemma weightedConvFun_one_eq_weightedCharacterFunctional {μ : Measure G}
    (ω : Weight G) (f : C_c(G, ℂ)) (φ : G → ℂ) :
    weightedConvFun μ ω f φ 1 = (ω 1 : ℂ)⁻¹ * weightedCharacterFunctional μ ω φ f := by
  rw [weightedConvFun_apply, weightedCharacterFunctional_apply, Complex.ofReal_inv]
  congr 2; ext y; simp; ring

/-- If `φ` is `ω`-spherical on a weighted Gelfand pair `(G, K, ω)`, then `φ 1 = (ω 1)⁻¹` and
`f ∗_ω φ = χ_{φ,ω}(f) • φ` for every `f ∈ C_c(K \ G / K)`. -/
theorem apply_one_and_weightedConvFun_of_isWeightedSpherical {K : Subgroup G} [CompactSpace K]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {ω : Weight G}
    (hgp : IsWeightedGelfandPair G K μ ω) {φ : G → ℂ}
    (hφ : IsWeightedSpherical K μ ω φ) :
    φ 1 = (ω 1 : ℂ)⁻¹ ∧
      ∀ f : C_c(G, ℂ), TauCeti.IsBiInvariant K f →
        weightedConvFun μ ω f φ = weightedCharacterFunctional μ ω φ f • φ := by
  have hω : ω.IsBiInvariant K := hgp.isBiInvariant_weight
  have heq := (isWeightedSpherical_iff_integral_mul hgp hφ.ne_zero hφ.continuous
    hφ.isBiInvariant).mp hφ
  have hΦbi : TauCeti.IsBiInvariant K (mulWeight ω φ) :=
    (isBiInvariant_mulWeight_iff (E := ℂ) hω).2 hφ.isBiInvariant
  have h1 : φ 1 = (ω 1 : ℂ)⁻¹ := by
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hφ.ne_zero
    have hx1 := heq x₀ 1
    have havg : (∫ k : K, mulWeight ω φ (x₀ * (k : G) * 1) ∂haarProb K) = mulWeight ω φ x₀ := by
      have hpt (k : K) : mulWeight ω φ (x₀ * (k : G) * 1) = mulWeight ω φ x₀ := by
        rw [mul_one, hΦbi.mul_right x₀ k]
      simp_rw [hpt]; simp
    rw [havg] at hx1
    have hΦx₀ : mulWeight ω φ x₀ ≠ 0 := by
      simp only [mulWeight_apply, Complex.real_smul, mul_ne_zero_iff]
      exact ⟨Complex.ofReal_ne_zero.mpr (ω.ne_zero x₀), hx₀⟩
    have hmul1 : mulWeight ω φ 1 = 1 :=
      mul_left_cancel₀ hΦx₀ (by simpa [mul_one] using hx1.symm)
    rw [mulWeight_apply, Complex.real_smul] at hmul1
    exact eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using hmul1)
  refine ⟨h1, fun f hf => ?_⟩
  ext x
  rw [weightedConvFun_apply, Pi.smul_apply, smul_eq_mul]
  have hinner : (∫ y, f y * φ (y⁻¹ * x) * (ω y * ω (y⁻¹ * x)) ∂μ) =
      ∫ y, mulWeight ω f y * mulWeight ω φ (y⁻¹ * x) ∂μ := by
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [mulWeight_apply, Complex.real_smul]; ring
  have hhk (k : K) : (∫ y, mulWeight ω f y * mulWeight ω φ (y⁻¹ * x) ∂μ) =
      ∫ y, mulWeight ω f y * mulWeight ω φ (y⁻¹ * (k : G) * x) ∂μ := by
    symm
    rw [← integral_mul_left_eq_self (fun y => mulWeight ω f y * mulWeight ω φ (y⁻¹ * (k : G) * x))
      (k : G)]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only
    have hf1 : TauCeti.IsBiInvariant K (mulWeight ω f) :=
      (isBiInvariant_mulWeight_iff (E := ℂ) hω).2 hf
    rw [hf1.mul_left y k, show ((k : G) * y)⁻¹ * (k : G) * x = y⁻¹ * x by group]
  have hconst : (∫ y, mulWeight ω f y * mulWeight ω φ (y⁻¹ * x) ∂μ) =
      ∫ k : K, ∫ y, mulWeight ω f y * mulWeight ω φ (y⁻¹ * (k : G) * x) ∂μ ∂haarProb K := by
    simp_rw [← hhk]; simp
  have hswap :
      (∫ k : K, ∫ y : G, mulWeight ω f y * mulWeight ω φ (y⁻¹ * (k : G) * x) ∂μ ∂haarProb K) =
        ∫ y : G, ∫ k : K, mulWeight ω f y * mulWeight ω φ (y⁻¹ * (k : G) * x) ∂haarProb K ∂μ :=
    integral_integral_swap_of_hasCompactSupport
      (by
        simp only [uncurry_def]
        exact ((continuous_mulWeight f.continuous).comp continuous_snd).mul
          ((continuous_mulWeight hφ.continuous).comp
            (((continuous_inv.comp continuous_snd).mul
              (continuous_subtype_val.comp continuous_fst)).mul continuous_const)))
      (by
        refine (isCompact_univ.prod (hasCompactSupport_mulWeight (ω := ω) f.hasCompactSupport)
          ).closure_of_subset ?_
        rintro ⟨k, y⟩ hne
        exact ⟨Set.mem_univ k, subset_tsupport _ (left_ne_zero_of_mul hne)⟩)
  rw [hinner, hconst, hswap]
  have havg_y (y : G) :
      (∫ k : K, mulWeight ω f y * mulWeight ω φ (y⁻¹ * (k : G) * x) ∂haarProb K) =
        mulWeight ω f y * (mulWeight ω φ y⁻¹ * mulWeight ω φ x) := by
    rw [integral_const_mul, heq y⁻¹ x]
  simp_rw [havg_y, ← mul_assoc]
  rw [integral_mul_const,
    show mulWeight ω φ x = (ω x : ℂ) * φ x from by simp [mulWeight_apply, Complex.real_smul],
    weightedCharacterFunctional_def, Complex.ofReal_inv]
  have hne : (ω x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ω.ne_zero x)
  field_simp

/-- Arbitrary-weight general form of `main.tex` lines 473–479 (without assuming `ω 1 = 1`):
a continuous `K`-bi-invariant function `φ` is `ω`-spherical iff `φ 1 = (ω 1)⁻¹` and `φ` is a
convolution eigenfunction for every `f ∈ C_c(K \ G / K)`. -/
theorem isWeightedSpherical_iff_apply_one_eq_inv_and_weightedConvFun {K : Subgroup G}
    [CompactSpace K] {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {ω : Weight G}
    (hgp : IsWeightedGelfandPair G K μ ω) {φ : G → ℂ}
    (hφc : Continuous φ) (hφbi : TauCeti.IsBiInvariant K φ) :
    IsWeightedSpherical K μ ω φ ↔
      φ 1 = (ω 1 : ℂ)⁻¹ ∧ ∀ f : C_c(G, ℂ), TauCeti.IsBiInvariant K f →
        ∃ c : ℂ, weightedConvFun μ ω f φ = c • φ := by
  constructor
  · intro hφ
    obtain ⟨h1, hconv⟩ := apply_one_and_weightedConvFun_of_isWeightedSpherical hgp hφ
    exact ⟨h1, fun f hf => ⟨weightedCharacterFunctional μ ω φ f, hconv f hf⟩⟩
  · rintro ⟨h1, heigen⟩
    have hω1_inv : (ω 1 : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (ω.ne_zero 1))
    have hφ0 : φ ≠ 0 := fun h0 => hω1_inv (h0 ▸ h1).symm
    have hconv_exact (g : C_c(G, ℂ)) (hg : TauCeti.IsBiInvariant K g) :
        weightedConvFun μ ω g φ = weightedCharacterFunctional μ ω φ g • φ := by
      obtain ⟨c, hc⟩ := heigen g hg
      have h_at_1 := congrFun hc 1
      rw [weightedConvFun_one_eq_weightedCharacterFunctional, Pi.smul_apply, smul_eq_mul, h1,
        mul_comm c] at h_at_1
      have hc_eq : weightedCharacterFunctional μ ω φ g = c := mul_left_cancel₀ hω1_inv h_at_1
      rw [hc_eq]; exact hc
    refine ⟨hφ0, hφc, hφbi, fun f g hf hg => ?_⟩
    rw [weightedCharacterFunctional_def]
    have hmw (x : G) : mulWeight ω (weightedConvCc μ ω f g) x =
        ∫ y, mulWeightCc ω f y * mulWeightCc ω g (y⁻¹ * x) ∂μ := by
      change mulWeightCc ω (weightedConvCc μ ω f g) x = _
      rw [mulWeightCc_weightedConvCc, MeasureTheory.haarConv_apply]
    simp_rw [hmw]
    have hF_supp : HasCompactSupport (uncurry fun x y : G =>
        mulWeightCc ω f y * mulWeightCc ω g (y⁻¹ * x) * mulWeight ω φ x⁻¹) := by
      refine (((mulWeightCc ω f).hasCompactSupport.mul
        (mulWeightCc ω g).hasCompactSupport).prod
        (mulWeightCc ω f).hasCompactSupport).closure_of_subset ?_
      rintro ⟨x, y⟩ hne
      have hfy := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
      have hgx := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
      exact ⟨Set.mem_mul.mpr ⟨y, subset_tsupport _ hfy, y⁻¹ * x, subset_tsupport _ hgx,
        mul_inv_cancel_left y x⟩, subset_tsupport _ hfy⟩
    have hrewrite : (∫ x, (∫ y, mulWeightCc ω f y * mulWeightCc ω g (y⁻¹ * x) ∂μ) *
        mulWeight ω φ x⁻¹ ∂μ) =
        ∫ x, ∫ y, mulWeightCc ω f y * mulWeightCc ω g (y⁻¹ * x) * mulWeight ω φ x⁻¹ ∂μ ∂μ := by
      refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp only; rw [← integral_mul_const]
    have hF_cont : Continuous (uncurry fun x y : G =>
        mulWeightCc ω f y * mulWeightCc ω g (y⁻¹ * x) * mulWeight ω φ x⁻¹) := by
      simp only [uncurry_def]
      exact (((mulWeightCc ω f).continuous.comp continuous_snd).mul
        ((mulWeightCc ω g).continuous.comp (continuous_snd.inv.mul continuous_fst))).mul
        ((continuous_mulWeight hφc).comp continuous_fst.inv)
    rw [hrewrite, integral_integral_swap_of_hasCompactSupport hF_cont hF_supp]
    have hinner (y : G) :
        (∫ x, mulWeightCc ω f y * mulWeightCc ω g (y⁻¹ * x) * mulWeight ω φ x⁻¹ ∂μ) =
          mulWeightCc ω f y * (weightedCharacterFunctional μ ω φ g * mulWeight ω φ y⁻¹) := by
      have hpt : (fun x : G =>
          mulWeightCc ω f y * mulWeightCc ω g (y⁻¹ * x) * mulWeight ω φ x⁻¹) =
          fun x : G => mulWeightCc ω f y * (mulWeightCc ω g (y⁻¹ * x) * mulWeight ω φ x⁻¹) :=
        funext fun x => mul_assoc _ _ _
      rw [hpt, integral_const_mul]
      congr 1
      rw [← integral_mul_left_eq_self
        (fun x : G => mulWeightCc ω g (y⁻¹ * x) * mulWeight ω φ x⁻¹) y]
      have hcov : (fun s : G => mulWeightCc ω g (y⁻¹ * (y * s)) * mulWeight ω φ (y * s)⁻¹) =
          fun s : G => g s * φ (s⁻¹ * y⁻¹) * (ω s * ω (s⁻¹ * y⁻¹)) := by
        ext s
        rw [inv_mul_cancel_left, mul_inv_rev]
        simp [mulWeightCc_apply, mulWeight_apply, Complex.real_smul]; ring
      rw [hcov]
      have hconv_g : (∫ s, g s * φ (s⁻¹ * y⁻¹) * (ω s * ω (s⁻¹ * y⁻¹)) ∂μ) =
          (ω y⁻¹ : ℂ) * weightedConvFun μ ω g φ y⁻¹ := by
        rw [weightedConvFun_apply, Complex.ofReal_inv, ← mul_assoc,
          mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ω.ne_zero y⁻¹)), one_mul]
      rw [hconv_g, hconv_exact g hg, Pi.smul_apply, smul_eq_mul]
      simp [mulWeight_apply, Complex.real_smul]; ring
    simp_rw [hinner]
    have hpull : (∫ y, mulWeightCc ω f y *
        (weightedCharacterFunctional μ ω φ g * mulWeight ω φ y⁻¹) ∂μ) =
        (∫ y, mulWeightCc ω f y * mulWeight ω φ y⁻¹ ∂μ) *
          weightedCharacterFunctional μ ω φ g := by
      have hpt : (fun y : G =>
          mulWeightCc ω f y * (weightedCharacterFunctional μ ω φ g * mulWeight ω φ y⁻¹)) =
          fun y : G => (mulWeightCc ω f y * mulWeight ω φ y⁻¹) *
            weightedCharacterFunctional μ ω φ g := funext fun y => by ring
      rw [hpt, integral_mul_const]
    exact hpull

/-- **Repaired theorem (`main.tex` lines 473–479)**: assuming the normalization `ω 1 = 1` used on
line 482 of the source proof, a continuous `K`-bi-invariant function `φ` is `ω`-spherical iff
`φ 1 = 1` and `f ∗_ω φ` is a scalar multiple of `φ` for every `f ∈ C_c(K \ G / K)`. -/
theorem isWeightedSpherical_iff_apply_one_and_weightedConvFun {K : Subgroup G} [CompactSpace K]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {ω : Weight G}
    (hω1 : ω 1 = 1) (hgp : IsWeightedGelfandPair G K μ ω) {φ : G → ℂ}
    (hφc : Continuous φ) (hφbi : TauCeti.IsBiInvariant K φ) :
    IsWeightedSpherical K μ ω φ ↔
      φ 1 = 1 ∧ ∀ f : C_c(G, ℂ), TauCeti.IsBiInvariant K f →
        ∃ c : ℂ, weightedConvFun μ ω f φ = c • φ := by
  simpa [hω1] using isWeightedSpherical_iff_apply_one_eq_inv_and_weightedConvFun hgp hφc hφbi

/-- Exact-scalar form of the repaired theorem (`main.tex` lines 473–479) assuming `ω 1 = 1`. -/
theorem isWeightedSpherical_iff_apply_one_and_weightedConvFun_character {K : Subgroup G}
    [CompactSpace K] {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {ω : Weight G}
    (hω1 : ω 1 = 1) (hgp : IsWeightedGelfandPair G K μ ω) {φ : G → ℂ}
    (hφc : Continuous φ) (hφbi : TauCeti.IsBiInvariant K φ) :
    IsWeightedSpherical K μ ω φ ↔
      φ 1 = 1 ∧ ∀ f : C_c(G, ℂ), TauCeti.IsBiInvariant K f →
        weightedConvFun μ ω f φ = weightedCharacterFunctional μ ω φ f • φ := by
  rw [isWeightedSpherical_iff_apply_one_and_weightedConvFun hω1 hgp hφc hφbi]
  refine ⟨fun ⟨h1, heigen⟩ => ⟨h1, fun f hf => ?_⟩,
    fun ⟨h1, heigen⟩ => ⟨h1, fun f hf => ⟨weightedCharacterFunctional μ ω φ f, heigen f hf⟩⟩⟩
  obtain ⟨c, hc⟩ := heigen f hf
  have h_at_1 := congrFun hc 1
  rw [weightedConvFun_one_eq_weightedCharacterFunctional, hω1, Complex.ofReal_one, inv_one,
    one_mul, Pi.smul_apply, smul_eq_mul, h1, mul_one] at h_at_1
  rw [h_at_1]; exact hc

private lemma isWeightedGelfandPair_of_commGroup {H : Type*} [CommGroup H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure H) [μ.IsHaarMeasure] [μ.Regular] (ω : Weight H) :
    IsWeightedGelfandPair H ⊥ μ ω := by
  rw [isWeightedGelfandPair_iff]
  refine ⟨Weight.isBiInvariant_iff.mpr fun x k₁ k₂ => by
    have hk₁ : (k₁ : H) = 1 := Subgroup.mem_bot.mp k₁.2
    have hk₂ : (k₂ : H) = 1 := Subgroup.mem_bot.mp k₂.2
    simp [hk₁, hk₂], fun f g => WeightedBiInvariantL1.ext <| by
      simpa using WeightedL1.mul_comm_of_commGroup f.1 g.1⟩

/-- **Erratum 1 counterexample (`(⇒)` direction)**: on `(Multiplicative ℝ, ⊥)` with constant
weight `ω ≡ 2`, the constant function `φ ≡ 1/2` is `ω`-spherical yet `φ 1 = 1/2 ≠ 1`, refuting
the literal unnormalized `(⇒)` implication of `main.tex` lines 473–479. -/
theorem exists_counterexample_spherical_apply_one_without_weight_one :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : LocallyCompactSpace G) (_ : T2Space G) (_ : MeasurableSpace G) (_ : BorelSpace G)
      (K : Subgroup G) (_ : CompactSpace K)
      (μ : Measure G) (_ : μ.IsHaarMeasure) (_ : μ.Regular)
      (ω : Weight G) (_ : IsWeightedGelfandPair G K μ ω) (φ : G → ℂ),
      IsWeightedSpherical K μ ω φ ∧ φ 1 ≠ 1 := by
  let ω : Weight (Multiplicative ℝ) :=
    ⟨fun _ => (2 : ℝ), continuous_const, fun _ => by norm_num⟩
  let μ : Measure (Multiplicative ℝ) := Measure.haar
  have hgp : IsWeightedGelfandPair (Multiplicative ℝ) ⊥ μ ω :=
    isWeightedGelfandPair_of_commGroup μ ω
  let φ : Multiplicative ℝ → ℂ := fun _ => (1 / 2 : ℂ)
  have hφ0 : φ ≠ 0 := fun h => by
    have h1 := congrFun h 1
    norm_num [φ] at h1
  have hsp : IsWeightedSpherical ⊥ μ ω φ := by
    rw [isWeightedSpherical_iff_integral_mul hgp hφ0 continuous_const (TauCeti.isBiInvariant_bot φ)]
    intro x y
    have hmul (z : Multiplicative ℝ) : mulWeight ω φ z = (1 : ℂ) := by
      simp [mulWeight_apply, Complex.real_smul, ω, φ]
    simp_rw [hmul]; simp
  refine ⟨Multiplicative ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ⊥, inferInstance, μ, inferInstance, inferInstance,
    ω, hgp, φ, hsp, ?_⟩
  norm_num [φ]

/-- **Erratum 1 counterexample (`(⇐)` direction)**: on `(Multiplicative ℝ, ⊥)` with constant
weight `ω ≡ 2`, `ψ ≡ 1` satisfies `ψ 1 = 1` and `f ∗_ω ψ = (2 * ∫ f) • ψ` for every `f`, yet
`¬ IsWeightedSpherical ⊥ μ ω ψ`, refuting the literal existential `(⇐)` implication of `main.tex`
lines 473–479. -/
theorem exists_counterexample_conv_eigenfunction_without_weight_one :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : LocallyCompactSpace G) (_ : T2Space G) (_ : MeasurableSpace G) (_ : BorelSpace G)
      (K : Subgroup G) (_ : CompactSpace K)
      (μ : Measure G) (_ : μ.IsHaarMeasure) (_ : μ.Regular)
      (ω : Weight G) (_ : IsWeightedGelfandPair G K μ ω) (ψ : G → ℂ),
      Continuous ψ ∧ TauCeti.IsBiInvariant K ψ ∧ ψ 1 = 1 ∧
        (∀ f : C_c(G, ℂ), TauCeti.IsBiInvariant K f →
          ∃ c : ℂ, weightedConvFun μ ω f ψ = c • ψ) ∧
        ¬ IsWeightedSpherical K μ ω ψ := by
  let ω : Weight (Multiplicative ℝ) :=
    ⟨fun _ => (2 : ℝ), continuous_const, fun _ => by norm_num⟩
  let μ : Measure (Multiplicative ℝ) := Measure.haar
  have hgp : IsWeightedGelfandPair (Multiplicative ℝ) ⊥ μ ω :=
    isWeightedGelfandPair_of_commGroup μ ω
  let ψ : Multiplicative ℝ → ℂ := fun _ => (1 : ℂ)
  refine ⟨Multiplicative ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ⊥, inferInstance, μ, inferInstance, inferInstance,
    ω, hgp, ψ, continuous_const, TauCeti.isBiInvariant_bot ψ, rfl, ?_, ?_⟩
  · intro f _
    refine ⟨2 * ∫ y, f y ∂μ, ?_⟩
    ext x
    rw [weightedConvFun_apply, Pi.smul_apply, smul_eq_mul]
    have hpt : (fun y : Multiplicative ℝ =>
        f y * ψ (y⁻¹ * x) * (ω y * ω (y⁻¹ * x))) = fun y => f y * 4 := by
      ext y; simp only [ω, ψ, Weight.coe_mk, Complex.ofReal_ofNat]; ring
    rw [hpt, integral_mul_const]
    simp only [ω, ψ, Weight.coe_mk]; norm_num; ring
  · intro hsp
    have hfe := (isWeightedSpherical_iff_integral_mul hgp hsp.ne_zero continuous_const
      (TauCeti.isBiInvariant_bot ψ)).mp hsp 1 1
    have hmul (z : Multiplicative ℝ) : mulWeight ω ψ z = (2 : ℂ) := by
      simp [mulWeight_apply, Complex.real_smul, ω, ψ]
    simp_rw [hmul] at hfe
    simp at hfe

end EigenfunctionCharacterization

/-! ### 4. Character Representation (`main.tex` lines 514–536) -/

section CharacterRepresentation

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

private lemma biInvariantProjL1_leftTranslation_left {μ : Measure G} [μ.IsHaarMeasure]
    [μ.Regular] (K : Subgroup G) [CompactSpace K] (k₁ : K) (w : Lp ℂ 1 μ) :
    biInvariantProjL1 μ K ⟨Lp.leftTranslation μ 1 ℂ (k₁ : G) w⟩ =
      biInvariantProjL1 μ K ⟨w⟩ := by
  have hr : rightKAvgLp K (Lp.leftTranslation μ 1 ℂ (k₁ : G) w) =
      Lp.leftTranslation μ 1 ℂ (k₁ : G) (rightKAvgLp K w) := by
    have hc : Continuous fun k : K => Lp.rightTranslation μ 1 ℂ (k : G) w :=
      (Lp.continuous_rightTranslation_apply ENNReal.one_ne_top w).comp continuous_subtype_val
    let L := (Lp.leftTranslation μ 1 ℂ (E := ℂ) (k₁ : G)).toLinearIsometry.toContinuousLinearMap
    change rightKAvgLp K (Lp.leftTranslation μ 1 ℂ (k₁ : G) w) = L (rightKAvgLp K w)
    have hL : L (rightKAvgLp K w) =
        ∫ k : K, L (Lp.rightTranslation μ 1 ℂ (k : G) w) ∂haarProb K :=
      (L.integral_comp_comm (TauCeti.integrable_continuousMap K ⟨_, hc⟩)).symm
    rw [hL]
    change (∫ k : K, Lp.rightTranslation μ 1 ℂ (k : G) (Lp.leftTranslation μ 1 ℂ (k₁ : G) w)
        ∂haarProb K) = _
    exact integral_congr_ae (.of_forall fun k => (Lp.leftTranslation_rightTranslation _ _ w).symm)
  have hl (z : Lp ℂ 1 μ) :
      leftKAvgLp K (Lp.leftTranslation μ 1 ℂ (k₁ : G) z) = leftKAvgLp K z := by
    change (∫ k : K, Lp.leftTranslation μ 1 ℂ (k : G)
        (Lp.leftTranslation μ 1 ℂ (k₁ : G) z) ∂haarProb K) =
      ∫ k : K, Lp.leftTranslation μ 1 ℂ (k : G) z ∂haarProb K
    have hpt : (fun k : K => Lp.leftTranslation μ 1 ℂ (k : G)
        (Lp.leftTranslation μ 1 ℂ (k₁ : G) z)) =
        fun k : K => Lp.leftTranslation μ 1 ℂ (((k * k₁ : K) : G)) z := by
      ext k
      rw [Subgroup.coe_mul, map_mul]; rfl
    rw [hpt]
    exact integral_mul_right_eq_self (fun k : K => Lp.leftTranslation μ 1 ℂ (k : G) z) k₁
  apply GroupL1.ext
  change leftKAvgLp K (rightKAvgLp K (Lp.leftTranslation μ 1 ℂ (k₁ : G) w)) =
    leftKAvgLp K (rightKAvgLp K w)
  rw [hr, hl]

/-- **Theorem (Section 3.2, character representation)**: every nonzero nonunital `ℂ`-algebra
character `χ : WeightedBiInvariantL1 μ K ω →ₙₐ[ℂ] ℂ` arises from a bounded continuous
`ω`-spherical function `φ ∈ S^b_ω(G, K)` via
`χ f = ∫ x, 𝓜_ω(f)(x) * 𝓜_ω(φ)(x⁻¹) ∂μ`. -/
theorem exists_boundedWeightedSpherical_of_character {K : Subgroup G} [CompactSpace K]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {ω : Weight G}
    (hgp : IsWeightedGelfandPair G K μ ω)
    (χ : WeightedBiInvariantL1 μ K ω →ₙₐ[ℂ] ℂ) (hχ : χ ≠ 0) :
    ∃ φ : BoundedWeightedSpherical K μ ω,
      ∀ f : WeightedBiInvariantL1 μ K ω,
        χ f = ∫ x, mulWeight ω (f.toWeightedL1 : G → ℂ) x * mulWeight ω φ x⁻¹ ∂μ := by
  let χ₀ : BiInvariantL1 μ K →ₙₐ[ℂ] ℂ :=
    χ.comp (WeightedBiInvariantL1.mulWeightBiInvariantAlgHomInv μ K ω)
  have hχ₀ : χ₀ ≠ 0 := by
    intro h0
    apply hχ; ext f
    have := DFunLike.congr_fun h0 (WeightedBiInvariantL1.mulWeightBiInvariantLI μ K ω f)
    simpa [χ₀, (WeightedBiInvariantL1.mulWeightBiInvariantLI μ K ω).symm_apply_apply] using this
  have hex_v₀ : ∃ v₀ : BiInvariantL1 μ K, χ₀ v₀ ≠ 0 := by
    by_contra! hall
    apply hχ₀; ext v; exact hall v
  obtain ⟨v₀, hv₀⟩ := hex_v₀
  let v₁ : BiInvariantL1 μ K := (χ₀ v₀)⁻¹ • v₀
  have hv₁ : χ₀ v₁ = 1 := by
    change χ₀ ((χ₀ v₀)⁻¹ • v₀) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv₀]
  let P : Lp ℂ 1 μ →L[ℂ] GroupL1 μ :=
    (biInvariantProjL1 μ K).comp (GroupL1.toLpLI μ).symm.toLinearIsometry.toContinuousLinearMap
  let Q : Lp ℂ 1 μ →L[ℂ] BiInvariantL1 μ K :=
    LinearMap.mkContinuous
      { toFun w := ⟨P w, biInvariantProjL1_mem K _⟩
        map_add' w₁ w₂ := BiInvariantL1.ext (map_add P w₁ w₂)
        map_smul' c w := BiInvariantL1.ext (map_smul P c w) }
      1 fun w => by
        rw [one_mul]
        change ‖P w‖ ≤ ‖w‖
        have hle := (biInvariantProjL1 μ K).le_of_opNorm_le
          (norm_biInvariantProjL1_le_one K) ((GroupL1.toLpLI μ).symm w)
        simpa [one_mul, GroupL1.norm_def, P] using hle
  let χ₀_clm : BiInvariantL1 μ K →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := χ₀, map_add' := map_add χ₀, map_smul' := map_smul χ₀ }
      1 fun v => by
        simpa [one_mul] using NonUnitalAlgHom.norm_apply_le_self χ₀ v
  let L : Lp ℂ 1 μ →L[ℂ] ℂ := χ₀_clm.comp Q
  have hLw (w : BiInvariantL1 μ K) : L w.toGroupL1.toLp = χ₀ w := by
    have hQw : Q w.toGroupL1.toLp = w := by
      apply BiInvariantL1.ext
      change biInvariantProjL1 μ K ((GroupL1.toLpLI μ).symm w.toGroupL1.toLp) = w.toGroupL1
      rw [GroupL1.toLpLI_symm_apply, GroupL1.mk_toLp, biInvariantProjL1_eq_self K w.mem_subalgebra]
    rw [ContinuousLinearMap.comp_apply, hQw]; rfl
  have hL_norm (w : Lp ℂ 1 μ) : ‖L w‖ ≤ ‖w‖ := by
    have hQ : ‖Q‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    have h2 : ‖χ₀ (Q w)‖ ≤ ‖Q w‖ := NonUnitalAlgHom.norm_apply_le_self χ₀ (Q w)
    have h3 : ‖Q w‖ ≤ 1 * ‖w‖ :=
      (Q.le_opNorm w).trans (mul_le_mul_of_nonneg_right hQ (norm_nonneg w))
    change ‖χ₀_clm (Q w)‖ ≤ ‖w‖
    exact h2.trans (by simpa using h3)
  let Ψ : G → ℂ := fun y => L (Lp.leftTranslation μ 1 ℂ y v₁.toGroupL1.toLp)
  have hΨc : Continuous Ψ :=
    L.continuous.comp (Lp.continuous_leftTranslation_apply ENNReal.one_ne_top v₁.toGroupL1.toLp)
  have hΨ_norm (y : G) : ‖Ψ y‖ ≤ ‖v₁‖ := by
    refine (hL_norm _).trans ?_
    rw [LinearIsometryEquiv.norm_map]; rfl
  have hΨ_one : Ψ 1 = 1 := by
    have h1 : Lp.leftTranslation μ 1 ℂ (1 : G) v₁.toGroupL1.toLp = v₁.toGroupL1.toLp := by
      rw [map_one]; rfl
    dsimp only [Ψ]; rw [h1, hLw v₁, hv₁]
  have hΨ_bi : TauCeti.IsBiInvariant K Ψ := by
    rw [TauCeti.isBiInvariant_iff]
    intro y k₁ k₂
    dsimp only [Ψ]
    have hL2 : Lp.leftTranslation μ 1 ℂ (k₂ : G) v₁.toGroupL1.toLp = v₁.toGroupL1.toLp :=
      ((mem_biInvariantSubalgebra_iff_left_right K v₁.toGroupL1).mp v₁.mem_subalgebra).1 k₂
    have hmul : Lp.leftTranslation μ 1 ℂ ((k₁ : G) * y * (k₂ : G)) v₁.toGroupL1.toLp =
        Lp.leftTranslation μ 1 ℂ (k₁ : G)
          (Lp.leftTranslation μ 1 ℂ y (Lp.leftTranslation μ 1 ℂ (k₂ : G) v₁.toGroupL1.toLp)) := by
      rw [map_mul, map_mul]; rfl
    rw [hmul, hL2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    congr 1; apply BiInvariantL1.ext
    exact biInvariantProjL1_leftTranslation_left K k₁
      (Lp.leftTranslation μ 1 ℂ y v₁.toGroupL1.toLp)
  have hχ₀_eq (v : BiInvariantL1 μ K) : χ₀ v = ∫ y, v.toGroupL1.toLp y * Ψ y ∂μ := by
    have hvmul : χ₀ v = χ₀ (v * v₁) := by rw [map_mul, hv₁, mul_one]
    rw [hvmul, ← hLw (v * v₁), BiInvariantL1.toGroupL1_mul, GroupL1.toLp_mul,
      Lp.convolutionL_apply]
    have hint := Lp.integrable_smul_leftTranslation ENNReal.one_ne_top
      (L1.integrable_coeFn v.toGroupL1.toLp) v₁.toGroupL1.toLp
    rw [← L.integral_comp_comm hint]
    refine integral_congr_ae (.of_forall fun y => ?_)
    change L (v.toGroupL1.toLp y • Lp.leftTranslation μ 1 ℂ y v₁.toGroupL1.toLp) =
      v.toGroupL1.toLp y * Ψ y
    rw [map_smul, smul_eq_mul]
  let φ_fun : G → ℂ := divWeight ω (fun x => Ψ x⁻¹)
  have hω : ω.IsBiInvariant K := hgp.isBiInvariant_weight
  have hmul_φ (x : G) : mulWeight ω φ_fun x = Ψ x⁻¹ := by
    simp only [φ_fun, mulWeight_apply, divWeight_apply, smul_smul, mul_inv_cancel₀ (ω.ne_zero x),
      one_smul]
  have hχ_eq (f : WeightedBiInvariantL1 μ K ω) :
      χ f = ∫ x, mulWeight ω (f.toWeightedL1 : G → ℂ) x * mulWeight ω φ_fun x⁻¹ ∂μ := by
    let v : BiInvariantL1 μ K := WeightedBiInvariantL1.mulWeightBiInvariantLI μ K ω f
    have hfv : χ f = χ₀ v := by
      dsimp [χ₀, v]
      exact congrArg χ
        ((WeightedBiInvariantL1.mulWeightBiInvariantLI μ K ω).symm_apply_apply f).symm
    rw [hfv, hχ₀_eq v]
    refine integral_congr_ae ?_
    filter_upwards [WeightedL1.coeFn_mulWeightLI f.toWeightedL1] with x hx
    change (WeightedL1.mulWeightLI μ ω f.toWeightedL1 : G → ℂ) x * Ψ x = _
    rw [hx, hmul_φ x⁻¹, inv_inv]
  have hφ0 : φ_fun ≠ 0 := by
    intro h0
    have h1 := congrArg (mulWeight ω ·) h0
    rw [mulWeight_zero] at h1
    have h1' := congrArg (fun f : G → ℂ => f 1) h1
    rw [hmul_φ 1, inv_one, hΨ_one] at h1'
    exact one_ne_zero h1'
  have hφc : Continuous φ_fun := continuous_divWeight (hΨc.comp continuous_inv)
  have hφbi : TauCeti.IsBiInvariant K φ_fun :=
    (isBiInvariant_divWeight_iff (E := ℂ) hω).2 hΨ_bi.comp_inv
  have hφ_mult : ∀ f g : C_c(G, ℂ), TauCeti.IsBiInvariant K f → TauCeti.IsBiInvariant K g →
      weightedCharacterFunctional μ ω φ_fun (weightedConvCc μ ω f g) =
        weightedCharacterFunctional μ ω φ_fun f *
          weightedCharacterFunctional μ ω φ_fun g := by
    intro f g hf hg
    let fw : WeightedBiInvariantL1 μ K ω :=
      ⟨WeightedL1.ccToWeightedL1 μ ω f,
        (ccToWeightedL1_mem_weightedBiInvariantSubalgebra_iff K hω f).2 hf⟩
    let gw : WeightedBiInvariantL1 μ K ω :=
      ⟨WeightedL1.ccToWeightedL1 μ ω g,
        (ccToWeightedL1_mem_weightedBiInvariantSubalgebra_iff K hω g).2 hg⟩
    have hcc (u : C_c(G, ℂ)) (hu : TauCeti.IsBiInvariant K u) :
        χ ⟨WeightedL1.ccToWeightedL1 μ ω u,
            (ccToWeightedL1_mem_weightedBiInvariantSubalgebra_iff K hω u).2 hu⟩ =
          weightedCharacterFunctional μ ω φ_fun u := by
      rw [hχ_eq, weightedCharacterFunctional_def]
      refine integral_congr_ae ?_
      filter_upwards [WeightedL1.coeFn_ccToWeightedL1 (μ := μ) (ω := ω) u] with x hx
      simp only [mulWeight_apply]; rw [hx]
    have hconv_mem : WeightedL1.ccToWeightedL1 μ ω (weightedConvCc μ ω f g) ∈
        weightedBiInvariantSubalgebra μ K ω :=
      (ccToWeightedL1_mem_weightedBiInvariantSubalgebra_iff K hω _).2
        (isBiInvariant_weightedConvCc μ hω hf hg)
    have hmul_eq : fw * gw =
        ⟨WeightedL1.ccToWeightedL1 μ ω (weightedConvCc μ ω f g), hconv_mem⟩ :=
      WeightedBiInvariantL1.ext (WeightedL1.ccToWeightedL1_mul f g).symm
    have hmult := map_mul χ fw gw
    rw [hmul_eq, hcc _ (isBiInvariant_weightedConvCc μ hω hf hg), hcc f hf, hcc g hg] at hmult
    exact hmult
  have hφ_bd : IsBoundedWeightedSpherical K μ ω φ_fun :=
    ⟨⟨hφ0, hφc, hφbi, hφ_mult⟩, ‖v₁‖, fun x => by rw [hmul_φ]; exact hΨ_norm x⁻¹⟩
  exact ⟨⟨φ_fun, hφ_bd⟩, hχ_eq⟩

end CharacterRepresentation

/-! ### 5. Weighted Spherical Fourier Transform, Convolution Theorem, and Injectivity -/

section WeightedSphericalFourierTransform

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- **Definition (Weighted spherical Fourier transform)**: for `f ∈ 𝓛¹_ω(K \ G / K)` and
`φ ∈ S^b_ω(G, K)`, `𝓕^ω(f)(φ) = ∫ x, 𝓜_ω f(x) * 𝓜_ω φ(x⁻¹) ∂μ`. -/
def weightedSphericalFourier {K : Subgroup G} {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {ω : Weight G} (f : WeightedBiInvariantL1 μ K ω)
    (φ : BoundedWeightedSpherical K μ ω) : ℂ :=
  ∫ x, mulWeight ω (f.toWeightedL1 : G → ℂ) x * mulWeight ω φ x⁻¹ ∂μ

lemma weightedSphericalFourier_def {K : Subgroup G} {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {ω : Weight G} (f : WeightedBiInvariantL1 μ K ω)
    (φ : BoundedWeightedSpherical K μ ω) :
    weightedSphericalFourier f φ =
      ∫ x, mulWeight ω (f.toWeightedL1 : G → ℂ) x * mulWeight ω φ x⁻¹ ∂μ := rfl

lemma integrable_mulWeight_mul_boundedWeightedSpherical {K : Subgroup G} {μ : Measure G}
    [μ.IsHaarMeasure] [μ.Regular] {ω : Weight G} (f : WeightedBiInvariantL1 μ K ω)
    (φ : BoundedWeightedSpherical K μ ω) :
    Integrable (fun x => mulWeight ω (f.toWeightedL1 : G → ℂ) x * mulWeight ω φ x⁻¹) μ := by
  obtain ⟨C, -, hC⟩ := φ.exists_nonneg_norm_mulWeight_le
  exact f.toWeightedL1.integrable_mulWeight_coeFn.mul_bdd
    ((continuous_mulWeight φ.continuous).comp continuous_inv).aestronglyMeasurable
    (.of_forall fun x => hC x⁻¹)

theorem weightedSphericalFourier_ccToWeightedL1 {K : Subgroup G} [CompactSpace K]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {ω : Weight G} (hω : ω.IsBiInvariant K)
    {u : C_c(G, ℂ)} (hu : TauCeti.IsBiInvariant K u) (φ : BoundedWeightedSpherical K μ ω) :
    weightedSphericalFourier
        (⟨WeightedL1.ccToWeightedL1 μ ω u,
          (ccToWeightedL1_mem_weightedBiInvariantSubalgebra_iff K hω u).2 hu⟩ :
          WeightedBiInvariantL1 μ K ω) φ =
      weightedCharacterFunctional μ ω φ u := by
  rw [weightedSphericalFourier_def, weightedCharacterFunctional_def]
  refine integral_congr_ae ?_
  filter_upwards [WeightedL1.coeFn_ccToWeightedL1 (μ := μ) (ω := ω) u] with x hx
  simp only [mulWeight_apply]; rw [hx]

@[simp]
theorem weightedSphericalFourier_zero {K : Subgroup G} {μ : Measure G} [μ.IsHaarMeasure]
    [μ.Regular] {ω : Weight G} :
    weightedSphericalFourier (K := K) (μ := μ) (ω := ω) 0 = 0 := by
  ext φ; rw [weightedSphericalFourier_def, Pi.zero_apply]
  have hae : (fun x : G => mulWeight ω ((0 : WeightedBiInvariantL1 μ K ω).toWeightedL1 : G → ℂ) x *
      mulWeight ω φ x⁻¹) =ᵐ[μ] fun _ => (0 : ℂ) := by
    filter_upwards [WeightedL1.coeFn_mulWeightLI (μ := μ) (ω := ω) 0,
      Lp.coeFn_zero ℂ 1 μ] with x hx hz
    have h0 : WeightedL1.mulWeightLI μ ω (0 : WeightedL1 μ ω) = 0 := map_zero _
    rw [h0] at hx
    rw [WeightedBiInvariantL1.toWeightedL1_zero, ← hx, hz, Pi.zero_apply, zero_mul]
  rw [integral_congr_ae hae, integral_zero]

theorem weightedSphericalFourier_add {K : Subgroup G} {μ : Measure G} [μ.IsHaarMeasure]
    [μ.Regular] {ω : Weight G} (f g : WeightedBiInvariantL1 μ K ω) :
    weightedSphericalFourier (f + g) =
      weightedSphericalFourier f + weightedSphericalFourier g := by
  ext φ; rw [weightedSphericalFourier_def, Pi.add_apply, weightedSphericalFourier_def,
    weightedSphericalFourier_def, ← integral_add
      (integrable_mulWeight_mul_boundedWeightedSpherical f φ)
      (integrable_mulWeight_mul_boundedWeightedSpherical g φ)]
  refine integral_congr_ae ?_
  have hae := (ae_eq_weightedMeasure_iff μ ω).1
    (Lp.coeFn_add f.toWeightedL1.toLp g.toWeightedL1.toLp)
  filter_upwards [hae] with x hx
  have hpt : ((f.toWeightedL1 + g.toWeightedL1 : WeightedL1 μ ω) : G → ℂ) x =
      (f.toWeightedL1 : G → ℂ) x + (g.toWeightedL1 : G → ℂ) x := hx
  change mulWeight ω ((f.toWeightedL1 + g.toWeightedL1 : WeightedL1 μ ω) : G → ℂ) x *
      mulWeight ω φ x⁻¹ =
    mulWeight ω (f.toWeightedL1 : G → ℂ) x * mulWeight ω φ x⁻¹ +
      mulWeight ω (g.toWeightedL1 : G → ℂ) x * mulWeight ω φ x⁻¹
  simp only [mulWeight_apply, Complex.real_smul]; rw [hpt]; ring

theorem weightedSphericalFourier_smul {K : Subgroup G} {μ : Measure G} [μ.IsHaarMeasure]
    [μ.Regular] {ω : Weight G} (c : ℂ) (f : WeightedBiInvariantL1 μ K ω) :
    weightedSphericalFourier (c • f) = c • weightedSphericalFourier f := by
  ext φ; rw [weightedSphericalFourier_def, Pi.smul_apply, smul_eq_mul,
    weightedSphericalFourier_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  have hae := (ae_eq_weightedMeasure_iff μ ω).1
    (Lp.coeFn_smul c f.toWeightedL1.toLp)
  filter_upwards [hae] with x hx
  have hpt : ((c • f.toWeightedL1 : WeightedL1 μ ω) : G → ℂ) x =
      c * (f.toWeightedL1 : G → ℂ) x := hx
  change mulWeight ω ((c • f.toWeightedL1 : WeightedL1 μ ω) : G → ℂ) x *
      mulWeight ω φ x⁻¹ =
    c * (mulWeight ω (f.toWeightedL1 : G → ℂ) x * mulWeight ω φ x⁻¹)
  simp only [mulWeight_apply, Complex.real_smul]; rw [hpt]; ring

theorem weightedSphericalFourier_sub {K : Subgroup G} {μ : Measure G} [μ.IsHaarMeasure]
    [μ.Regular] {ω : Weight G} (f g : WeightedBiInvariantL1 μ K ω) :
    weightedSphericalFourier (f - g) =
      weightedSphericalFourier f - weightedSphericalFourier g := by
  rw [sub_eq_add_neg, weightedSphericalFourier_add, show -g = (-1 : ℂ) • g by simp,
    weightedSphericalFourier_smul, neg_one_smul, ← sub_eq_add_neg]

theorem norm_weightedSphericalFourier_apply_le {K : Subgroup G} {μ : Measure G} [μ.IsHaarMeasure]
    [μ.Regular] {ω : Weight G} (f : WeightedBiInvariantL1 μ K ω)
    (φ : BoundedWeightedSpherical K μ ω) {C : ℝ} (hC : ∀ x : G, ‖mulWeight ω φ x‖ ≤ C) :
    ‖weightedSphericalFourier f φ‖ ≤ C * ‖f‖ := by
  have hi_C : Integrable (fun x => C * ‖mulWeight ω (f.toWeightedL1 : G → ℂ) x‖) μ :=
    f.toWeightedL1.integrable_mulWeight_coeFn.norm.const_mul C
  have hnorm_f : ‖f‖ = ∫ x, ‖mulWeight ω (f.toWeightedL1 : G → ℂ) x‖ ∂μ := by
    rw [WeightedBiInvariantL1.norm_def, WeightedL1.norm_eq_integral_mul_weight]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [mulWeight_apply, norm_smul, Real.norm_of_nonneg (ω.nonneg x), mul_comm]
  calc ‖weightedSphericalFourier f φ‖
      ≤ ∫ x, ‖mulWeight ω (f.toWeightedL1 : G → ℂ) x * mulWeight ω φ x⁻¹‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x, C * ‖mulWeight ω (f.toWeightedL1 : G → ℂ) x‖ ∂μ := by
        refine integral_mono (integrable_mulWeight_mul_boundedWeightedSpherical f φ).norm hi_C
          fun x => ?_
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hC x⁻¹) (norm_nonneg _)
    _ = C * ‖f‖ := by rw [integral_const_mul, ← hnorm_f]

/-- Evaluation at a fixed `φ ∈ S^b_ω(G, K)` as a continuous `ℂ`-linear functional on
`WeightedBiInvariantL1 μ K ω`. -/
def weightedSphericalFourierCLM {K : Subgroup G} {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {ω : Weight G} (φ : BoundedWeightedSpherical K μ ω) :
    WeightedBiInvariantL1 μ K ω →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun f := weightedSphericalFourier f φ
      map_add' f g := by rw [weightedSphericalFourier_add, Pi.add_apply]
      map_smul' c f := by rw [weightedSphericalFourier_smul, Pi.smul_apply, RingHom.id_apply] }
    (Classical.choose φ.exists_nonneg_norm_mulWeight_le)
    fun f => norm_weightedSphericalFourier_apply_le f φ
      (Classical.choose_spec φ.exists_nonneg_norm_mulWeight_le).2

@[simp]
theorem weightedSphericalFourierCLM_apply {K : Subgroup G} {μ : Measure G} [μ.IsHaarMeasure]
    [μ.Regular] {ω : Weight G} (φ : BoundedWeightedSpherical K μ ω)
    (f : WeightedBiInvariantL1 μ K ω) :
    weightedSphericalFourierCLM φ f = weightedSphericalFourier f φ := rfl

/-- **Theorem**: the weighted spherical Fourier transform sends weighted
convolution to pointwise multiplication on `WeightedBiInvariantL1 μ K ω`. -/
theorem weightedSphericalFourier_mul {K : Subgroup G} [CompactSpace K]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {ω : Weight G}
    (hω : ω.IsBiInvariant K) (f g : WeightedBiInvariantL1 μ K ω) :
    weightedSphericalFourier (f * g) = weightedSphericalFourier f * weightedSphericalFourier g := by
  ext φ
  let S : Set (WeightedBiInvariantL1 μ K ω) :=
    {u : WeightedBiInvariantL1 μ K ω |
      ∃ ψ : C_c(G, ℂ), TauCeti.IsBiInvariant K ψ ∧
        u.toWeightedL1 = WeightedL1.ccToWeightedL1 μ ω ψ}
  have hS : Dense S := dense_ccToWeightedL1_biInvariant K hω
  have hcL : Continuous fun p : WeightedBiInvariantL1 μ K ω × WeightedBiInvariantL1 μ K ω =>
      weightedSphericalFourier (p.1 * p.2) φ :=
    (weightedSphericalFourierCLM φ).continuous.comp continuous_mul
  have hcR : Continuous fun p : WeightedBiInvariantL1 μ K ω × WeightedBiInvariantL1 μ K ω =>
      weightedSphericalFourier p.1 φ * weightedSphericalFourier p.2 φ :=
    ((weightedSphericalFourierCLM φ).continuous.comp continuous_fst).mul
      ((weightedSphericalFourierCLM φ).continuous.comp continuous_snd)
  have hpair : ∀ p ∈ S ×ˢ S,
      weightedSphericalFourier (p.1 * p.2) φ =
        weightedSphericalFourier p.1 φ * weightedSphericalFourier p.2 φ := by
    rintro ⟨u, v⟩ ⟨⟨ψ₁, hψ₁, h1⟩, ⟨ψ₂, hψ₂, h2⟩⟩
    have hu : u = ⟨WeightedL1.ccToWeightedL1 μ ω ψ₁,
        (ccToWeightedL1_mem_weightedBiInvariantSubalgebra_iff K hω ψ₁).2 hψ₁⟩ :=
      WeightedBiInvariantL1.ext h1
    have hv : v = ⟨WeightedL1.ccToWeightedL1 μ ω ψ₂,
        (ccToWeightedL1_mem_weightedBiInvariantSubalgebra_iff K hω ψ₂).2 hψ₂⟩ :=
      WeightedBiInvariantL1.ext h2
    have hconv_bi : TauCeti.IsBiInvariant K (weightedConvCc μ ω ψ₁ ψ₂) :=
      isBiInvariant_weightedConvCc μ hω hψ₁ hψ₂
    have huv : u * v = ⟨WeightedL1.ccToWeightedL1 μ ω (weightedConvCc μ ω ψ₁ ψ₂),
        (ccToWeightedL1_mem_weightedBiInvariantSubalgebra_iff K hω _).2 hconv_bi⟩ := by
      rw [hu, hv]; exact WeightedBiInvariantL1.ext (WeightedL1.ccToWeightedL1_mul ψ₁ ψ₂).symm
    rw [huv, hu, hv, weightedSphericalFourier_ccToWeightedL1 hω hconv_bi,
      weightedSphericalFourier_ccToWeightedL1 hω hψ₁,
      weightedSphericalFourier_ccToWeightedL1 hω hψ₂,
      φ.isWeightedSpherical.map_weightedConvCc hψ₁ hψ₂]
  exact congrFun (Continuous.ext_on (hS.prod hS) hcL hcR hpair) (f, g)

/-- Bundle `f ↦ weightedSphericalFourier f` as a nonunital `ℂ`-algebra homomorphism when `ω` is
`K`-bi-invariant. -/
def weightedSphericalFourierHom {K : Subgroup G} [CompactSpace K] {μ : Measure G}
    [μ.IsHaarMeasure] [μ.Regular] {ω : Weight G} (hω : ω.IsBiInvariant K) :
    WeightedBiInvariantL1 μ K ω →ₙₐ[ℂ] (BoundedWeightedSpherical K μ ω → ℂ) where
  toFun := weightedSphericalFourier
  map_zero' := weightedSphericalFourier_zero
  map_add' := weightedSphericalFourier_add
  map_smul' := weightedSphericalFourier_smul
  map_mul' := weightedSphericalFourier_mul hω

@[simp]
theorem weightedSphericalFourierHom_apply {K : Subgroup G} [CompactSpace K] {μ : Measure G}
    [μ.IsHaarMeasure] [μ.Regular] {ω : Weight G} (hω : ω.IsBiInvariant K)
    (f : WeightedBiInvariantL1 μ K ω) (φ : BoundedWeightedSpherical K μ ω) :
    weightedSphericalFourierHom hω f φ = weightedSphericalFourier f φ := rfl

/-- Evaluation of `weightedSphericalFourier` at `φ ∈ S^b_ω(G, K)` as a nonunital `ℂ`-algebra
character of `WeightedBiInvariantL1 μ K ω`. -/
def boundedWeightedSphericalToCharacter {K : Subgroup G} [CompactSpace K] {μ : Measure G}
    [μ.IsHaarMeasure] [μ.Regular] {ω : Weight G} (hω : ω.IsBiInvariant K)
    (φ : BoundedWeightedSpherical K μ ω) :
    WeightedBiInvariantL1 μ K ω →ₙₐ[ℂ] ℂ where
  toFun f := weightedSphericalFourier f φ
  map_zero' := by simp
  map_add' f g := by rw [weightedSphericalFourier_add, Pi.add_apply]
  map_smul' c f := by
    simp only [weightedSphericalFourier_smul, Pi.smul_apply, smul_eq_mul, MonoidHom.id_apply]
  map_mul' f g := by rw [weightedSphericalFourier_mul hω, Pi.mul_apply]

@[simp]
theorem boundedWeightedSphericalToCharacter_apply {K : Subgroup G} [CompactSpace K]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {ω : Weight G} (hω : ω.IsBiInvariant K)
    (φ : BoundedWeightedSpherical K μ ω) (f : WeightedBiInvariantL1 μ K ω) :
    boundedWeightedSphericalToCharacter hω φ f = weightedSphericalFourier f φ := rfl

/-- Exact kernel characterization: for a weighted Gelfand pair `(G, K, ω)`, `𝓕^ω(f) = 0` iff
`f` lies in the nonunital Jacobson radical of `𝓛¹_ω(K \ G / K)`. -/
theorem weightedSphericalFourier_eq_zero_iff_mem_nonUnitalJacobson {K : Subgroup G} [CompactSpace K]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {ω : Weight G}
    (hgp : IsWeightedGelfandPair G K μ ω) (f : WeightedBiInvariantL1 μ K ω) :
    weightedSphericalFourier f = 0 ↔
      f ∈ TauCeti.nonUnitalJacobson ℂ (WeightedBiInvariantL1 μ K ω) := by
  let instComm : NonUnitalNormedCommRing (WeightedBiInvariantL1 μ K ω) :=
    { (inferInstance : NonUnitalNormedRing (WeightedBiInvariantL1 μ K ω)) with
      mul_comm := hgp.mul_comm }
  rw [@TauCeti.mem_nonUnitalJacobson_iff_forall_nonUnitalAlgHom_apply_eq_zero _
    instComm _ _ _ _ f]
  constructor
  · intro hf χ
    by_cases hχ : χ = 0
    · simp [hχ]
    · obtain ⟨φ, hφ⟩ := exists_boundedWeightedSpherical_of_character hgp χ hχ
      rw [hφ f]
      exact congrFun hf φ
  · intro hchars
    ext φ
    exact hchars (boundedWeightedSphericalToCharacter hgp.isBiInvariant_weight φ)

/-- **Theorem (`\label{injective}`, injectivity)**: for any weighted Gelfand pair `(G, K, ω)`,
the weighted spherical Fourier transform `weightedSphericalFourier` is injective on
`WeightedBiInvariantL1 μ K ω`. -/
theorem weightedSphericalFourier_injective {K : Subgroup G} [CompactSpace K]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {ω : Weight G}
    (hgp : IsWeightedGelfandPair G K μ ω) :
    Function.Injective (weightedSphericalFourier (K := K) (μ := μ) (ω := ω)) := by
  let F : WeightedBiInvariantL1 μ K ω →+ (BoundedWeightedSpherical K μ ω → ℂ) :=
    ⟨⟨weightedSphericalFourier, weightedSphericalFourier_zero⟩, weightedSphericalFourier_add⟩
  change Function.Injective F
  rw [← AddMonoidHom.ker_eq_bot_iff F, AddSubgroup.eq_bot_iff_forall]
  intro f hf
  by_contra hne
  let u : BiInvariantL1 μ K := WeightedBiInvariantL1.mulWeightBiInvariantLI μ K ω f
  have hu : u ≠ 0 := fun h0 => hne <|
    (WeightedBiInvariantL1.mulWeightBiInvariantLI μ K ω).injective (by simpa [u] using h0)
  obtain ⟨χ₀, hχ₀⟩ := exists_character_apply_ne_zero_of_ne_zero hgp.isClassicalGelfandPair hu
  let χ : WeightedBiInvariantL1 μ K ω →ₙₐ[ℂ] ℂ :=
    χ₀.comp (WeightedBiInvariantL1.mulWeightBiInvariantAlgHom μ K ω)
  have hχf : χ f ≠ 0 := by simpa [χ, u] using hχ₀
  have hχ : χ ≠ 0 := fun h0 => hχf (by simp [h0])
  obtain ⟨φ, hφ⟩ := exists_boundedWeightedSpherical_of_character hgp χ hχ
  have hzero : weightedSphericalFourier f φ = 0 := congrFun hf φ
  exact hχf ((hφ f).trans hzero)

/-- **Theorem (`\label{injective}`, equivalence with semisimplicity)**: for a weighted Gelfand
pair `(G, K, ω)`, injectivity of the weighted spherical Fourier transform `𝓕^ω` is equivalent to
semisimplicity of the Banach algebra `𝓛¹_ω(K \ G / K)` (`nonUnitalJacobson = ⊥`). -/
theorem weightedSphericalFourier_injective_iff_semisimple {K : Subgroup G} [CompactSpace K]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {ω : Weight G}
    (hgp : IsWeightedGelfandPair G K μ ω) :
    Function.Injective (weightedSphericalFourier (K := K) (μ := μ) (ω := ω)) ↔
      TauCeti.nonUnitalJacobson ℂ (WeightedBiInvariantL1 μ K ω) = ⊥ := by
  let F : WeightedBiInvariantL1 μ K ω →+ (BoundedWeightedSpherical K μ ω → ℂ) :=
    ⟨⟨weightedSphericalFourier, weightedSphericalFourier_zero⟩, weightedSphericalFourier_add⟩
  change Function.Injective F ↔ _
  rw [← AddMonoidHom.ker_eq_bot_iff F, AddSubgroup.eq_bot_iff_forall, eq_bot_iff]
  refine ⟨fun hinj f hf => by
      rw [TwoSidedIdeal.mem_bot]
      exact hinj f ((weightedSphericalFourier_eq_zero_iff_mem_nonUnitalJacobson hgp f).mpr hf),
    fun hbot f hf => by
      have hb := hbot ((weightedSphericalFourier_eq_zero_iff_mem_nonUnitalJacobson hgp f).mp hf)
      rwa [TwoSidedIdeal.mem_bot] at hb⟩

/-- **Theorem (`\label{injective}`, semisimplicity)**: for any weighted Gelfand pair
`(G, K, ω)`, the weighted Banach convolution algebra `WeightedBiInvariantL1 μ K ω` is
semisimple (`TauCeti.nonUnitalJacobson ℂ (WeightedBiInvariantL1 μ K ω) = ⊥`). -/
theorem nonUnitalJacobson_weightedBiInvariantL1_eq_bot {K : Subgroup G} [CompactSpace K]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {ω : Weight G}
    (hgp : IsWeightedGelfandPair G K μ ω) :
    TauCeti.nonUnitalJacobson ℂ (WeightedBiInvariantL1 μ K ω) = ⊥ :=
  (weightedSphericalFourier_injective_iff_semisimple hgp).mp
    (weightedSphericalFourier_injective hgp)

end WeightedSphericalFourierTransform

end Papers.arxiv_2406_03613
