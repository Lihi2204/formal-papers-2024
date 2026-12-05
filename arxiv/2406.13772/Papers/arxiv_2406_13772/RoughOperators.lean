module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cong Hoang, Kabe Moen, Carlos Pérez, "A new
   look at subrepresentation formulas", arXiv:2406.13772 (v1), https://arxiv.org/abs/2406.13772.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.LorentzSpace
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Papers.arxiv_2406_13772.Operators

import PaperLib.MeasureTheory.Function.CalderonNormability
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Integral.Average

/-!
# Rough Singular Integral Truncations and Dyadic-Holes Estimates

This module formalizes the maximal rough singular integral operator $T^\star_\Omega f$, its polar
coordinate weak-$L^p$ and dyadic cancellation estimates, and the dyadic-holes telescoping and
Muckenhoupt $A_1$ shell-to-potential bounds studied in Cong Hoang, Kabe Moen, and Carlos Pérez,
*"A new look at subrepresentation formulas"*, `arXiv:2406.13772v1`, under standard Lean axioms:

1. **Maximal rough singular integral operator $T^\star_\Omega f$**: degree-zero homogeneity
   (`IsHomogeneousDegZero`), truncated and maximal rough singular operators (`roughSingularTrunc`,
   `maximalRoughSingular`, `eMaximalRoughSingular`), weak-$L^p$ to $L^1$ embedding on finite
   measure spaces, polar annulus cancellation and ball-to-sphere weak-$L^p$ scaling via
   `homeomorphUnitSphereProd`, and the dyadic cancellation bound over arbitrary constant sequences
   $(c_k)_{k \in \mathbb{Z}}$.
2. **Dyadic-holes telescoping and $A_1$ shell-to-potential bounds**: Tonelli annulus decompositions
   for both $\mathbb{N}$-indexed local dyadic chains and $\mathbb{Z}$-indexed global dyadic chains,
   and $A_1$ shell domination by $T_{w, \alpha}$.

## Main declarations

* `Papers.arxiv_2406_13772.IsHomogeneousDegZero`, `Papers.arxiv_2406_13772.roughSingularTrunc`,
  `Papers.arxiv_2406_13772.maximalRoughSingular`,
  `Papers.arxiv_2406_13772.eMaximalRoughSingular`,
  `Papers.arxiv_2406_13772.integrable_of_memLorentz_top_of_one_lt`,
  `Papers.arxiv_2406_13772.integrable_toSphere_of_memLorentz_top`,
  `Papers.arxiv_2406_13772.setIntegral_annulus_eq_zero_of_integral_toSphere_eq_zero`,
  `Papers.arxiv_2406_13772.eLorentzNorm_ball_average_eq_toSphere`,
  `Papers.arxiv_2406_13772.eMaximalRoughSingular_le_tsum_ball`,
  `Papers.arxiv_2406_13772.bddAbove_abs_roughSingularTrunc_image_Ioi`,
  `Papers.arxiv_2406_13772.ofReal_maximalRoughSingular_eq_eMaximalRoughSingular`
* `Papers.arxiv_2406_13772.tsum_nat_ball_lintegral_le_annulus`,
  `Papers.arxiv_2406_13772.tsum_nat_ball_lintegral_le_two_mul_annulus`,
  `Papers.arxiv_2406_13772.tsum_int_ball_lintegral_eq_annulus`,
  `Papers.arxiv_2406_13772.tsum_int_ball_lintegral_le_two_mul_annulus`,
  `Papers.arxiv_2406_13772.div_volume_setLIntegral_annulus_le_withDensity`,
  `Papers.arxiv_2406_13772.tsum_nat_ball_lintegral_le_eFracPotentialOp`,
  `Papers.arxiv_2406_13772.tsum_int_ball_lintegral_le_eFracPotentialOp`

## Source correspondence

* `main.tex` (`arXiv:2406.13772v1`):
  - Section 1 (lines 380–409): `IsHomogeneousDegZero`, `roughSingularTrunc`,
    `maximalRoughSingular`, `eMaximalRoughSingular`.
  - Section 3 (`\eqref{Estimatewithwholes}`, lines 660–790, 870–909): dyadic-holes telescoping,
    polar weak-$L^p$ scaling, `[HMP1]` dyadic cancellation, and $A_1$ shell-to-potential bounds.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2406_13772

/-! ### 1. Rough Singular Integral Maximal Truncation $T^\star_\Omega f$ and Polar Estimates -/

section RoughSingular

private lemma nontrivial_euclideanSpace_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  have hpos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; omega
  exact Module.finrank_pos_iff.mp hpos

private lemma volume_singleton_eq_zero {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    volume ({x} : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
  have := nontrivial_euclideanSpace_of_one_le hn
  exact measure_singleton x

private lemma volume_sphere_eq_zero {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    volume (Metric.sphere x r) = 0 := by
  have := nontrivial_euclideanSpace_of_one_le hn
  exact Measure.addHaar_sphere volume x r

private lemma volume_ball_mul {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {t r : ℝ}
    (ht : 0 < t) (hr : 0 < r) :
    volume (Metric.ball x (t * r)) = ENNReal.ofReal (t ^ n) * volume (Metric.ball x r) := by
  rw [Measure.addHaar_ball_of_pos volume x (mul_pos ht hr),
    Measure.addHaar_ball_of_pos volume x hr, finrank_euclideanSpace_fin,
    mul_pow, ENNReal.ofReal_mul (pow_nonneg ht.le n), mul_assoc]

private lemma measurableSet_norm_gt {n : ℕ} (t : ℝ) :
    MeasurableSet {y : EuclideanSpace ℝ (Fin n) | t < ‖y‖} :=
  (isOpen_lt continuous_const continuous_norm).measurableSet

private lemma measurableSet_annulus {n : ℕ} (a b : ℝ) :
    MeasurableSet {y : EuclideanSpace ℝ (Fin n) | a < ‖y‖ ∧ ‖y‖ ≤ b} :=
  ((isOpen_lt continuous_const continuous_norm).measurableSet.inter
    (isClosed_le continuous_norm continuous_const).measurableSet)

/-- Positive degree-zero homogeneity of a kernel $\Omega : \mathbb{R}^n \to \mathbb{R}$:
$\Omega(t x) = \Omega(x)$ for every $t > 0$ and $x \in \mathbb{R}^n$. -/
def IsHomogeneousDegZero {n : ℕ} (Ω : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ (t : ℝ), 0 < t → ∀ x, Ω (t • x) = Ω x

/-- Definitional unfolding of `IsHomogeneousDegZero`. -/
theorem isHomogeneousDegZero_def {n : ℕ} (Ω : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsHomogeneousDegZero Ω = ∀ (t : ℝ), 0 < t → ∀ x, Ω (t • x) = Ω x := rfl

@[simp, grind =]
theorem isHomogeneousDegZero_iff {n : ℕ} {Ω : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsHomogeneousDegZero Ω ↔ ∀ (t : ℝ), 0 < t → ∀ x, Ω (t • x) = Ω x := Iff.rfl

/-- Truncated rough singular integral at scale $t \in \mathbb{R}$:
$T_{\Omega, t} f(x) = \int_{\|y\| > t} \frac{\Omega(y)}{\|y\|^n} f(x - y)\,\mathrm{d}y$. -/
def roughSingularTrunc {n : ℕ} (Ω f : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y in {y | t < ‖y‖}, (Ω y / ‖y‖ ^ n) * f (x - y) ∂volume

/-- Definitional unfolding of `roughSingularTrunc`. -/
theorem roughSingularTrunc_def {n : ℕ} (Ω f : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    roughSingularTrunc Ω f t = fun x ↦
      ∫ y in {y | t < ‖y‖}, (Ω y / ‖y‖ ^ n) * f (x - y) ∂volume := rfl

theorem roughSingularTrunc_apply {n : ℕ} (Ω f : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    roughSingularTrunc Ω f t x =
      ∫ y in {y | t < ‖y‖}, (Ω y / ‖y‖ ^ n) * f (x - y) ∂volume := rfl

/-- Real-valued maximal rough singular integral operator
$T^\star_\Omega f(x) = \sup_{t > 0} |T_{\Omega, t} f(x)|$. -/
def maximalRoughSingular {n : ℕ} (Ω f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⨆ t ∈ Set.Ioi (0 : ℝ), |roughSingularTrunc Ω f t x|

/-- Definitional unfolding of `maximalRoughSingular`. -/
theorem maximalRoughSingular_def {n : ℕ} (Ω f : EuclideanSpace ℝ (Fin n) → ℝ) :
    maximalRoughSingular Ω f = fun x ↦
      ⨆ t ∈ Set.Ioi (0 : ℝ), |roughSingularTrunc Ω f t x| := rfl

theorem maximalRoughSingular_apply {n : ℕ} (Ω f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    maximalRoughSingular Ω f x =
      ⨆ t ∈ Set.Ioi (0 : ℝ), |roughSingularTrunc Ω f t x| := rfl

/-- Extended-nonnegative maximal rough singular integral operator
$T^\star_\Omega f(x) = \sup_{t > 0} \|T_{\Omega, t} f(x)\|_e \in [0, \infty]$. -/
def eMaximalRoughSingular {n : ℕ} (Ω f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ⨆ t ∈ Set.Ioi (0 : ℝ), ‖roughSingularTrunc Ω f t x‖ₑ

/-- Definitional unfolding of `eMaximalRoughSingular`. -/
theorem eMaximalRoughSingular_def {n : ℕ} (Ω f : EuclideanSpace ℝ (Fin n) → ℝ) :
    eMaximalRoughSingular Ω f = fun x ↦
      ⨆ t ∈ Set.Ioi (0 : ℝ), ‖roughSingularTrunc Ω f t x‖ₑ := rfl

theorem eMaximalRoughSingular_apply {n : ℕ} (Ω f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    eMaximalRoughSingular Ω f x =
      ⨆ t ∈ Set.Ioi (0 : ℝ), ‖roughSingularTrunc Ω f t x‖ₑ := rfl

@[simp, grind =]
theorem roughSingularTrunc_zero_right {n : ℕ} (Ω : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    roughSingularTrunc Ω 0 t x = 0 := by simp [roughSingularTrunc]

theorem roughSingularTrunc_smul_right {n : ℕ} (Ω : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    roughSingularTrunc Ω (c • f) t x = c * roughSingularTrunc Ω f t x := by
  rw [roughSingularTrunc_apply, roughSingularTrunc_apply, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

@[simp, grind =]
theorem maximalRoughSingular_zero_right {n : ℕ} (Ω : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    maximalRoughSingular Ω 0 x = 0 := by simp [maximalRoughSingular]

@[simp, grind =]
theorem eMaximalRoughSingular_zero_right {n : ℕ} (Ω : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    eMaximalRoughSingular Ω 0 x = 0 := by simp [eMaximalRoughSingular]

/-- Pointwise nonnegativity of `maximalRoughSingular`. -/
theorem maximalRoughSingular_nonneg {n : ℕ} (Ω f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ maximalRoughSingular Ω f x := by
  rw [maximalRoughSingular_apply]
  exact Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- On any finite measure space, membership in the weak-$L^p$ Lorentz space
$L^{p, \infty}(\mu)$ for $p > 1$ implies Bochner integrability $g \in L^1(\mu)$. -/
theorem integrable_of_memLorentz_top_of_one_lt {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ] {p : ℝ} (hp : 1 < p)
    {g : α → E} (hg : MeasureTheory.MemLorentz g (ENNReal.ofReal p) ∞ μ) :
    Integrable g μ := by
  rw [MeasureTheory.memLorentz_iff] at hg
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  set p₁ : ℝ≥0∞ := ENNReal.ofReal p
  set p₂ : ℝ≥0∞ := ENNReal.ofReal (p / (p - 1))
  have hp₂0 : p₂ ≠ 0 := (ENNReal.ofReal_pos.mpr (div_pos hp_pos hp1_pos)).ne'
  have hp_conj : p₁.HolderConjugate p₂ := by
    rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos hp_pos,
      ← ENNReal.ofReal_inv_of_pos (div_pos hp_pos hp1_pos),
      ← ENNReal.ofReal_add (inv_nonneg.mpr hp_pos.le) (inv_nonneg.mpr (div_pos hp_pos hp1_pos).le)]
    have hsum : p⁻¹ + (p / (p - 1))⁻¹ = 1 := by field_simp [hp_pos.ne', hp1_pos.ne']; ring
    rw [hsum, ENNReal.ofReal_one]
  have hq_conj : (∞ : ℝ≥0∞).HolderConjugate 1 := by rw [ENNReal.holderConjugate_iff]; simp
  refine ⟨hg.1, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  let u : α → ℝ := univ.indicator fun _ ↦ 1
  have hu_meas : AEStronglyMeasurable u μ := aestronglyMeasurable_const.indicator MeasurableSet.univ
  have hpair := MeasureTheory.lintegral_enorm_mul_le_eLorentzNorm_mul
    (p₁ := p₁) (p₂ := p₂) (q₁ := ∞) (q₂ := 1) (μ := μ) hg.1 hu_meas
  have hlhs : ∫⁻ x, ‖g x‖ₑ ∂μ = ∫⁻ x, ‖g x‖ₑ * ‖u x‖ₑ ∂μ := lintegral_congr fun x ↦ by simp [u]
  have hu_lor : MeasureTheory.eLorentzNorm u p₂ 1 μ < ∞ := by
    rw [MeasureTheory.eLorentzNorm_indicator univ (1 : ℝ) hp₂0 ENNReal.ofReal_ne_top
      one_ne_zero ENNReal.one_ne_top μ]
    simp only [eNorm_one, mul_one]
    exact ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top)
      (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg (measure_lt_top μ univ).ne)
  exact (hlhs ▸ hpair).trans_lt (ENNReal.mul_lt_top hg.2 hu_lor)

/-- Weak-$L^p$ ($p > 1$) kernels on the Euclidean unit sphere $\mathbb{S}^{n-1}$ are integrable
with respect to the surface measure `volume.toSphere`. -/
theorem integrable_toSphere_of_memLorentz_top {n : ℕ} {Ω : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : ℝ} (hp : 1 < p)
    (hΩ : MeasureTheory.MemLorentz (Ω ∘ Subtype.val) (ENNReal.ofReal p) ∞ volume.toSphere) :
    Integrable (Ω ∘ Subtype.val) volume.toSphere :=
  integrable_of_memLorentz_top_of_one_lt hp hΩ

/-- Product-measure integrability of the polar annulus integrand on
$\mathbb{S}^{n-1} \times (0, \infty)$ for $0 < a \le b$ and $\Omega \in L^1(\mathbb{S}^{n-1})$. -/
private lemma integrable_polar_annulus_prod {n : ℕ} {Ω : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ_int : Integrable (Ω ∘ Subtype.val) volume.toSphere) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Integrable
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Ioi (0 : ℝ) ↦
        Ω p.1.1 * (Ioc a b).indicator (fun r ↦ (r ^ n)⁻¹) p.2.1)
      (volume.toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
  let φ : ℝ → ℝ := (Ioc a b).indicator fun r ↦ (r ^ n)⁻¹
  have hrad_int : Integrable (fun r : Ioi (0 : ℝ) ↦ φ r.1) (Measure.volumeIoiPow (n - 1)) := by
    let B_r : Set (Ioi (0 : ℝ)) := Iio ⟨b + 1, mem_Ioi.mpr (by linarith)⟩
    have hB_fin : Measure.volumeIoiPow (n - 1) B_r < ∞ := by
      simp [B_r, Measure.volumeIoiPow_apply_Iio]
    have hsupp : Function.support (fun r : Ioi (0 : ℝ) ↦ φ r.1) ⊆ B_r := fun r hr ↦ by
      have hmem : r.1 ∈ Ioc a b := by by_contra hnot; simp [φ, hnot] at hr
      exact show r.1 < b + 1 by linarith [hmem.2]
    rw [← integrableOn_iff_integrable_of_support_subset hsupp]
    have hmeas : Measurable (fun r : Ioi (0 : ℝ) ↦ φ r.1) :=
      ((measurable_id.pow_const n).inv.indicator measurableSet_Ioc).comp measurable_subtype_coe
    refine IntegrableOn.of_bound hB_fin hmeas.aestronglyMeasurable ((a ^ n)⁻¹) ?_
    filter_upwards with r
    dsimp [φ]
    by_cases hr : r.1 ∈ Ioc a b
    · rw [indicator_of_mem hr, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (ha.trans hr.1).le n))]
      exact inv_anti₀ (pow_pos ha n) (pow_le_pow_left₀ ha.le hr.1.le n)
    · rw [indicator_of_notMem hr, abs_zero]
      exact inv_nonneg.mpr (pow_nonneg ha.le n)
  exact hΩ_int.mul_prod hrad_int

/-- Integrability of $y \mapsto \Omega(y) / \|y\|^n$ on any bounded annulus
$\{y \in \mathbb{R}^n : a < \|y\| \le b\}$ ($0 < a \le b$, $n \ge 1$) for homogeneous degree-zero
$\Omega \in L^1(\mathbb{S}^{n-1})$. -/
theorem integrableOn_annulus_of_integrable_toSphere {n : ℕ} (hn : 1 ≤ n)
    {Ω : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ_hom : IsHomogeneousDegZero Ω)
    (hΩ_int : Integrable (Ω ∘ Subtype.val) volume.toSphere)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (fun y ↦ Ω y / ‖y‖ ^ n) {y | a < ‖y‖ ∧ ‖y‖ ≤ b} volume := by
  have := nontrivial_euclideanSpace_of_one_le hn
  let φ : ℝ → ℝ := (Ioc a b).indicator fun r ↦ (r ^ n)⁻¹
  have hprod_int := integrable_polar_annulus_prod hΩ_int ha hab
  have hmp := volume.measurePreserving_homeomorphUnitSphereProd (E := EuclideanSpace ℝ (Fin n))
  rw [finrank_euclideanSpace_fin] at hmp
  have hcomap_int : Integrable
      (fun y : ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) ↦ Ω y.1 * φ ‖y.1‖)
      (volume.comap Subtype.val) := by
    have hcomp := (hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)).mpr hprod_int
    refine hcomp.congr (.of_forall fun y ↦ ?_)
    have hy0 : 0 < ‖y.1‖ := norm_pos_iff.mpr y.2
    have hinv_pos : 0 < ‖y.1‖⁻¹ := inv_pos.mpr hy0
    simp only [φ, Function.comp_apply, homeomorphUnitSphereProd_apply_fst_coe,
      homeomorphUnitSphereProd_apply_snd_coe, hΩ_hom ‖y.1‖⁻¹ hinv_pos y.1]
  have huniv_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ Ω y * φ ‖y‖) volume := by
    rw [← restrict_compl_singleton (μ := volume) 0, ← IntegrableOn,
      integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact hcomap_int
  rw [← integrable_indicator_iff (measurableSet_annulus a b)]
  refine huniv_int.congr (.of_forall fun y ↦ ?_)
  by_cases hy : a < ‖y‖ ∧ ‖y‖ ≤ b
  · simp [φ, hy, div_eq_mul_inv]
  · simp [φ, mem_Ioc, hy]

/-- Exact spherical-cancellation identity on annuli: if $\Omega$ is homogeneous of degree zero,
integrable on $\mathbb{S}^{n-1}$, and has zero integral on $\mathbb{S}^{n-1}$, then
$\int_{a < \|y\| \le b} \frac{\Omega(y)}{\|y\|^n}\,\mathrm{d}y = 0$ for all $0 < a \le b$. -/
theorem setIntegral_annulus_eq_zero_of_integral_toSphere_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {Ω : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ_hom : IsHomogeneousDegZero Ω)
    (hΩ_int : Integrable (Ω ∘ Subtype.val) volume.toSphere)
    (hΩ_zero : ∫ θ, Ω θ.1 ∂volume.toSphere = 0) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ y in {y | a < ‖y‖ ∧ ‖y‖ ≤ b}, Ω y / ‖y‖ ^ n ∂volume = 0 := by
  have := nontrivial_euclideanSpace_of_one_le hn
  let φ : ℝ → ℝ := (Ioc a b).indicator fun r ↦ (r ^ n)⁻¹
  have hprod_int := integrable_polar_annulus_prod hΩ_int ha hab
  have heq : ∫ y in {y | a < ‖y‖ ∧ ‖y‖ ≤ b}, Ω y / ‖y‖ ^ n ∂volume =
      ∫ y : EuclideanSpace ℝ (Fin n), Ω y * φ ‖y‖ ∂volume := by
    rw [← integral_indicator (measurableSet_annulus a b)]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    by_cases hy : a < ‖y‖ ∧ ‖y‖ ≤ b
    · simp [φ, hy, div_eq_mul_inv]
    · simp [φ, mem_Ioc, hy]
  have hmp := volume.measurePreserving_homeomorphUnitSphereProd (E := EuclideanSpace ℝ (Fin n))
  rw [finrank_euclideanSpace_fin] at hmp
  let g_prod : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Ioi (0 : ℝ) → ℝ :=
    fun p ↦ Ω p.1.1 * φ p.2.1
  calc ∫ y in {y | a < ‖y‖ ∧ ‖y‖ ≤ b}, Ω y / ‖y‖ ^ n ∂volume
      = ∫ y : ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _),
          g_prod (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n)) y)
          ∂(volume.comap Subtype.val) := by
        have h1 := integral_subtype_comap (μ := volume)
          (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin n))).compl
          (fun y : EuclideanSpace ℝ (Fin n) ↦ Ω y * φ ‖y‖)
        rw [restrict_compl_singleton] at h1
        rw [heq, ← h1]
        congr 1; ext y
        dsimp [g_prod]
        rw [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe,
          hΩ_hom ‖y.1‖⁻¹ (inv_pos.mpr (norm_pos_iff.mpr y.2)) y.1]
    _ = ∫ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Ioi (0 : ℝ),
          g_prod p ∂(volume.toSphere.prod (Measure.volumeIoiPow (n - 1))) :=
        hmp.integral_comp (Homeomorph.measurableEmbedding _) g_prod
    _ = ∫ r : Ioi (0 : ℝ), (∫ θ, Ω θ.1 * φ r.1 ∂volume.toSphere)
          ∂Measure.volumeIoiPow (n - 1) := integral_prod_symm _ hprod_int
    _ = 0 := by
        have h0 : ∀ r : Ioi (0 : ℝ), ∫ θ, Ω θ.1 * φ r.1 ∂volume.toSphere = 0 := fun r ↦ by
          rw [integral_mul_const, hΩ_zero, zero_mul]
        simp [h0]

/-- Polar ball-to-sphere weak-$L^p$ scaling: for $n \ge 1$, $p > 0$, $R > 0$, and any homogeneous
degree-zero $\Omega$ that is almost everywhere strongly measurable on $\mathbb{S}^{n-1}$, the
normalized weak-$L^p$ norm of $\Omega$ on $B(0, R)$ equals
$(n |B(0, 1)|)^{-1/p} \|\Omega\|_{L^{p, \infty}(\mathbb{S}^{n-1})}$. -/
theorem eLorentzNorm_ball_average_eq_toSphere {n : ℕ} (hn : 1 ≤ n)
    {Ω : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ_hom : IsHomogeneousDegZero Ω)
    (hΩ_meas : AEStronglyMeasurable (Ω ∘ Subtype.val) volume.toSphere)
    {p R : ℝ} (hp : 0 < p) (hR : 0 < R) :
    MeasureTheory.eLorentzNorm Ω (ENNReal.ofReal p) ∞
        ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))⁻¹ •
          volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)) =
      ENNReal.ofReal
          ((n * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (-1 / p)) *
        MeasureTheory.eLorentzNorm (Ω ∘ Subtype.val) (ENNReal.ofReal p) ∞ volume.toSphere := by
  have := nontrivial_euclideanSpace_of_one_le hn
  let E := EuclideanSpace ℝ (Fin n)
  let μB := (volume (Metric.ball (0 : E) R))⁻¹ • volume.restrict (Metric.ball (0 : E) R)
  set p₁ : ℝ≥0∞ := ENNReal.ofReal p
  have hp₁0 : p₁ ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hp₁top : p₁ ≠ ∞ := ENNReal.ofReal_ne_top
  have hpinv : (p₁⁻¹).toReal = 1 / p := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le, one_div]
  have hmp := volume.measurePreserving_homeomorphUnitSphereProd (E := E)
  rw [finrank_euclideanSpace_fin] at hmp
  have hmeas_eq : ∀ t : ℝ,
      volume ({y : E | ENNReal.ofReal t < ‖Ω y‖ₑ} ∩ Metric.ball (0 : E) R) =
        volume.toSphere {θ : Metric.sphere (0 : E) 1 | ENNReal.ofReal t < ‖Ω θ.1‖ₑ} *
          ENNReal.ofReal (R ^ n / n) := fun t ↦ by
    let St : Set (Metric.sphere (0 : E) 1) := {θ | ENNReal.ofReal t < ‖Ω θ.1‖ₑ}
    let rR : Ioi (0 : ℝ) := ⟨R, hR⟩
    have hSt_null : NullMeasurableSet St volume.toSphere :=
      hΩ_meas.eNorm.nullMeasurable (measurableSet_Ioi (a := ENNReal.ofReal t))
    have hprod_null : NullMeasurableSet (St ×ˢ Iio rR)
        (volume.toSphere.prod (Measure.volumeIoiPow (n - 1))) :=
      hSt_null.prod measurableSet_Iio.nullMeasurableSet
    have hpre := hmp.measure_preimage hprod_null
    rw [Measure.prod_prod, Measure.volumeIoiPow_apply_Iio, Nat.sub_add_cancel hn,
      Nat.cast_sub hn, Nat.cast_one, sub_add_cancel] at hpre
    rw [Measure.comap_apply₀ Subtype.val volume Subtype.coe_injective
      (fun _ ↦ Measure.MeasurableSet.nullMeasurableSet_subtype_coe
        (measurableSet_singleton (0 : E)).compl.nullMeasurableSet)
      (hprod_null.preimage hmp.quasiMeasurePreserving)] at hpre
    have himg : Subtype.val '' (homeomorphUnitSphereProd E ⁻¹' (St ×ˢ Iio rR)) =
        ({y : E | ENNReal.ofReal t < ‖Ω y‖ₑ} ∩ Metric.ball (0 : E) R) \ {(0 : E)} := by
      ext y; constructor
      · rintro ⟨⟨a, ha0⟩, ⟨h1, h2⟩, rfl⟩
        have h1' : ENNReal.ofReal t < ‖Ω a‖ₑ := by
          simpa [St, homeomorphUnitSphereProd_apply_fst_coe,
            hΩ_hom ‖a‖⁻¹ (inv_pos.mpr (norm_pos_iff.mpr ha0)) a] using h1
        have hr : ‖a‖ < R := by
          rw [mem_Iio, ← Subtype.coe_lt_coe, homeomorphUnitSphereProd_apply_snd_coe] at h2
          exact h2
        exact ⟨⟨h1', by simpa using hr⟩, ha0⟩
      · rintro ⟨⟨h1, h2⟩, hy0⟩
        refine ⟨⟨y, hy0⟩, ⟨?_, ?_⟩, rfl⟩
        · simpa [St, homeomorphUnitSphereProd_apply_fst_coe,
            hΩ_hom ‖y‖⁻¹ (inv_pos.mpr (norm_pos_iff.mpr hy0)) y] using h1
        · rw [mem_Iio, ← Subtype.coe_lt_coe, homeomorphUnitSphereProd_apply_snd_coe]
          simpa using h2
    have hsdiff_eq : volume (({y : E | ENNReal.ofReal t < ‖Ω y‖ₑ} ∩ Metric.ball (0 : E) R) \
        {(0 : E)}) = volume ({y : E | ENNReal.ofReal t < ‖Ω y‖ₑ} ∩ Metric.ball (0 : E) R) :=
      measure_congr (sdiff_ae_eq_self.mpr
        (measure_mono_null inter_subset_right (volume_singleton_eq_zero hn (0 : E))))
    rwa [himg, hsdiff_eq] at hpre
  have hv1_pos : 0 < volume.real (Metric.ball (0 : E) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E) zero_lt_one).ne'
      measure_ball_lt_top.ne
  have hnv_pos : 0 < (n : ℝ) * volume.real (Metric.ball (0 : E) 1) :=
    mul_pos (Nat.cast_pos.mpr hn) hv1_pos
  have hμB_eq : ∀ t : ℝ, μB {y : E | ENNReal.ofReal t < ‖Ω y‖ₑ} =
      ENNReal.ofReal (((n : ℝ) * volume.real (Metric.ball (0 : E) 1))⁻¹) *
        volume.toSphere {θ : Metric.sphere (0 : E) 1 | ENNReal.ofReal t < ‖Ω θ.1‖ₑ} := fun t ↦ by
    dsimp [μB]
    rw [smul_apply, Measure.restrict_apply' measurableSet_ball, hmeas_eq t,
      smul_eq_mul, Measure.addHaar_ball_of_pos volume (0 : E) hR, finrank_euclideanSpace_fin]
    have hRn0 : ENNReal.ofReal (R ^ n) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hR n)).ne'
    have hRntop : ENNReal.ofReal (R ^ n) ≠ ∞ := ENNReal.ofReal_ne_top
    have hv1_eq : volume (Metric.ball (0 : E) 1) =
        ENNReal.ofReal (volume.real (Metric.ball (0 : E) 1)) :=
      (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
    have hRn_div : ENNReal.ofReal (R ^ n / n) =
        ENNReal.ofReal (R ^ n) * ENNReal.ofReal ((n : ℝ)⁻¹) := by
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (pow_nonneg hR.le n)]
    have hinv_prod : (ENNReal.ofReal (volume.real (Metric.ball (0 : E) 1)))⁻¹ *
        ENNReal.ofReal ((n : ℝ)⁻¹) =
        ENNReal.ofReal (((n : ℝ) * volume.real (Metric.ball (0 : E) 1))⁻¹) := by
      rw [← ENNReal.ofReal_inv_of_pos hv1_pos,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hv1_pos.le), mul_inv_rev, mul_comm]
    rw [hv1_eq, ENNReal.mul_inv (.inl hRn0) (.inl hRntop), hRn_div]
    calc (ENNReal.ofReal (R ^ n))⁻¹ * (ENNReal.ofReal (volume.real (Metric.ball (0 : E) 1)))⁻¹ *
          (volume.toSphere {θ | ENNReal.ofReal t < ‖Ω θ.1‖ₑ} *
            (ENNReal.ofReal (R ^ n) * ENNReal.ofReal ((n : ℝ)⁻¹)))
        = ((ENNReal.ofReal (R ^ n))⁻¹ * ENNReal.ofReal (R ^ n)) *
            (((ENNReal.ofReal (volume.real (Metric.ball (0 : E) 1)))⁻¹ *
              ENNReal.ofReal ((n : ℝ)⁻¹)) *
              volume.toSphere {θ | ENNReal.ofReal t < ‖Ω θ.1‖ₑ}) := by ring
      _ = ENNReal.ofReal (((n : ℝ) * volume.real (Metric.ball (0 : E) 1))⁻¹) *
            volume.toSphere {θ | ENNReal.ofReal t < ‖Ω θ.1‖ₑ} := by
          rw [ENNReal.inv_mul_cancel hRn0 hRntop, one_mul, hinv_prod]
  change MeasureTheory.eLorentzNorm Ω p₁ ∞ μB = _
  rw [MeasureTheory.eLorentzNorm_top_right_eq_iSup_meas_lt Ω hp₁0 hp₁top μB,
    MeasureTheory.eLorentzNorm_top_right_eq_iSup_meas_lt (Ω ∘ Subtype.val) hp₁0 hp₁top
      volume.toSphere, hpinv, ENNReal.mul_iSup]
  refine iSup_congr fun t ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun _ ↦ ?_
  rw [hμB_eq t, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hnv_pos),
    ← Real.rpow_neg_one ((n : ℝ) * volume.real (Metric.ball (0 : E) 1)),
    ← Real.rpow_mul hnv_pos.le, show (-1 : ℝ) * (1 / p) = -1 / p by ring]
  dsimp only [Function.comp_apply]
  ring

/-- Integrability of the rough singular truncation integrand on $\{y : t < \|y\|\}$ for every
$t > 0$ and $x \in \mathbb{R}^n$ ($n \ge 1$) when $\Omega \in L^1(\mathbb{S}^{n-1})$ is
homogeneous of degree zero and $f$ is continuous with compact support. -/
theorem integrableOn_roughSingularTrunc {n : ℕ} (hn : 1 ≤ n)
    {Ω f : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ_hom : IsHomogeneousDegZero Ω)
    (hΩ_int : Integrable (Ω ∘ Subtype.val) volume.toSphere)
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    IntegrableOn (fun y ↦ (Ω y / ‖y‖ ^ n) * f (x - y)) {y | t < ‖y‖} volume := by
  obtain ⟨S, hS⟩ := hf_supp.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin n))
  set B : ℝ := max (t + 1) (‖x‖ + max 0 S)
  have htB : t < B := lt_of_lt_of_le (lt_add_one t) (le_max_left _ _)
  obtain ⟨Mf, hMf⟩ := hf_cont.bounded_above_of_compact_support hf_supp
  have hann_int : IntegrableOn (fun y ↦ (Ω y / ‖y‖ ^ n) * f (x - y))
      {y | t < ‖y‖ ∧ ‖y‖ ≤ B} volume := by
    have hker := integrableOn_annulus_of_integrable_toSphere hn hΩ_hom hΩ_int ht htB.le
    have hf_m : AEStronglyMeasurable (fun y ↦ f (x - y))
        (volume.restrict {y | t < ‖y‖ ∧ ‖y‖ ≤ B}) :=
      (hf_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    exact (hker.bdd_mul hf_m (.of_forall fun y ↦ hMf (x - y))).congr
      (.of_forall fun _ ↦ mul_comm _ _)
  have hvanish : ∀ y, B < ‖y‖ → f (x - y) = 0 := fun y hyB ↦ by
    have hxy_out : x - y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) S := by
      rw [mem_ball, dist_zero_right, not_lt]
      have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
        simpa only [sub_sub_cancel] using norm_sub_le x (x - y)
      have h1 : S ≤ max 0 S := le_max_right 0 S
      have h2 : ‖x‖ + max 0 S ≤ B := le_max_right (t + 1) _
      linarith
    exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hxy_out (hS hmem)
  rw [← integrable_indicator_iff (measurableSet_norm_gt t)]
  rw [← integrable_indicator_iff (measurableSet_annulus t B)] at hann_int
  refine hann_int.congr (.of_forall fun y ↦ ?_)
  by_cases hty : t < ‖y‖
  · by_cases hyB : ‖y‖ ≤ B
    · simp [hty, hyB]
    · push Not at hyB; simp [hty, not_le.mpr hyB, hvanish y hyB]
  · simp [hty]

/-- Single-shell cancellation and size bound used in the `[HMP1]` dyadic decomposition of
`roughSingularTrunc`. -/
private lemma enorm_setIntegral_shell_le {n : ℕ} (hn : 1 ≤ n)
    {Ω f : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ_hom : IsHomogeneousDegZero Ω)
    (hΩ_int : Integrable (Ω ∘ Subtype.val) volume.toSphere)
    (hΩ_zero : ∫ θ, Ω θ.1 ∂volume.toSphere = 0) (hf_cont : Continuous f)
    {k : ℤ} {a b : ℝ} (ha : (2 : ℝ) ^ (k - 1) ≤ a) (hb : b ≤ (2 : ℝ) ^ k)
    (x : EuclideanSpace ℝ (Fin n)) (ck : ℝ) :
    ‖∫ y in {y | a < ‖y‖ ∧ ‖y‖ ≤ b}, (Ω y / ‖y‖ ^ n) * f (x - y) ∂volume‖ₑ ≤
      ENNReal.ofReal (2 ^ n) * (ENNReal.ofReal ((2 : ℝ) ^ (-k * (n : ℝ))) *
        ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((2 : ℝ) ^ k),
          ‖Ω y‖ₑ * ‖f (x - y) - ck‖ₑ ∂volume) := by
  have ha_pos : 0 < a := (zpow_pos two_pos (k - 1)).trans_le ha
  rcases le_or_gt b a with hba | hab
  · have hemp : {y : EuclideanSpace ℝ (Fin n) | a < ‖y‖ ∧ ‖y‖ ≤ b} = ∅ := by
      ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      exact fun hay ↦ hba.trans_lt hay
    simp [hemp]
  · set S := {y : EuclideanSpace ℝ (Fin n) | a < ‖y‖ ∧ ‖y‖ ≤ b}
    have hS_meas : MeasurableSet S := measurableSet_annulus a b
    have hker_int : IntegrableOn (fun y ↦ Ω y / ‖y‖ ^ n) S volume :=
      integrableOn_annulus_of_integrable_toSphere hn hΩ_hom hΩ_int ha_pos hab.le
    obtain ⟨M, hM⟩ : ∃ M, ∀ y ∈ S, ‖f (x - y)‖ ≤ M := by
      obtain ⟨M, hM⟩ := (isCompact_closedBall x b).exists_bound_of_continuousOn hf_cont.continuousOn
      refine ⟨M, fun y hy ↦ hM (x - y) ?_⟩
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hy.2
    have hf_int : IntegrableOn (fun y ↦ (Ω y / ‖y‖ ^ n) * f (x - y)) S volume := by
      have hfm : AEStronglyMeasurable (fun y ↦ f (x - y)) (volume.restrict S) :=
        (hf_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      exact (hker_int.bdd_mul hfm ((ae_restrict_mem hS_meas).mono fun y hy ↦ hM y hy)).congr
        (.of_forall fun _ ↦ mul_comm _ _)
    have hck_int : IntegrableOn (fun y ↦ (Ω y / ‖y‖ ^ n) * ck) S volume := hker_int.mul_const ck
    have hck_zero : ∫ y in S, (Ω y / ‖y‖ ^ n) * ck ∂volume = 0 := by
      rw [integral_mul_const,
        setIntegral_annulus_eq_zero_of_integral_toSphere_eq_zero hn hΩ_hom hΩ_int hΩ_zero
          ha_pos hab.le, zero_mul]
    have hdiff : ∫ y in S, (Ω y / ‖y‖ ^ n) * f (x - y) ∂volume =
        ∫ y in S, (Ω y / ‖y‖ ^ n) * (f (x - y) - ck) ∂volume := by
      calc ∫ y in S, (Ω y / ‖y‖ ^ n) * f (x - y) ∂volume
          = ∫ y in S, (Ω y / ‖y‖ ^ n) * f (x - y) ∂volume -
              ∫ y in S, (Ω y / ‖y‖ ^ n) * ck ∂volume := by rw [hck_zero, sub_zero]
        _ = ∫ y in S, ((Ω y / ‖y‖ ^ n) * f (x - y) - (Ω y / ‖y‖ ^ n) * ck) ∂volume :=
              (integral_sub hf_int hck_int).symm
        _ = ∫ y in S, (Ω y / ‖y‖ ^ n) * (f (x - y) - ck) ∂volume :=
              integral_congr_ae (.of_forall fun _ ↦ by ring)
    have hpow_inv : (((2 : ℝ) ^ (k - 1)) ^ n)⁻¹ = (2 : ℝ) ^ n * (2 : ℝ) ^ (-k * (n : ℝ)) := by
      rw [← zpow_natCast ((2 : ℝ) ^ (k - 1)) n, ← zpow_mul,
        ← zpow_neg, ← Real.rpow_intCast 2 (-((k - 1) * (n : ℤ))),
        ← Real.rpow_natCast 2 n, ← Real.rpow_add two_pos]
      congr 1; push_cast; ring
    have hpt : ∀ y ∈ S, ‖(Ω y / ‖y‖ ^ n) * (f (x - y) - ck)‖ₑ ≤
        (ENNReal.ofReal (2 ^ n) * ENNReal.ofReal ((2 : ℝ) ^ (-k * (n : ℝ)))) *
          (‖Ω y‖ₑ * ‖f (x - y) - ck‖ₑ) := fun y hy ↦ by
      have hy_lb : (2 : ℝ) ^ (k - 1) < ‖y‖ := ha.trans_lt hy.1
      have hinv_le : (‖y‖ ^ n)⁻¹ ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ (-k * (n : ℝ)) :=
        hpow_inv ▸ inv_anti₀ (pow_pos (zpow_pos two_pos (k - 1)) n)
          (pow_le_pow_left₀ (zpow_nonneg two_pos.le _) hy_lb.le n)
      have hinv_enorm : ‖(‖y‖ ^ n)⁻¹‖ₑ ≤
          ENNReal.ofReal (2 ^ n) * ENNReal.ofReal ((2 : ℝ) ^ (-k * (n : ℝ))) := by
        rw [← ofReal_norm, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg y) n)),
          ← ENNReal.ofReal_mul (pow_nonneg two_pos.le n)]
        exact ENNReal.ofReal_le_ofReal hinv_le
      rw [eNorm_mul, div_eq_mul_inv, eNorm_mul]
      calc ‖Ω y‖ₑ * ‖(‖y‖ ^ n)⁻¹‖ₑ * ‖f (x - y) - ck‖ₑ
          = ‖(‖y‖ ^ n)⁻¹‖ₑ * (‖Ω y‖ₑ * ‖f (x - y) - ck‖ₑ) := by ring
        _ ≤ (ENNReal.ofReal (2 ^ n) * ENNReal.ofReal ((2 : ℝ) ^ (-k * (n : ℝ)))) *
              (‖Ω y‖ₑ * ‖f (x - y) - ck‖ₑ) := mul_le_mul_left hinv_enorm _
    have hS_sub : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ((2 : ℝ) ^ k) :=
      fun y hy ↦ by rw [mem_closedBall, dist_zero_right]; exact hy.2.trans hb
    have hcb_eq : volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ((2 : ℝ) ^ k)) =
        volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((2 : ℝ) ^ k)) := by
      refine Measure.restrict_congr_set ?_
      rw [← Metric.ball_union_sphere]
      exact union_ae_eq_left_of_ae_eq_empty
        (ae_eq_empty.mpr (volume_sphere_eq_zero hn 0 ((2 : ℝ) ^ k)))
    rw [hdiff]
    calc ‖∫ y in S, (Ω y / ‖y‖ ^ n) * (f (x - y) - ck) ∂volume‖ₑ
        ≤ ∫⁻ y in S, ‖(Ω y / ‖y‖ ^ n) * (f (x - y) - ck)‖ₑ ∂volume :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ y in S, (ENNReal.ofReal (2 ^ n) * ENNReal.ofReal ((2 : ℝ) ^ (-k * (n : ℝ)))) *
            (‖Ω y‖ₑ * ‖f (x - y) - ck‖ₑ) ∂volume := setLIntegral_mono' hS_meas hpt
      _ = (ENNReal.ofReal (2 ^ n) * ENNReal.ofReal ((2 : ℝ) ^ (-k * (n : ℝ)))) *
            ∫⁻ y in S, ‖Ω y‖ₑ * ‖f (x - y) - ck‖ₑ ∂volume :=
          lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      _ ≤ (ENNReal.ofReal (2 ^ n) * ENNReal.ofReal ((2 : ℝ) ^ (-k * (n : ℝ)))) *
            ∫⁻ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ((2 : ℝ) ^ k),
              ‖Ω y‖ₑ * ‖f (x - y) - ck‖ₑ ∂volume :=
          mul_le_mul_right (lintegral_mono_set hS_sub) _
      _ = ENNReal.ofReal (2 ^ n) * (ENNReal.ofReal ((2 : ℝ) ^ (-k * (n : ℝ))) *
            ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((2 : ℝ) ^ k),
              ‖Ω y‖ₑ * ‖f (x - y) - ck‖ₑ ∂volume) := by rw [hcb_eq, mul_assoc]

/-- **Dyadic cancellation bound for the maximal rough singular integral operator**: for $n \ge 1$,
any homogeneous degree-zero $\Omega \in L^1(\mathbb{S}^{n-1})$ with zero average on
$\mathbb{S}^{n-1}$, any compactly supported Lipschitz $f$, every sequence $c : \mathbb{Z} \to
\mathbb{R}$, and every $x \in \mathbb{R}^n$,
$$T^\star_\Omega f(x) \le 2^n \sum_{k \in \mathbb{Z}} 2^{-k n}
  \int_{B(0, 2^k)} |\Omega(y)|\,|f(x - y) - c_k|\,\mathrm{d}y.$$ -/
theorem eMaximalRoughSingular_le_tsum_ball {n : ℕ} (hn : 1 ≤ n) {K : ℝ≥0}
    {Ω f : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ_hom : IsHomogeneousDegZero Ω)
    (hΩ_int : Integrable (Ω ∘ Subtype.val) volume.toSphere)
    (hΩ_zero : ∫ θ, Ω θ.1 ∂volume.toSphere = 0) (hf_lip : LipschitzWith K f)
    (hf_supp : HasCompactSupport f) (c : ℤ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    eMaximalRoughSingular Ω f x ≤ ENNReal.ofReal (2 ^ n) *
      ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (-k * (n : ℝ))) *
        ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((2 : ℝ) ^ k),
          ‖Ω y‖ₑ * ‖f (x - y) - c k‖ₑ ∂volume := by
  rw [eMaximalRoughSingular_apply]
  refine iSup₂_le fun t (ht : 0 < t) ↦ ?_
  set m : ℤ := ⌈Real.logb 2 t⌉
  have hm_ub : t ≤ (2 : ℝ) ^ m := by
    rw [← Real.rpow_intCast 2 m]
    calc t = (2 : ℝ) ^ Real.logb 2 t := (Real.rpow_logb two_pos (by norm_num) ht).symm
      _ ≤ (2 : ℝ) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (Int.le_ceil _)
  have hm_lb : (2 : ℝ) ^ (m - 1) < t := by
    rw [← Real.rpow_intCast 2 (m - 1)]
    calc (2 : ℝ) ^ (((m - 1 : ℤ) : ℝ)) < (2 : ℝ) ^ Real.logb 2 t := by
          refine Real.rpow_lt_rpow_of_exponent_lt one_lt_two ?_
          have hlt := Int.ceil_lt_add_one (Real.logb 2 t); push_cast; linarith
      _ = t := Real.rpow_logb two_pos (by norm_num) ht
  obtain ⟨S, hS⟩ := hf_supp.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin n))
  set R_cut : ℝ := max 1 (‖x‖ + max 0 S + 1)
  set N_int : ℤ := max m ⌈Real.logb 2 R_cut⌉
  have hmN : m ≤ N_int := le_max_left _ _
  obtain ⟨d, hd_eq⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hmN)
  have hN_eq : N_int = m + (d : ℤ) := by omega
  have hvanish : ∀ y, (2 : ℝ) ^ (m + (d : ℤ)) < ‖y‖ → f (x - y) = 0 := fun y hy ↦ by
    rw [← hN_eq] at hy
    have hR_le : R_cut ≤ (2 : ℝ) ^ N_int := by
      have hR_pos : 0 < R_cut := zero_lt_one.trans_le (le_max_left _ _)
      calc R_cut = (2 : ℝ) ^ Real.logb 2 R_cut :=
            (Real.rpow_logb two_pos (by norm_num) hR_pos).symm
        _ ≤ (2 : ℝ) ^ (⌈Real.logb 2 R_cut⌉ : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (Int.le_ceil _)
        _ ≤ (2 : ℝ) ^ (N_int : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by exact_mod_cast le_max_right m _)
        _ = (2 : ℝ) ^ N_int := Real.rpow_intCast 2 N_int
    have hxy_out : x - y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) S := by
      rw [mem_ball, dist_zero_right, not_lt]
      have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
        simpa only [sub_sub_cancel] using norm_sub_le x (x - y)
      have : S ≤ max 0 S := le_max_right 0 S
      have : ‖x‖ + max 0 S + 1 ≤ R_cut := le_max_right 1 _
      linarith
    exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hxy_out (hS hmem)
  have htrunc_eq : roughSingularTrunc Ω f t x =
      ∫ y in {y | t < ‖y‖ ∧ ‖y‖ ≤ (2 : ℝ) ^ (m + (d : ℤ))},
        (Ω y / ‖y‖ ^ n) * f (x - y) ∂volume := by
    rw [roughSingularTrunc_apply, ← integral_indicator (measurableSet_norm_gt t),
      ← integral_indicator (measurableSet_annulus t ((2 : ℝ) ^ (m + (d : ℤ))))]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    by_cases hty : t < ‖y‖
    · by_cases hyN : ‖y‖ ≤ (2 : ℝ) ^ (m + (d : ℤ))
      · simp [hty, hyN]
      · push Not at hyN; simp [hty, not_le.mpr hyN, hvanish y hyN]
    · simp [hty]
  set term : ℤ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((2 : ℝ) ^ (-k * (n : ℝ))) *
    ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((2 : ℝ) ^ k),
      ‖Ω y‖ₑ * ‖f (x - y) - c k‖ₑ ∂volume
  have hshell_ind : ∀ j : ℕ,
      ‖∫ y in {y | t < ‖y‖ ∧ ‖y‖ ≤ (2 : ℝ) ^ (m + (j : ℤ))},
          (Ω y / ‖y‖ ^ n) * f (x - y) ∂volume‖ₑ ≤
        ENNReal.ofReal (2 ^ n) * ∑ k ∈ Finset.Icc m (m + (j : ℤ)), term k := by
    intro j; induction j with
    | zero =>
      simp only [Nat.cast_zero, add_zero, Finset.Icc_self, Finset.sum_singleton]
      exact enorm_setIntegral_shell_le hn hΩ_hom hΩ_int hΩ_zero hf_lip.continuous hm_lb.le le_rfl x
        (c m)
    | succ j ih =>
      set A := {y : EuclideanSpace ℝ (Fin n) | t < ‖y‖ ∧ ‖y‖ ≤ (2 : ℝ) ^ (m + (j : ℤ))}
      set B := {y : EuclideanSpace ℝ (Fin n) |
        (2 : ℝ) ^ (m + (j : ℤ)) < ‖y‖ ∧ ‖y‖ ≤ (2 : ℝ) ^ (m + ((j + 1 : ℕ) : ℤ))}
      have ht_le_mj : t ≤ (2 : ℝ) ^ (m + (j : ℤ)) :=
        hm_ub.trans (zpow_le_zpow_right₀ one_le_two (by omega))
      have hunion : {y : EuclideanSpace ℝ (Fin n) |
          t < ‖y‖ ∧ ‖y‖ ≤ (2 : ℝ) ^ (m + ((j + 1 : ℕ) : ℤ))} = A ∪ B := by
        ext y; simp only [A, B, mem_ofPred_eq, mem_union]
        refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
        · rcases le_or_gt ‖y‖ ((2 : ℝ) ^ (m + (j : ℤ))) with hle | hgt
          · exact Or.inl ⟨h1, hle⟩
          · exact Or.inr ⟨hgt, h2⟩
        · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1, h2.trans (zpow_le_zpow_right₀ one_le_two (by omega))⟩
          · exact ⟨ht_le_mj.trans_lt h1, h2⟩
      have hdisj : Disjoint A B :=
        Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨h2, _⟩ ↦ not_lt_of_ge h1 h2
      have hA_int : IntegrableOn (fun y ↦ (Ω y / ‖y‖ ^ n) * f (x - y)) A volume :=
        (integrableOn_roughSingularTrunc hn hΩ_hom hΩ_int hf_lip.continuous hf_supp ht x).mono_set
          fun _ hy ↦ hy.1
      have hB_int : IntegrableOn (fun y ↦ (Ω y / ‖y‖ ^ n) * f (x - y)) B volume :=
        (integrableOn_roughSingularTrunc hn hΩ_hom hΩ_int hf_lip.continuous hf_supp
          (zpow_pos two_pos _) x).mono_set fun _ hy ↦ hy.1
      have hB_le : ‖∫ y in B, (Ω y / ‖y‖ ^ n) * f (x - y) ∂volume‖ₑ ≤
          ENNReal.ofReal (2 ^ n) * term (m + ((j + 1 : ℕ) : ℤ)) :=
        enorm_setIntegral_shell_le hn hΩ_hom hΩ_int hΩ_zero hf_lip.continuous
          (by push_cast; exact le_of_eq (by ring_nf)) le_rfl x (c (m + ((j + 1 : ℕ) : ℤ)))
      have hIcc_eq : Finset.Icc m (m + ((j + 1 : ℕ) : ℤ)) =
          insert (m + ((j + 1 : ℕ) : ℤ)) (Finset.Icc m (m + (j : ℤ))) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot_mem : m + ((j + 1 : ℕ) : ℤ) ∉ Finset.Icc m (m + (j : ℤ)) := by
        simp only [Finset.mem_Icc]; omega
      rw [hunion, setIntegral_union hdisj (measurableSet_annulus _ _) hA_int hB_int]
      calc ‖(∫ y in A, (Ω y / ‖y‖ ^ n) * f (x - y) ∂volume) +
              ∫ y in B, (Ω y / ‖y‖ ^ n) * f (x - y) ∂volume‖ₑ
          ≤ ‖∫ y in A, (Ω y / ‖y‖ ^ n) * f (x - y) ∂volume‖ₑ +
              ‖∫ y in B, (Ω y / ‖y‖ ^ n) * f (x - y) ∂volume‖ₑ := eNorm_add_le _ _
        _ ≤ ENNReal.ofReal (2 ^ n) * ∑ k ∈ Finset.Icc m (m + (j : ℤ)), term k +
              ENNReal.ofReal (2 ^ n) * term (m + ((j + 1 : ℕ) : ℤ)) := add_le_add ih hB_le
        _ = ENNReal.ofReal (2 ^ n) * ∑ k ∈ Finset.Icc m (m + ((j + 1 : ℕ) : ℤ)), term k := by
            rw [hIcc_eq, Finset.sum_insert hnot_mem, mul_add, add_comm]
  rw [htrunc_eq]
  exact (hshell_ind d).trans (mul_le_mul_right (sum_le_tsum _) _)

/-- Polar `L¹` mass of a homogeneous degree-zero kernel $\Omega \in L^1(\mathbb{S}^{n-1})$ on
$B(0, R)$ ($R > 0$, $n \ge 1$). -/
private lemma setLIntegral_enorm_ball_eq {n : ℕ} (hn : 1 ≤ n)
    {Ω : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ_hom : IsHomogeneousDegZero Ω)
    (hΩ_int : Integrable (Ω ∘ Subtype.val) volume.toSphere) {R : ℝ} (hR : 0 < R) :
    ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, ‖Ω y‖ₑ ∂volume =
      ENNReal.ofReal (R ^ n / n) * ∫⁻ θ, ‖Ω θ.1‖ₑ ∂volume.toSphere := by
  have := nontrivial_euclideanSpace_of_one_le hn
  let E := EuclideanSpace ℝ (Fin n)
  have hmp := volume.measurePreserving_homeomorphUnitSphereProd (E := E)
  rw [finrank_euclideanSpace_fin] at hmp
  let rR : Ioi (0 : ℝ) := ⟨R, hR⟩
  let g_prod : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ) → ℝ≥0∞ :=
    fun p ↦ ‖Ω p.1.1‖ₑ * (Iio rR).indicator (fun _ ↦ 1) p.2
  have hsub_eq : ∫⁻ y in Metric.ball (0 : E) R, ‖Ω y‖ₑ ∂volume =
      ∫⁻ y : ({(0 : E)}ᶜ : Set E),
        g_prod (homeomorphUnitSphereProd E y) ∂(volume.comap Subtype.val) := by
    have h1 := lintegral_subtype_comap (μ := volume) (measurableSet_singleton (0 : E)).compl
      (fun y : E ↦ (Metric.ball (0 : E) R).indicator (fun z ↦ ‖Ω z‖ₑ) y)
    rw [restrict_compl_singleton, lintegral_indicator measurableSet_ball] at h1
    rw [← h1]
    refine lintegral_congr fun y ↦ ?_
    have hy0 : 0 < ‖y.1‖ := norm_pos_iff.mpr y.2
    dsimp [g_prod]
    rw [homeomorphUnitSphereProd_apply_fst_coe, hΩ_hom ‖y.1‖⁻¹ (inv_pos.mpr hy0) y.1]
    by_cases hyR : ‖y.1‖ < R
    · have hlt : (homeomorphUnitSphereProd E y).2 < rR := by
        rw [← Subtype.coe_lt_coe]; simpa [rR, homeomorphUnitSphereProd_apply_snd_coe] using hyR
      have hmem : y.1 ∈ Metric.ball (0 : E) R := by simpa using hyR
      simp [hlt, hmem]
    · have hlt : ¬ ((homeomorphUnitSphereProd E y).2 < rR) := by
        rw [← Subtype.coe_lt_coe]; simpa [rR, homeomorphUnitSphereProd_apply_snd_coe] using hyR
      have hmem : y.1 ∉ Metric.ball (0 : E) R := by simpa using hyR
      simp [hlt, hmem]
  change ∫⁻ y in Metric.ball (0 : E) R, ‖Ω y‖ₑ ∂volume = _
  rw [hsub_eq, hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)]
  have hg_aem : AEMeasurable g_prod (volume.toSphere.prod (Measure.volumeIoiPow (n - 1))) :=
    (hΩ_int.1.eNorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      ((measurable_const.indicator measurableSet_Iio).comp measurable_snd).aemeasurable
  rw [lintegral_prod _ hg_aem]
  have hinner : ∀ θ : Metric.sphere (0 : E) 1,
      ∫⁻ r : Ioi (0 : ℝ), g_prod (θ, r) ∂Measure.volumeIoiPow (n - 1) =
        ‖Ω θ.1‖ₑ * ENNReal.ofReal (R ^ n / n) := fun θ ↦ by
    dsimp [g_prod]
    rw [lintegral_const_mul _ (measurable_const.indicator measurableSet_Iio),
      lintegral_indicator measurableSet_Iio, setLIntegral_one,
      Measure.volumeIoiPow_apply_Iio, Nat.sub_add_cancel hn,
      Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]
  simp_rw [hinner]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]

/-- Pointwise finiteness of `eMaximalRoughSingular Ω f x` for $n \ge 1$, homogeneous degree-zero
$\Omega \in L^1(\mathbb{S}^{n-1})$ with zero average on $\mathbb{S}^{n-1}$, and compactly
supported Lipschitz $f$. -/
private lemma eMaximalRoughSingular_lt_top {n : ℕ} (hn : 1 ≤ n) {K : ℝ≥0}
    {Ω f : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ_hom : IsHomogeneousDegZero Ω)
    (hΩ_int : Integrable (Ω ∘ Subtype.val) volume.toSphere)
    (hΩ_zero : ∫ θ, Ω θ.1 ∂volume.toSphere = 0) (hf_lip : LipschitzWith K f)
    (hf_supp : HasCompactSupport f) (x : EuclideanSpace ℝ (Fin n)) :
    eMaximalRoughSingular Ω f x < ∞ := by
  let c : ℤ → ℝ := fun k ↦ if k ≤ 0 then f x else 0
  refine (eMaximalRoughSingular_le_tsum_ball hn hΩ_hom hΩ_int hΩ_zero hf_lip hf_supp c x).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  set term : ℤ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((2 : ℝ) ^ (-k * (n : ℝ))) *
    ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((2 : ℝ) ^ k),
      ‖Ω y‖ₑ * ‖f (x - y) - c k‖ₑ ∂volume
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim (fun m : ℕ ↦ -(m : ℤ)) (fun m : ℕ ↦ (m : ℤ) + 1)
      invFun := fun k : ℤ ↦ if 0 < k then Sum.inr (k - 1).toNat else Sum.inl (-k).toNat
      left_inv := by rintro (m | m) <;> simp
      right_inv := fun k ↦ by
        by_cases hk : 0 < k
        · simp [hk]
        · simp [hk]; omega }
  rw [← e.tsum_eq, CompleteLattice.summable.tsum_sum CompleteLattice.summable]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · set I_Ω : ℝ≥0∞ := ∫⁻ θ, ‖Ω θ.1‖ₑ ∂volume.toSphere
    have hneg : ∀ m : ℕ, term (e (Sum.inl m)) ≤
        (ENNReal.ofReal ((K : ℝ) / n) * I_Ω) * ENNReal.ofReal (2⁻¹) ^ m := fun m ↦ by
      have hm_le : -(m : ℤ) ≤ 0 := by omega
      have hck : c (-(m : ℤ)) = f x := by simp [c, hm_le]
      have hpt : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((2 : ℝ) ^ (-(m : ℤ))),
          ‖Ω y‖ₑ * ‖f (x - y) - f x‖ₑ ≤
            ENNReal.ofReal ((K : ℝ) * (2 : ℝ) ^ (-(m : ℤ))) * ‖Ω y‖ₑ := fun y hy ↦ by
        rw [mem_ball, dist_zero_right] at hy
        have hlip : ‖f (x - y) - f x‖ ≤ (K : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) :=
          (dist_eq_norm _ _).symm.trans_le ((hf_lip.dist_le_mul _ _).trans
            ((by simp : (K : ℝ) * dist (x - y) x = (K : ℝ) * ‖y‖).trans_le
              (mul_le_mul_of_nonneg_left hy.le (NNReal.coe_nonneg K))))
        rw [mul_comm, ← ofReal_norm (f (x - y) - f x)]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hlip) _
      calc term (e (Sum.inl m))
          ≤ ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * (n : ℝ))) *
              (ENNReal.ofReal ((K : ℝ) * (2 : ℝ) ^ (-(m : ℤ))) *
                ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((2 : ℝ) ^ (-(m : ℤ))),
                  ‖Ω y‖ₑ ∂volume) := by
            dsimp [e, term]; rw [hck]
            simp only [Int.cast_neg, Int.cast_natCast, neg_neg]
            exact mul_le_mul_right ((setLIntegral_mono' measurableSet_ball hpt).trans_eq
              (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)) _
        _ = (ENNReal.ofReal ((K : ℝ) / n) * I_Ω) * ENNReal.ofReal (2⁻¹) ^ m := by
            rw [setLIntegral_enorm_ball_eq hn hΩ_hom hΩ_int (zpow_pos two_pos _)]
            have hreal_id : (2 : ℝ) ^ ((m : ℝ) * (n : ℝ)) * ((K : ℝ) * (2 : ℝ) ^ (-(m : ℤ))) *
                (((2 : ℝ) ^ (-(m : ℤ))) ^ n / (n : ℝ)) =
                ((K : ℝ) / (n : ℝ)) * (2⁻¹) ^ m := by
              have hz1 : (2 : ℝ) ^ (-(m : ℤ)) = (2⁻¹) ^ m := by rw [zpow_neg, zpow_natCast, inv_pow]
              have hmul1 : (2 : ℝ) ^ ((m : ℝ) * (n : ℝ)) * ((2⁻¹ : ℝ) ^ m) ^ n = 1 := by
                rw [← pow_mul, inv_pow, ← Real.rpow_natCast 2 (m * n), Nat.cast_mul,
                  mul_inv_cancel₀ (Real.rpow_pos_of_pos two_pos _).ne']
              rw [hz1]
              calc (2 : ℝ) ^ ((m : ℝ) * (n : ℝ)) * ((K : ℝ) * (2⁻¹) ^ m) *
                    (((2⁻¹) ^ m) ^ n / (n : ℝ))
                  = ((2 : ℝ) ^ ((m : ℝ) * (n : ℝ)) * ((2⁻¹) ^ m) ^ n) *
                      (((K : ℝ) / (n : ℝ)) * (2⁻¹) ^ m) := by ring
                _ = ((K : ℝ) / (n : ℝ)) * (2⁻¹) ^ m := by rw [hmul1, one_mul]
            rw [← mul_assoc, ← mul_assoc,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _),
              ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg two_pos.le _)
                (mul_nonneg (NNReal.coe_nonneg K) (zpow_nonneg two_pos.le _))),
              hreal_id, ENNReal.ofReal_mul (div_nonneg (NNReal.coe_nonneg K) (Nat.cast_nonneg n)),
              ENNReal.ofReal_pow (by positivity)]; ring
    refine (tsum_le_tsum hneg).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΩ_int.2) ?_
    rw [ENNReal.tsum_geometric]
    have hlt1 : ENNReal.ofReal (2⁻¹ : ℝ) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
    exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hlt1)
  · obtain ⟨S₀, hS₀⟩ := hf_supp.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin n))
    obtain ⟨Mf, hMf⟩ := hf_lip.continuous.bounded_above_of_compact_support hf_supp
    have hMf0 : 0 ≤ Mf := (norm_nonneg (f 0)).trans (hMf 0)
    set R_supp : ℝ := ‖x‖ + max 1 S₀ + 1
    have hR_pos : 0 < R_supp := by have := norm_nonneg x; positivity
    set I_supp : ℝ≥0∞ := ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R_supp,
      ‖Ω y‖ₑ ∂volume
    have hI_supp_lt : I_supp < ∞ := by
      dsimp [I_supp]; rw [setLIntegral_enorm_ball_eq hn hΩ_hom hΩ_int hR_pos]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΩ_int.2
    have hpos : ∀ m : ℕ, term (e (Sum.inr m)) ≤
        (ENNReal.ofReal (Mf * 2 ^ (-(n : ℝ))) * I_supp) * ENNReal.ofReal (2 ^ (-(n : ℝ))) ^ m :=
      fun m ↦ by
        have hm_gt : ¬ ((m : ℤ) + 1 ≤ 0) := by omega
        have hck : c ((m : ℤ) + 1) = 0 := by simp [c, hm_gt]
        have hint_le : ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((2 : ℝ) ^ ((m : ℤ) + 1)),
            ‖Ω y‖ₑ * ‖f (x - y) - 0‖ₑ ∂volume ≤ ENNReal.ofReal Mf * I_supp := by
          rw [← lintegral_indicator measurableSet_ball]
          have hrhs : ENNReal.ofReal Mf * I_supp =
              ∫⁻ y, (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R_supp).indicator
                (fun z ↦ ENNReal.ofReal Mf * ‖Ω z‖ₑ) y ∂volume := by
            rw [lintegral_indicator measurableSet_ball,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          rw [hrhs]
          refine lintegral_mono fun y ↦ ?_
          by_cases hy_in : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((2 : ℝ) ^ ((m : ℤ) + 1))
          · rw [indicator_of_mem hy_in, sub_zero]
            by_cases hy_R : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R_supp
            · rw [indicator_of_mem hy_R, mul_comm, ← ofReal_norm (f (x - y))]
              exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hMf (x - y))) _
            · have hxy_out : x - y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) S₀ := by
                rw [mem_ball, dist_zero_right, not_lt] at hy_R ⊢
                have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
                  simpa only [sub_sub_cancel] using norm_sub_le x (x - y)
                have : S₀ ≤ max 1 S₀ := le_max_right 1 S₀
                dsimp [R_supp] at hy_R; linarith
              simp [image_eq_zero_of_notMem_tsupport fun hmem ↦ hxy_out (hS₀ hmem)]
          · simp [hy_in]
        have hexp : (2 : ℝ) ^ (-(((m : ℤ) + 1 : ℤ) : ℝ) * (n : ℝ)) * Mf =
            (Mf * 2 ^ (-(n : ℝ))) * (2 ^ (-(n : ℝ))) ^ m := by
          rw [show -(((m : ℤ) + 1 : ℤ) : ℝ) * (n : ℝ) = -(n : ℝ) + (m : ℝ) * (-(n : ℝ)) by
              push_cast; ring, Real.rpow_add two_pos, mul_comm (2 ^ (-(n : ℝ))) _,
            ← Real.rpow_natCast (2 ^ (-(n : ℝ))) m, ← Real.rpow_mul two_pos.le]; ring_nf
        calc term (e (Sum.inr m))
            ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(((m : ℤ) + 1 : ℤ) : ℝ) * (n : ℝ))) *
                (ENNReal.ofReal Mf * I_supp) := by
              dsimp [e, term]; rw [hck, show -(((m : ℤ) + 1 : ℤ) : ℝ) * (n : ℝ) =
                -((m : ℝ) + 1) * (n : ℝ) by push_cast; ring]
              exact mul_le_mul_right hint_le _
          _ = (ENNReal.ofReal (Mf * 2 ^ (-(n : ℝ))) * I_supp) *
                ENNReal.ofReal (2 ^ (-(n : ℝ))) ^ m := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _), hexp,
                ENNReal.ofReal_mul (mul_nonneg hMf0 (Real.rpow_nonneg two_pos.le _)),
                ENNReal.ofReal_pow (Real.rpow_nonneg two_pos.le _)]; ring
    refine (tsum_le_tsum hpos).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI_supp_lt) ?_
    rw [ENNReal.tsum_geometric]
    have hlt1 : ENNReal.ofReal (2 ^ (-(n : ℝ))) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (Nat.cast_pos.mpr hn)))
    exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hlt1)

/-- Order-boundedness above of $\{|T_{\Omega, t} f(x)| : t > 0\}$ for $n \ge 1$, homogeneous
degree-zero $\Omega \in L^1(\mathbb{S}^{n-1})$ with zero average on $\mathbb{S}^{n-1}$, and
compactly supported Lipschitz $f$. -/
theorem bddAbove_abs_roughSingularTrunc_image_Ioi {n : ℕ} (hn : 1 ≤ n) {K : ℝ≥0}
    {Ω f : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ_hom : IsHomogeneousDegZero Ω)
    (hΩ_int : Integrable (Ω ∘ Subtype.val) volume.toSphere)
    (hΩ_zero : ∫ θ, Ω θ.1 ∂volume.toSphere = 0) (hf_lip : LipschitzWith K f)
    (hf_supp : HasCompactSupport f) (x : EuclideanSpace ℝ (Fin n)) :
    BddAbove ((fun t ↦ |roughSingularTrunc Ω f t x|) '' Set.Ioi 0) := by
  have hlt := eMaximalRoughSingular_lt_top hn hΩ_hom hΩ_int hΩ_zero hf_lip hf_supp x
  refine ⟨(eMaximalRoughSingular Ω f x).toReal, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  dsimp only; rw [← ENNReal.ofReal_le_iff_le_toReal hlt.ne, ← Real.eNorm_eq_ofReal_abs]
  exact le_iSup₂_of_le t ht le_rfl

/-- Exact `ENNReal.ofReal` bridge between `maximalRoughSingular Ω f x` and
`eMaximalRoughSingular Ω f x` for $n \ge 1$, homogeneous degree-zero
$\Omega \in L^1(\mathbb{S}^{n-1})$ with zero average on $\mathbb{S}^{n-1}$, and compactly
supported Lipschitz $f$. -/
theorem ofReal_maximalRoughSingular_eq_eMaximalRoughSingular {n : ℕ} (hn : 1 ≤ n) {K : ℝ≥0}
    {Ω f : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ_hom : IsHomogeneousDegZero Ω)
    (hΩ_int : Integrable (Ω ∘ Subtype.val) volume.toSphere)
    (hΩ_zero : ∫ θ, Ω θ.1 ∂volume.toSphere = 0) (hf_lip : LipschitzWith K f)
    (hf_supp : HasCompactSupport f) (x : EuclideanSpace ℝ (Fin n)) :
    ENNReal.ofReal (maximalRoughSingular Ω f x) = eMaximalRoughSingular Ω f x := by
  have hlt := eMaximalRoughSingular_lt_top hn hΩ_hom hΩ_int hΩ_zero hf_lip hf_supp x
  obtain ⟨M, hM⟩ := bddAbove_abs_roughSingularTrunc_image_Ioi hn hΩ_hom hΩ_int hΩ_zero
    hf_lip hf_supp x
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ⟨1, zero_lt_one, rfl⟩)
  set g : ℝ → ℝ := fun t ↦ ⨆ (_ : t ∈ Set.Ioi (0 : ℝ)), |roughSingularTrunc Ω f t x|
  have hg_pos : ∀ {t : ℝ}, 0 < t → g t = |roughSingularTrunc Ω f t x| := fun {t} ht ↦ by
    have : Unique (t ∈ Set.Ioi (0 : ℝ)) := ⟨⟨ht⟩, fun _ ↦ rfl⟩; exact ciSup_unique
  have hg_nonpos : ∀ {t : ℝ}, ¬ (0 < t) → g t = 0 := fun {t} ht ↦ by
    have : IsEmpty (t ∈ Set.Ioi (0 : ℝ)) := ⟨ht⟩; exact Real.iSup_of_isEmpty _
  have hg_bdd : BddAbove (range g) := ⟨M, by
    rintro _ ⟨t, rfl⟩; by_cases ht : 0 < t
    · rw [hg_pos ht]; exact hM ⟨t, ht, rfl⟩
    · rw [hg_nonpos ht]; exact hM0⟩
  refine le_antisymm ?_ ?_
  · rw [← ENNReal.ofReal_toReal hlt.ne, maximalRoughSingular_apply]
    refine ENNReal.ofReal_le_ofReal (ciSup_le fun t ↦ ?_)
    change g t ≤ _
    by_cases ht : 0 < t
    · rw [hg_pos ht, ← ENNReal.ofReal_le_iff_le_toReal hlt.ne, ← Real.eNorm_eq_ofReal_abs]
      exact le_iSup₂_of_le t ht le_rfl
    · rw [hg_nonpos ht]; exact ENNReal.toReal_nonneg
  · rw [eMaximalRoughSingular_apply]
    refine iSup₂_le fun t (ht : 0 < t) ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hg_pos ht, maximalRoughSingular_apply]
    exact le_ciSup hg_bdd t

end RoughSingular

/-! ### 2. Dyadic-Holes Telescoping and $A_1$ Annulus-to-Potential Bounds -/

section DyadicHolesAndShells

/-- **Local $\mathbb{N}$-indexed dyadic-holes inequality** on $B_k = B(x, 2^{-k} R)$: for $n \ge 1$,
$\alpha < n$, $R > 0$, $x \in \mathbb{R}^n$, and any $g : \mathbb{R}^n \to [0, \infty]$ (with no
measurability or finiteness assumptions),
$$\sum_{k \in \mathbb{N}} \frac{(2^{-k} R)^\alpha}{|B_k|} \int_{B_k} g(y)\,\mathrm{d}y
  \le \frac{1}{1 - 2^{\alpha - n}} \sum_{k \in \mathbb{N}}
    \frac{(2^{-k} R)^\alpha}{|B_k|} \int_{B_k \setminus B_{k+1}} g(y)\,\mathrm{d}y.$$ -/
theorem tsum_nat_ball_lintegral_le_annulus {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hαn : α < (n : ℝ))
    {R : ℝ} (hR : 0 < R) (x : EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    (∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-(k : ℤ)) * R) ^ α) /
        volume (Metric.ball x ((2 : ℝ) ^ (-(k : ℤ)) * R)) *
        ∫⁻ y in Metric.ball x ((2 : ℝ) ^ (-(k : ℤ)) * R), g y ∂volume) ≤
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (α - (n : ℝ)))⁻¹) *
        ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-(k : ℤ)) * R) ^ α) /
          volume (Metric.ball x ((2 : ℝ) ^ (-(k : ℤ)) * R)) *
          ∫⁻ y in Metric.ball x ((2 : ℝ) ^ (-(k : ℤ)) * R) \
            Metric.ball x ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * R), g y ∂volume := by
  let r : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-(k : ℤ)) * R
  have hr_pos : ∀ k, 0 < r k := fun k ↦ mul_pos (zpow_pos two_pos _) hR
  let B : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦ Metric.ball x (r k)
  let A : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun j ↦ B j \ B (j + 1)
  have hr_anti : Antitone r := fun i j hij ↦
    mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two (by omega)) hR.le
  have hA_meas : ∀ j, MeasurableSet (A j) := fun _ ↦ measurableSet_ball.diff measurableSet_ball
  have hA_disj : Pairwise (Disjoint on A) := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨h2, _⟩ ↦ h1 (ball_subset_ball (hr_anti hlt) h2)
    · exact (hij rfl).elim
    · exact Set.disjoint_left.mpr fun _ ⟨h1, _⟩ ⟨_, h2⟩ ↦ h2 (ball_subset_ball (hr_anti hgt) h1)
  have hBk_union : ∀ k : ℕ, B k \ {x} = ⋃ m : ℕ, A (k + m) := fun k ↦ by
    ext y; simp only [B, A, Set.mem_sdiff, mem_singleton_iff, mem_iUnion, mem_ball]
    refine ⟨fun ⟨hy_in, hyx⟩ ↦ ?_, fun ⟨m, hy_in, hy_out⟩ ↦ ?_⟩
    · have hd_pos : 0 < dist y x := dist_pos.mpr hyx
      obtain ⟨N, hN⟩ := exists_nat_gt (Real.logb 2 (r k / dist y x))
      have hex : ∃ m : ℕ, r (k + m + 1) ≤ dist y x := by
        refine ⟨N, ?_⟩
        have hr_step : r (k + N + 1) = r k / (2 : ℝ) ^ (N + 1) := by
          dsimp [r]
          rw [show -((k : ℤ) + (N : ℤ) + 1) = -(k : ℤ) - ((N + 1 : ℕ) : ℤ) by omega,
            zpow_sub₀ two_pos.ne', zpow_natCast]
          ring
        rw [hr_step, div_le_iff₀ (pow_pos two_pos (N + 1)), ← div_le_iff₀' hd_pos]
        have hpos_div : 0 < r k / dist y x := div_pos (hr_pos k) hd_pos
        calc r k / dist y x = (2 : ℝ) ^ Real.logb 2 (r k / dist y x) :=
              (Real.rpow_logb two_pos (by norm_num) hpos_div).symm
          _ ≤ (2 : ℝ) ^ ((N + 1 : ℕ) : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)
          _ = (2 : ℝ) ^ (N + 1) := Real.rpow_natCast 2 (N + 1)
      classical
      let m := Nat.find hex
      refine ⟨m, ?_, not_lt.mpr (Nat.find_spec hex)⟩
      rcases eq_or_ne m 0 with hm0 | hm0
      · rw [hm0]; simpa using hy_in
      · obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        have hlt_m : m' < m := by omega
        have hmin := not_le.mp (Nat.find_min hex hlt_m)
        rw [hm']; simpa [Nat.add_assoc] using hmin
    · refine ⟨lt_of_lt_of_le hy_in (hr_anti (Nat.le_add_right k m)), ?_⟩
      rintro rfl; simp [hr_pos] at hy_out
  have hBk_int : ∀ k : ℕ, ∫⁻ y in B k, g y ∂volume = ∑' m : ℕ, ∫⁻ y in A (k + m), g y ∂volume :=
    fun k ↦ by
      have hsdiff : volume.restrict (B k) = volume.restrict (B k \ {x}) :=
        (Measure.restrict_congr_set (sdiff_ae_eq_self.mpr
          (measure_mono_null inter_subset_right (volume_singleton_eq_zero hn x)))).symm
      rw [hsdiff, hBk_union k, lintegral_iUnion (fun m ↦ hA_meas (k + m))
        (fun i j hij ↦ hA_disj (by omega))]
  have hscale : ∀ k m : ℕ, ENNReal.ofReal (r k ^ α) / volume (B k) =
      ENNReal.ofReal ((2 : ℝ) ^ (α - (n : ℝ))) ^ m *
        (ENNReal.ofReal (r (k + m) ^ α) / volume (B (k + m))) := fun k m ↦ by
    have hr_rel : r k = (2 : ℝ) ^ m * r (k + m) := by
      dsimp [r]; rw [← mul_assoc, ← zpow_natCast 2 m, ← zpow_add₀ two_pos.ne']
      congr 2; omega
    have hvol_rel : volume (B k) = ENNReal.ofReal (((2 : ℝ) ^ m) ^ n) * volume (B (k + m)) := by
      dsimp [B]; rw [hr_rel]; exact volume_ball_mul x (pow_pos two_pos m) (hr_pos (k + m))
    have h2mn_pos : 0 < ((2 : ℝ) ^ m) ^ n := pow_pos (pow_pos two_pos m) n
    have h2mn0 : ENNReal.ofReal (((2 : ℝ) ^ m) ^ n) ≠ 0 := (ENNReal.ofReal_pos.mpr h2mn_pos).ne'
    have hpow_id : ((2 : ℝ) ^ m) ^ α * (((2 : ℝ) ^ m) ^ n)⁻¹ =
        ((2 : ℝ) ^ (α - (n : ℝ))) ^ m := by
      rw [← pow_mul, ← Real.rpow_natCast 2 (m * n), ← Real.rpow_neg two_pos.le,
        ← Real.rpow_natCast 2 m, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos,
        ← Real.rpow_natCast ((2 : ℝ) ^ (α - (n : ℝ))) m, ← Real.rpow_mul two_pos.le]
      congr 1; push_cast; ring
    rw [hvol_rel, hr_rel, Real.mul_rpow (pow_nonneg two_pos.le m) (hr_pos (k + m)).le,
      ENNReal.ofReal_mul (Real.rpow_nonneg (pow_nonneg two_pos.le m) α),
      ENNReal.div_eq_inv_mul, ENNReal.mul_inv (.inl h2mn0) (.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_inv_of_pos h2mn_pos]
    calc (ENNReal.ofReal (((2 : ℝ) ^ m) ^ n)⁻¹ * (volume (B (k + m)))⁻¹) *
            (ENNReal.ofReal (((2 : ℝ) ^ m) ^ α) * ENNReal.ofReal (r (k + m) ^ α))
        = (ENNReal.ofReal (((2 : ℝ) ^ m) ^ α) * ENNReal.ofReal (((2 : ℝ) ^ m) ^ n)⁻¹) *
            ((volume (B (k + m)))⁻¹ * ENNReal.ofReal (r (k + m) ^ α)) := by ring
      _ = ENNReal.ofReal ((2 : ℝ) ^ (α - (n : ℝ))) ^ m *
            (ENNReal.ofReal (r (k + m) ^ α) / volume (B (k + m))) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (pow_nonneg two_pos.le m) α), hpow_id,
            ENNReal.ofReal_pow (Real.rpow_nonneg two_pos.le _), ENNReal.div_eq_inv_mul]
  set term_A : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (r j ^ α) / volume (B j) *
    ∫⁻ y in A j, g y ∂volume
  have hgeom : ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (α - (n : ℝ))) ^ m =
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (α - (n : ℝ)))⁻¹) := by
    have hlt1 : (2 : ℝ) ^ (α - (n : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hαn)
    rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (Real.rpow_nonneg two_pos.le _),
      ENNReal.ofReal_inv_of_pos (sub_pos.mpr hlt1)]
  calc ∑' k : ℕ, ENNReal.ofReal (r k ^ α) / volume (B k) * ∫⁻ y in B k, g y ∂volume
      = ∑' k : ℕ, ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (α - (n : ℝ))) ^ m * term_A (k + m) := by
        refine tsum_congr fun k ↦ ?_
        rw [hBk_int k, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun m ↦ by rw [hscale k m]; dsimp [term_A]; ring
    _ = ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (α - (n : ℝ))) ^ m * ∑' k : ℕ, term_A (k + m) := by
        rw [tsum_comm]
        exact tsum_congr fun _ ↦ ENNReal.tsum_mul_left
    _ ≤ ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (α - (n : ℝ))) ^ m * ∑' j : ℕ, term_A j :=
        tsum_le_tsum fun m ↦ mul_le_mul_right
          (tsum_comp_le_tsum_of_injective (add_left_injective m) term_A) _
    _ = ENNReal.ofReal ((1 - (2 : ℝ) ^ (α - (n : ℝ)))⁻¹) * ∑' j : ℕ, term_A j := by
        rw [ENNReal.tsum_mul_right, hgeom]

/-- Dimension-uniform specialization ($2 \le n$, $\alpha \le 1$) of the local $\mathbb{N}$-indexed
dyadic-holes inequality with constant $2$. -/
theorem tsum_nat_ball_lintegral_le_two_mul_annulus {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα1 : α ≤ 1)
    {R : ℝ} (hR : 0 < R) (x : EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    (∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-(k : ℤ)) * R) ^ α) /
        volume (Metric.ball x ((2 : ℝ) ^ (-(k : ℤ)) * R)) *
        ∫⁻ y in Metric.ball x ((2 : ℝ) ^ (-(k : ℤ)) * R), g y ∂volume) ≤
      2 * ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-(k : ℤ)) * R) ^ α) /
          volume (Metric.ball x ((2 : ℝ) ^ (-(k : ℤ)) * R)) *
          ∫⁻ y in Metric.ball x ((2 : ℝ) ^ (-(k : ℤ)) * R) \
            Metric.ball x ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * R), g y ∂volume := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hαn : α < (n : ℝ) := by linarith
  refine (tsum_nat_ball_lintegral_le_annulus (by omega) hαn hR x g).trans (mul_le_mul_left ?_ _)
  have hpow_le : (2 : ℝ) ^ (α - (n : ℝ)) ≤ 1 / 2 :=
    (Real.rpow_le_rpow_of_exponent_le (z := (-1 : ℝ)) one_le_two (by linarith)).trans_eq
      (by norm_num)
  have hinv_le : (1 - (2 : ℝ) ^ (α - (n : ℝ)))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  simpa using ENNReal.ofReal_le_ofReal hinv_le

/-- **Global $\mathbb{Z}$-indexed dyadic-holes identity** on $B_k = B(x, 2^k)$: for $n \ge 1$,
$\alpha < n$, $x \in \mathbb{R}^n$, and any $g : \mathbb{R}^n \to [0, \infty]$ (with no
measurability or finiteness assumptions),
$$\sum_{k \in \mathbb{Z}} \frac{(2^k)^\alpha}{|B_k|} \int_{B_k} g(y)\,\mathrm{d}y
  = \frac{1}{1 - 2^{\alpha - n}} \sum_{k \in \mathbb{Z}}
    \frac{(2^k)^\alpha}{|B_k|} \int_{B_k \setminus B_{k-1}} g(y)\,\mathrm{d}y.$$ -/
theorem tsum_int_ball_lintegral_eq_annulus {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hαn : α < (n : ℝ))
    (x : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    (∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ α) /
        volume (Metric.ball x ((2 : ℝ) ^ k)) *
        ∫⁻ y in Metric.ball x ((2 : ℝ) ^ k), g y ∂volume) =
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (α - (n : ℝ)))⁻¹) *
        ∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ α) /
          volume (Metric.ball x ((2 : ℝ) ^ k)) *
          ∫⁻ y in Metric.ball x ((2 : ℝ) ^ k) \ Metric.ball x ((2 : ℝ) ^ (k - 1)),
            g y ∂volume := by
  let B : ℤ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦ Metric.ball x ((2 : ℝ) ^ k)
  let A : ℤ → Set (EuclideanSpace ℝ (Fin n)) := fun j ↦ B j \ B (j - 1)
  have hA_meas : ∀ j, MeasurableSet (A j) := fun _ ↦ measurableSet_ball.diff measurableSet_ball
  have hA_disj : Pairwise (Disjoint on A) := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact Set.disjoint_left.mpr fun _ ⟨h1, _⟩ ⟨_, h2⟩ ↦
        h2 (ball_subset_ball (zpow_le_zpow_right₀ one_le_two (by omega)) h1)
    · exact (hij rfl).elim
    · exact Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨h2, _⟩ ↦
        h1 (ball_subset_ball (zpow_le_zpow_right₀ one_le_two (by omega)) h2)
  have hBk_union : ∀ k : ℤ, B k \ {x} = ⋃ m : ℕ, A (k - (m : ℤ)) := fun k ↦ by
    ext y; simp only [B, A, Set.mem_sdiff, mem_singleton_iff, mem_iUnion, mem_ball]
    refine ⟨fun ⟨hy_in, hyx⟩ ↦ ?_, fun ⟨m, hy_in, hy_out⟩ ↦ ?_⟩
    · have hd_pos : 0 < dist y x := dist_pos.mpr hyx
      obtain ⟨N, hN⟩ := exists_nat_gt (Real.logb 2 ((2 : ℝ) ^ k / dist y x))
      have hex : ∃ m : ℕ, (2 : ℝ) ^ (k - (m : ℤ) - 1) ≤ dist y x := by
        refine ⟨N, ?_⟩
        have hstep : (2 : ℝ) ^ (k - (N : ℤ) - 1) = (2 : ℝ) ^ k / (2 : ℝ) ^ (N + 1) := by
          rw [div_eq_mul_inv, ← zpow_natCast 2 (N + 1), ← zpow_neg, ← zpow_add₀ two_pos.ne']
          congr 1; omega
        rw [hstep, div_le_iff₀ (pow_pos two_pos (N + 1)), ← div_le_iff₀' hd_pos]
        have hpos_div : 0 < (2 : ℝ) ^ k / dist y x := div_pos (zpow_pos two_pos k) hd_pos
        calc (2 : ℝ) ^ k / dist y x = (2 : ℝ) ^ Real.logb 2 ((2 : ℝ) ^ k / dist y x) :=
              (Real.rpow_logb two_pos (by norm_num) hpos_div).symm
          _ ≤ (2 : ℝ) ^ ((N + 1 : ℕ) : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)
          _ = (2 : ℝ) ^ (N + 1) := Real.rpow_natCast 2 (N + 1)
      classical
      let m := Nat.find hex
      refine ⟨m, ?_, not_lt.mpr (Nat.find_spec hex)⟩
      rcases eq_or_ne m 0 with hm0 | hm0
      · rw [hm0]; simpa using hy_in
      · obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        have hlt_m : m' < m := by omega
        have hmin := not_le.mp (Nat.find_min hex hlt_m)
        have heq_idx : k - ((m' + 1 : ℕ) : ℤ) = k - (m' : ℤ) - 1 := by omega
        rw [hm']; rwa [heq_idx]
    · refine ⟨lt_of_lt_of_le hy_in (zpow_le_zpow_right₀ one_le_two (by omega)), ?_⟩
      rintro rfl
      exact hy_out (by simpa using zpow_pos (two_pos : (0 : ℝ) < 2) (k - (m : ℤ) - 1))
  have hBk_int : ∀ k : ℤ, ∫⁻ y in B k, g y ∂volume =
      ∑' m : ℕ, ∫⁻ y in A (k - (m : ℤ)), g y ∂volume := fun k ↦ by
    have hsdiff : volume.restrict (B k) = volume.restrict (B k \ {x}) :=
      (Measure.restrict_congr_set (sdiff_ae_eq_self.mpr
        (measure_mono_null inter_subset_right (volume_singleton_eq_zero hn x)))).symm
    rw [hsdiff, hBk_union k]
    exact lintegral_iUnion (s := fun m : ℕ ↦ A (k - (m : ℤ)))
      (fun m ↦ hA_meas (k - (m : ℤ))) (fun _ _ hij ↦ hA_disj (by omega)) g
  have hscale : ∀ (k : ℤ) (m : ℕ), ENNReal.ofReal (((2 : ℝ) ^ k) ^ α) / volume (B k) =
      ENNReal.ofReal ((2 : ℝ) ^ (α - (n : ℝ))) ^ m *
        (ENNReal.ofReal (((2 : ℝ) ^ (k - (m : ℤ))) ^ α) / volume (B (k - (m : ℤ)))) :=
    fun k m ↦ by
      have hr_rel : (2 : ℝ) ^ k = (2 : ℝ) ^ m * (2 : ℝ) ^ (k - (m : ℤ)) := by
        rw [← zpow_natCast 2 m, ← zpow_add₀ two_pos.ne']; congr 1; omega
      have hvol_rel : volume (B k) =
          ENNReal.ofReal (((2 : ℝ) ^ m) ^ n) * volume (B (k - (m : ℤ))) := by
        dsimp [B]; rw [hr_rel]; exact volume_ball_mul x (pow_pos two_pos m) (zpow_pos two_pos _)
      have h2mn_pos : 0 < ((2 : ℝ) ^ m) ^ n := pow_pos (pow_pos two_pos m) n
      have h2mn0 : ENNReal.ofReal (((2 : ℝ) ^ m) ^ n) ≠ 0 := (ENNReal.ofReal_pos.mpr h2mn_pos).ne'
      have hpow_id : ((2 : ℝ) ^ m) ^ α * (((2 : ℝ) ^ m) ^ n)⁻¹ =
          ((2 : ℝ) ^ (α - (n : ℝ))) ^ m := by
        rw [← pow_mul, ← Real.rpow_natCast 2 (m * n), ← Real.rpow_neg two_pos.le,
          ← Real.rpow_natCast 2 m, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos,
          ← Real.rpow_natCast ((2 : ℝ) ^ (α - (n : ℝ))) m, ← Real.rpow_mul two_pos.le]
        congr 1; push_cast; ring
      rw [hvol_rel, hr_rel, Real.mul_rpow (pow_nonneg two_pos.le m) (zpow_nonneg two_pos.le _),
        ENNReal.ofReal_mul (Real.rpow_nonneg (pow_nonneg two_pos.le m) α),
        ENNReal.div_eq_inv_mul, ENNReal.mul_inv (.inl h2mn0) (.inl ENNReal.ofReal_ne_top),
        ← ENNReal.ofReal_inv_of_pos h2mn_pos]
      calc (ENNReal.ofReal (((2 : ℝ) ^ m) ^ n)⁻¹ * (volume (B (k - (m : ℤ))))⁻¹) *
              (ENNReal.ofReal (((2 : ℝ) ^ m) ^ α) *
                ENNReal.ofReal (((2 : ℝ) ^ (k - (m : ℤ))) ^ α))
          = (ENNReal.ofReal (((2 : ℝ) ^ m) ^ α) * ENNReal.ofReal (((2 : ℝ) ^ m) ^ n)⁻¹) *
              ((volume (B (k - (m : ℤ))))⁻¹ *
                ENNReal.ofReal (((2 : ℝ) ^ (k - (m : ℤ))) ^ α)) := by ring
        _ = ENNReal.ofReal ((2 : ℝ) ^ (α - (n : ℝ))) ^ m *
              (ENNReal.ofReal (((2 : ℝ) ^ (k - (m : ℤ))) ^ α) / volume (B (k - (m : ℤ)))) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (pow_nonneg two_pos.le m) α), hpow_id,
              ENNReal.ofReal_pow (Real.rpow_nonneg two_pos.le _), ENNReal.div_eq_inv_mul]
  set term_A : ℤ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (((2 : ℝ) ^ j) ^ α) / volume (B j) *
    ∫⁻ y in A j, g y ∂volume
  have hgeom : ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (α - (n : ℝ))) ^ m =
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (α - (n : ℝ)))⁻¹) := by
    have hlt1 : (2 : ℝ) ^ (α - (n : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hαn)
    rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (Real.rpow_nonneg two_pos.le _),
      ENNReal.ofReal_inv_of_pos (sub_pos.mpr hlt1)]
  calc ∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ α) / volume (B k) * ∫⁻ y in B k, g y ∂volume
      = ∑' k : ℤ, ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (α - (n : ℝ))) ^ m *
          term_A (k - (m : ℤ)) := by
        refine tsum_congr fun k ↦ ?_
        rw [hBk_int k, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun m ↦ by rw [hscale k m]; dsimp [term_A]; ring
    _ = ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (α - (n : ℝ))) ^ m *
          ∑' k : ℤ, term_A (k - (m : ℤ)) := by
        rw [tsum_comm]
        exact tsum_congr fun _ ↦ ENNReal.tsum_mul_left
    _ = ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (α - (n : ℝ))) ^ m * ∑' j : ℤ, term_A j := by
        refine tsum_congr fun m ↦ ?_
        congr 1
        exact (Equiv.subRight (m : ℤ)).tsum_eq term_A
    _ = ENNReal.ofReal ((1 - (2 : ℝ) ^ (α - (n : ℝ)))⁻¹) * ∑' j : ℤ, term_A j := by
        rw [ENNReal.tsum_mul_right, hgeom]

/-- Dimension-uniform specialization ($2 \le n$, $\alpha \le 1$) of the global
$\mathbb{Z}$-indexed dyadic-holes identity with constant $2$. -/
theorem tsum_int_ball_lintegral_le_two_mul_annulus {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα1 : α ≤ 1)
    (x : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    (∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ α) /
        volume (Metric.ball x ((2 : ℝ) ^ k)) *
        ∫⁻ y in Metric.ball x ((2 : ℝ) ^ k), g y ∂volume) ≤
      2 * ∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ α) /
          volume (Metric.ball x ((2 : ℝ) ^ k)) *
          ∫⁻ y in Metric.ball x ((2 : ℝ) ^ k) \ Metric.ball x ((2 : ℝ) ^ (k - 1)),
            g y ∂volume := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hαn : α < (n : ℝ) := by linarith
  rw [tsum_int_ball_lintegral_eq_annulus (by omega) hαn x g]
  refine mul_le_mul_left ?_ _
  have hpow_le : (2 : ℝ) ^ (α - (n : ℝ)) ≤ 1 / 2 :=
    (Real.rpow_le_rpow_of_exponent_le (z := (-1 : ℝ)) one_le_two (by linarith)).trans_eq
      (by norm_num)
  have hinv_le : (1 - (2 : ℝ) ^ (α - (n : ℝ)))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  simpa using ENNReal.ofReal_le_ofReal hinv_le

/-- **$A_1$ shell-to-potential estimate**: on any dyadic annulus $B(x, 2 r) \setminus B(x, r)$
($r > 0$), for $w \in A_1$, $\alpha > 0$, and any $g : \mathbb{R}^n \to [0, \infty]$,
$$\frac{(2 r)^\alpha}{|B(x, 2 r)|} \int_{B(x, 2 r) \setminus B(x, r)} g(y)\,\mathrm{d}y
  \le 2^\alpha [w]_{A_1} \int_{B(x, 2 r) \setminus B(x, r)}
    \frac{\|x - y\|^\alpha}{w(B(x, \|x - y\|))} g(y)\,w(y)\,\mathrm{d}y.$$ -/
theorem div_volume_setLIntegral_annulus_le_withDensity {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hw : MeasureTheory.IsMuckenhouptOne volume w)
    {α r : ℝ} (hα : 0 < α) (hr : 0 < r) (x : EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    ENNReal.ofReal ((2 * r) ^ α) / volume (Metric.ball x (2 * r)) *
        ∫⁻ y in Metric.ball x (2 * r) \ Metric.ball x r, g y ∂volume ≤
      ENNReal.ofReal (2 ^ α) * MeasureTheory.muckenhouptOneConst volume w *
        ∫⁻ y in Metric.ball x (2 * r) \ Metric.ball x r,
          ENNReal.ofReal (‖x - y‖ ^ α) /
            (volume.withDensity w) (Metric.ball x ‖x - y‖) * g y
          ∂(volume.withDensity w) := by
  set B₂ := Metric.ball x (2 * r)
  set A := B₂ \ Metric.ball x r
  set μw := volume.withDensity w
  have h2r : 0 < 2 * r := by positivity
  have hA_meas : MeasurableSet A := measurableSet_ball.diff measurableSet_ball
  have hμw_pos : 0 < μw B₂ := withDensity_ball_pos_of_isMuckenhouptOne hw x h2r
  have hμw_top : μw B₂ < ∞ := withDensity_ball_lt_top_of_isMuckenhouptOne hw x h2r
  let K_ker : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal (‖x - y‖ ^ α) / μw (Metric.ball x ‖x - y‖) * g y
  have hwd_eq : ∫⁻ y in A, K_ker y ∂μw = ∫⁻ y in A, w y * K_ker y ∂volume :=
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ volume hw.1.restrict K_ker
      hA_meas (ae_restrict_of_ae (hw.2.1.mono fun _ hs ↦ hs.2))
  have hlhs_const : ENNReal.ofReal ((2 * r) ^ α) / volume B₂ ≠ ∞ :=
    ENNReal.div_ne_top ENNReal.ofReal_ne_top (Metric.measure_ball_pos volume x h2r).ne'
  have hK_fin : MeasureTheory.muckenhouptOneConst volume w < ∞ :=
    (MeasureTheory.isMuckenhouptOne_iff_muckenhouptOneConst_lt_top.mp hw).2.2
  have hrhs_const : ENNReal.ofReal (2 ^ α) * MeasureTheory.muckenhouptOneConst volume w ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK_fin.ne
  rw [hwd_eq, ← lintegral_const_mul' _ _ hlhs_const, ← lintegral_const_mul' _ _ hrhs_const]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae
    (MeasureTheory.ae_uncenteredMaximalFunction_le_muckenhouptOneConst_mul hw.2.1),
    ae_restrict_mem hA_meas] with y hy_max ⟨hy_in, hy_out⟩
  have havg_le : μw B₂ / volume B₂ ≤ MeasureTheory.muckenhouptOneConst volume w * w y := by
    have havg_eq : μw B₂ / volume B₂ = ⨍⁻ z in B₂, w z ∂volume := by
      rw [setLAverage_eq, withDensity_apply _ measurableSet_ball]
    have hmax_le : ⨍⁻ z in B₂, w z ∂volume ≤ TauCeti.uncenteredMaximalFunction volume w y := by
      simpa only [eNorm_eq_self] using
        TauCeti.setLAverage_le_uncenteredMaximalFunction (μ := volume) w hy_in
    exact havg_eq ▸ hmax_le.trans hy_max
  have hvol_inv : (volume B₂)⁻¹ ≤
      MeasureTheory.muckenhouptOneConst volume w * (μw B₂)⁻¹ * w y := by
    calc (volume B₂)⁻¹ = (μw B₂)⁻¹ * (μw B₂ / volume B₂) := by
          rw [ENNReal.div_eq_inv_mul,
            show (μw B₂)⁻¹ * ((volume B₂)⁻¹ * μw B₂) =
              ((μw B₂)⁻¹ * μw B₂) * (volume B₂)⁻¹ by ring,
            ENNReal.inv_mul_cancel hμw_pos.ne' hμw_top.ne, one_mul]
      _ ≤ (μw B₂)⁻¹ * (MeasureTheory.muckenhouptOneConst volume w * w y) :=
          mul_le_mul_right havg_le _
      _ = MeasureTheory.muckenhouptOneConst volume w * (μw B₂)⁻¹ * w y := by ring
  rw [mem_ball, dist_comm, dist_eq_norm] at hy_in hy_out
  push Not at hy_out
  have hr_pow : ENNReal.ofReal ((2 * r) ^ α) ≤
      ENNReal.ofReal (2 ^ α) * ENNReal.ofReal (‖x - y‖ ^ α) := by
    rw [Real.mul_rpow two_pos.le hr.le, ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le α)]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hr.le hy_out hα.le)) _
  have hball_inv : (μw B₂)⁻¹ ≤ (μw (Metric.ball x ‖x - y‖))⁻¹ :=
    ENNReal.inv_le_inv.mpr (measure_mono (ball_subset_ball hy_in.le))
  dsimp [K_ker]
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
  calc ((volume B₂)⁻¹ * ENNReal.ofReal ((2 * r) ^ α)) * g y
      ≤ ((MeasureTheory.muckenhouptOneConst volume w * (μw B₂)⁻¹ * w y) *
          (ENNReal.ofReal (2 ^ α) * ENNReal.ofReal (‖x - y‖ ^ α))) * g y :=
        mul_le_mul_left (mul_le_mul' hvol_inv hr_pow) _
    _ ≤ ((MeasureTheory.muckenhouptOneConst volume w *
          (μw (Metric.ball x ‖x - y‖))⁻¹ * w y) *
          (ENNReal.ofReal (2 ^ α) * ENNReal.ofReal (‖x - y‖ ^ α))) * g y :=
        mul_le_mul_left (mul_le_mul_left
          (mul_le_mul_left (mul_le_mul_right hball_inv _) _) _) _
    _ = ENNReal.ofReal (2 ^ α) * MeasureTheory.muckenhouptOneConst volume w *
          (w y * ((μw (Metric.ball x ‖x - y‖))⁻¹ * ENNReal.ofReal (‖x - y‖ ^ α) * g y)) := by ring

/-- Combined local $\mathbb{N}$-dyadic-sum to `eFracPotentialOp` bound on $B(x, R)$ ($R > 0$,
$n \ge 1$, $0 < \alpha < n$, $w \in A_1$). -/
theorem tsum_nat_ball_lintegral_le_eFracPotentialOp {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ)) {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hw : MeasureTheory.IsMuckenhouptOne volume w) {R : ℝ} (hR : 0 < R)
    (x : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    (∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-(k : ℤ)) * R) ^ α) /
        volume (Metric.ball x ((2 : ℝ) ^ (-(k : ℤ)) * R)) *
        ∫⁻ y in Metric.ball x ((2 : ℝ) ^ (-(k : ℤ)) * R), g y ∂volume) ≤
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (α - (n : ℝ)))⁻¹ * 2 ^ α) *
        MeasureTheory.muckenhouptOneConst volume w *
        eFracPotentialOp w α ((Metric.ball x R).indicator g) x := by
  let r : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-(k : ℤ)) * R
  let A : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun k ↦ Metric.ball x (r k) \ Metric.ball x (r (k + 1))
  have hr_anti : Antitone r := fun _ _ hij ↦
    mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two (by omega)) hR.le
  have hA_meas : ∀ k, MeasurableSet (A k) := fun _ ↦ measurableSet_ball.diff measurableSet_ball
  have hA_disj : Pairwise (Disjoint on A) := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨h2, _⟩ ↦ h1 (ball_subset_ball (hr_anti hlt) h2)
    · exact (hij rfl).elim
    · exact Set.disjoint_left.mpr fun _ ⟨h1, _⟩ ⟨_, h2⟩ ↦ h2 (ball_subset_ball (hr_anti hgt) h1)
  have h2rk : ∀ k : ℕ, 2 * r (k + 1) = r k := fun k ↦ by
    dsimp [r]; rw [show -((k : ℤ) + 1) = -(k : ℤ) - 1 by omega, zpow_sub_one₀ two_pos.ne']; ring
  have hshell : ∀ k : ℕ,
      ENNReal.ofReal ((r k) ^ α) / volume (Metric.ball x (r k)) * ∫⁻ y in A k, g y ∂volume ≤
        (ENNReal.ofReal (2 ^ α) * MeasureTheory.muckenhouptOneConst volume w) *
          ∫⁻ y in A k, ENNReal.ofReal (‖x - y‖ ^ α) /
            (volume.withDensity w) (Metric.ball x ‖x - y‖) *
            ((Metric.ball x R).indicator g y) ∂(volume.withDensity w) := fun k ↦ by
    have hsubR : A k ⊆ Metric.ball x R := fun y ⟨hy, _⟩ ↦
      ball_subset_ball (by simpa [r] using hr_anti (Nat.zero_le k)) hy
    rw [setLIntegral_congr_fun (hA_meas k) fun y hy ↦ (indicator_of_mem (hsubR hy) g).symm]
    dsimp [A]; rw [← h2rk k]
    exact div_volume_setLIntegral_annulus_le_withDensity hw hα0 (mul_pos (zpow_pos two_pos _) hR) x
      ((Metric.ball x R).indicator g)
  have hunion_le : (∑' k : ℕ, ∫⁻ y in A k, ENNReal.ofReal (‖x - y‖ ^ α) /
        (volume.withDensity w) (Metric.ball x ‖x - y‖) *
        ((Metric.ball x R).indicator g y) ∂(volume.withDensity w)) ≤
      eFracPotentialOp w α ((Metric.ball x R).indicator g) x := by
    rw [← lintegral_iUnion hA_meas hA_disj, eFracPotentialOp_apply]
    exact setLIntegral_le_lintegral _ _
  have hinv_nn : 0 ≤ (1 - (2 : ℝ) ^ (α - (n : ℝ)))⁻¹ :=
    inv_nonneg.mpr (sub_nonneg.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
      (sub_neg.mpr hαn)).le)
  refine (tsum_nat_ball_lintegral_le_annulus hn hαn hR x g).trans ?_
  calc ENNReal.ofReal ((1 - (2 : ℝ) ^ (α - (n : ℝ)))⁻¹) *
          ∑' k : ℕ, ENNReal.ofReal ((r k) ^ α) / volume (Metric.ball x (r k)) *
            ∫⁻ y in A k, g y ∂volume
      ≤ ENNReal.ofReal ((1 - (2 : ℝ) ^ (α - (n : ℝ)))⁻¹) *
          ((ENNReal.ofReal (2 ^ α) * MeasureTheory.muckenhouptOneConst volume w) *
            eFracPotentialOp w α ((Metric.ball x R).indicator g) x) :=
        mul_le_mul_right ((tsum_le_tsum hshell).trans
          (ENNReal.tsum_mul_left.trans_le (mul_le_mul_right hunion_le _))) _
    _ = ENNReal.ofReal ((1 - (2 : ℝ) ^ (α - (n : ℝ)))⁻¹ * 2 ^ α) *
          MeasureTheory.muckenhouptOneConst volume w *
          eFracPotentialOp w α ((Metric.ball x R).indicator g) x := by
        rw [ENNReal.ofReal_mul hinv_nn]; ring

/-- Combined global $\mathbb{Z}$-dyadic-sum to `eFracPotentialOp` bound on $\mathbb{R}^n$
($n \ge 1$, $0 < \alpha < n$, $w \in A_1$). -/
theorem tsum_int_ball_lintegral_le_eFracPotentialOp {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ)) {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hw : MeasureTheory.IsMuckenhouptOne volume w)
    (x : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    (∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ α) /
        volume (Metric.ball x ((2 : ℝ) ^ k)) *
        ∫⁻ y in Metric.ball x ((2 : ℝ) ^ k), g y ∂volume) ≤
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (α - (n : ℝ)))⁻¹ * 2 ^ α) *
        MeasureTheory.muckenhouptOneConst volume w * eFracPotentialOp w α g x := by
  let A : ℤ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun k ↦ Metric.ball x ((2 : ℝ) ^ k) \ Metric.ball x ((2 : ℝ) ^ (k - 1))
  have hA_meas : ∀ k, MeasurableSet (A k) := fun _ ↦ measurableSet_ball.diff measurableSet_ball
  have hA_disj : Pairwise (Disjoint on A) := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact Set.disjoint_left.mpr fun _ ⟨h1, _⟩ ⟨_, h2⟩ ↦
        h2 (ball_subset_ball (zpow_le_zpow_right₀ one_le_two (by omega)) h1)
    · exact (hij rfl).elim
    · exact Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨h2, _⟩ ↦
        h1 (ball_subset_ball (zpow_le_zpow_right₀ one_le_two (by omega)) h2)
  have hshell : ∀ k : ℤ,
      ENNReal.ofReal (((2 : ℝ) ^ k) ^ α) / volume (Metric.ball x ((2 : ℝ) ^ k)) *
          ∫⁻ y in A k, g y ∂volume ≤
        (ENNReal.ofReal (2 ^ α) * MeasureTheory.muckenhouptOneConst volume w) *
          ∫⁻ y in A k, ENNReal.ofReal (‖x - y‖ ^ α) /
            (volume.withDensity w) (Metric.ball x ‖x - y‖) * g y ∂(volume.withDensity w) :=
    fun k ↦ by
      have h2k : 2 * (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k := by rw [zpow_sub_one₀ two_pos.ne']; ring
      simpa only [h2k] using
        div_volume_setLIntegral_annulus_le_withDensity hw hα0 (zpow_pos two_pos (k - 1)) x g
  have hunion_le : (∑' k : ℤ, ∫⁻ y in A k, ENNReal.ofReal (‖x - y‖ ^ α) /
        (volume.withDensity w) (Metric.ball x ‖x - y‖) * g y ∂(volume.withDensity w)) ≤
      eFracPotentialOp w α g x := by
    rw [← lintegral_iUnion hA_meas hA_disj, eFracPotentialOp_apply]
    exact setLIntegral_le_lintegral _ _
  have hinv_nn : 0 ≤ (1 - (2 : ℝ) ^ (α - (n : ℝ)))⁻¹ :=
    inv_nonneg.mpr (sub_nonneg.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
      (sub_neg.mpr hαn)).le)
  rw [tsum_int_ball_lintegral_eq_annulus hn hαn x g]
  calc ENNReal.ofReal ((1 - (2 : ℝ) ^ (α - (n : ℝ)))⁻¹) *
          ∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ α) /
            volume (Metric.ball x ((2 : ℝ) ^ k)) * ∫⁻ y in A k, g y ∂volume
      ≤ ENNReal.ofReal ((1 - (2 : ℝ) ^ (α - (n : ℝ)))⁻¹) *
          ((ENNReal.ofReal (2 ^ α) * MeasureTheory.muckenhouptOneConst volume w) *
            eFracPotentialOp w α g x) :=
        mul_le_mul_right ((tsum_le_tsum hshell).trans
          (ENNReal.tsum_mul_left.trans_le (mul_le_mul_right hunion_le _))) _
    _ = ENNReal.ofReal ((1 - (2 : ℝ) ^ (α - (n : ℝ)))⁻¹ * 2 ^ α) *
          MeasureTheory.muckenhouptOneConst volume w * eFracPotentialOp w α g x := by
        rw [ENNReal.ofReal_mul hinv_nn]; ring

end DyadicHolesAndShells

end Papers.arxiv_2406_13772

end
