module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Li, Hui Lan, Vasilis Syrgkanis,
   Mengdi Wang, Masatoshi Uehara, "Regularized DeepIV with Model Selection", arXiv:2403.04236
   (v1), https://arxiv.org/abs/2403.04236v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.HellingerMixture
public import Papers.arxiv_2403_04236.Preliminaries

import PaperLib.Probability.Concentration.Bennett
import PaperLib.Probability.EmpiricalProcess.Localization
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Conditional Density Estimation Rates: Conditional MLE

Non-asymptotic convergence rates and conditional expectation operator error bounds for Stage-1
conditional density estimation via conditional MLE (`sqHellinger_le_two_klDiv`,
`mle_wellSpecified_good_subset`, `mle_misspecified_good_subset`,
`mle_hellinger_convergence_wellSpecified`, `mle_hellinger_convergence_misspecified`, and their
complement tail bounds `*_compl_le`) from Section 6 (Lemma 10) and Appendices G–H of Li, Lan,
Syrgkanis, Wang, and Uehara (`arXiv:2403.04236v1`).

Conditional $\chi^2$-MLE definitions and convergence rates live in
`Papers/arxiv_2403_04236/DensityEstimationChi2.lean`. Formalization notes and counterexamples (for
the sharp weighted-mixture Hellinger constant $4 / (1 - u)^2$ and the explicit lower bound
$C_0 \le g^\dagger$ in the misspecified MLE rate) live in `Papers/arxiv_2403_04236/README.md` and
`Papers/arxiv_2403_04236/Errata.lean`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2403_04236

/-! ### Private Helpers -/
section PrivateHelpers
private lemma quad_rate_bound {x a b : ℝ} (h : x ^ 2 ≤ a * x + b) : x ^ 2 ≤ a ^ 2 + 2 * b := by
  nlinarith [sq_nonneg (x - a)]
private lemma abs_sub_le_of_nonneg_le {a b C : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (haC : a ≤ C) (hbC : b ≤ C) : |a - b| ≤ C := abs_le.mpr ⟨by linarith, by linarith⟩
private lemma abs_sq_le_of_abs_le {a C : ℝ} (h : |a| ≤ C) : |a ^ 2| ≤ C ^ 2 := by
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
private lemma integrable_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all μ fun x ↦ Real.norm_eq_abs _ ▸ hC x)
private lemma memLp_two_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    MemLp f 2 μ :=
  MemLp.of_bound hf.aestronglyMeasurable C (ae_of_all μ fun x ↦ Real.norm_eq_abs _ ▸ hC x)
private lemma measureReal_compl_ge_of_bad_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G B : Set Ω} {p : ℝ} (hB : μ.real B ≤ p)
    (hcov : ∀ ω, ω ∈ G ∨ ω ∈ B) : 1 - p ≤ μ.real G := by
  linarith [(probReal_univ (μ := μ)).symm.le.trans
    ((measureReal_mono (fun ω _ ↦ hcov ω) (measure_ne_top μ _)).trans (measureReal_union_le _ _))]
private lemma measureReal_inter_ge_of_ge_of_compl_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {E₁ E₂ : Set Ω} {p₁ p₂ : ℝ}
    (h₁ : 1 - p₁ ≤ μ.real E₁) (h₂ : μ.real E₂ᶜ ≤ p₂) : 1 - (p₁ + p₂) ≤ μ.real (E₁ ∩ E₂) := by
  have hm := measureReal_mono (show E₁ ⊆ (E₁ ∩ E₂) ∪ E₂ᶜ from fun ω h ↦
    Classical.byCases (p := ω ∈ E₂) (fun h2 ↦ Or.inl ⟨h, h2⟩) Or.inr) (measure_ne_top μ _)
  linarith [hm.trans (measureReal_union_le _ _)]
private lemma integral_eval_pi {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {n : ℕ} (i : Fin n) (f : α → ℝ) (hf : Measurable f) :
    ∫ ω : Fin n → α, f (ω i) ∂(Measure.pi fun _ : Fin n ↦ P) = ∫ x, f x ∂P := by
  simpa [(measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq] using (integral_map
    (μ := Measure.pi fun _ : Fin n ↦ P) (measurable_pi_apply i).aemeasurable
    hf.aestronglyMeasurable).symm
private lemma abs_log_div_le_of_bounds {a b C₀ C_G : ℝ} (hC₀ : 0 < C₀) (hCG : 0 < C_G)
    (ha : C₀ ≤ a ∧ a ≤ C_G) (hb : C₀ ≤ b ∧ b ≤ C_G) : |Real.log (a / b)| ≤ Real.log (C_G / C₀) := by
  have ha0 := hC₀.trans_le ha.1; have hb0 := hC₀.trans_le hb.1
  refine abs_le.mpr ⟨?_, Real.log_le_log (div_pos ha0 hb0) (div_le_div₀ hCG.le ha.2 hC₀ hb.1)⟩
  rw [← Real.log_inv, inv_div]
  exact Real.log_le_log (div_pos hC₀ hCG) (div_le_div₀ ha0.le ha.1 hb0 hb.2)
section DensityHelpers
variable {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
private lemma meas_x {μX : Measure 𝒳} {g : 𝒳 → 𝒵 → ℝ} (hg : IsCondDensity μX g) (z : 𝒵) :
    Measurable (fun x ↦ g x z) := hg.measurable.comp measurable_prodMk_right
private lemma nonempty_of_isCondDensity {μX : Measure 𝒳} (PZ : Measure 𝒵) [IsProbabilityMeasure PZ]
    {g : 𝒳 → 𝒵 → ℝ} (hg : IsCondDensity μX g) : Nonempty 𝒳 ∧ Nonempty 𝒵 := by
  have ⟨z₀⟩ : Nonempty 𝒵 := by_contra fun h ↦ zero_ne_one (α := ℝ≥0∞)
    (by simpa [univ_eq_empty_iff.mpr (not_nonempty_iff.mp h)] using measure_univ (μ := PZ))
  exact ⟨by_contra fun h ↦ by
    have := not_nonempty_iff.mp h
    exact zero_ne_one (α := ℝ) (by simpa [integral_of_isEmpty] using hg.integral_eq_one z₀), ⟨z₀⟩⟩
private lemma pos_of_isCondDensity_le {μX : Measure 𝒳} (PZ : Measure 𝒵) [IsProbabilityMeasure PZ]
    {g : 𝒳 → 𝒵 → ℝ} {C : ℝ} (hg : IsCondDensity μX g) (hC : ∀ x z, g x z ≤ C) : 0 < C := by
  obtain ⟨_, ⟨z₀⟩⟩ := nonempty_of_isCondDensity PZ hg; by_contra hle; push Not at hle
  have hi := hg.integral_eq_one z₀
  rw [show (fun x ↦ g x z₀) = 0 from funext fun x ↦ le_antisymm ((hC x z₀).trans hle)
    (hg.nonneg x z₀)] at hi; simp at hi
private lemma integral_jointXZ_eq_prod (μX : Measure 𝒳) (PZ : Measure 𝒵) {g₀ : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) (f : 𝒳 × 𝒵 → ℝ) :
    ∫ p, f p ∂(jointXZMeasure μX PZ g₀) = ∫ p, g₀ p.1 p.2 * f p ∂(μX.prod PZ) := by
  rw [jointXZMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (f := fun p : 𝒳 × 𝒵 ↦ ENNReal.ofReal (g₀ p.1 p.2)) hg₀.measurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun p ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (hg₀.nonneg p.1 p.2), smul_eq_mul])
private lemma integrable_sq_condDensity {μX : Measure 𝒳} {g : 𝒳 → 𝒵 → ℝ} {C_G : ℝ}
    (hg : IsCondDensity μX g) (hg_ub : ∀ x z, g x z ≤ C_G) (z : 𝒵) :
    Integrable (fun x ↦ (g x z) ^ 2) μX :=
  ((hg.integrable z).const_mul C_G).mono' ((meas_x hg z).pow_const 2).aestronglyMeasurable
    (ae_of_all μX fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right (hg_ub x z) (hg.nonneg x z))
private lemma integrable_sq_sub_condDensity_x {μX : Measure 𝒳} {g₁ g₂ : 𝒳 → 𝒵 → ℝ} {C_G : ℝ}
    (hg₁ : IsCondDensity μX g₁) (hg₂ : IsCondDensity μX g₂)
    (hb₁ : ∀ x z, g₁ x z ≤ C_G) (hb₂ : ∀ x z, g₂ x z ≤ C_G) (z : 𝒵) :
    Integrable (fun x ↦ (g₁ x z - g₂ x z) ^ 2) μX :=
  ((integrable_sq_condDensity hg₁ hb₁ z).add (integrable_sq_condDensity hg₂ hb₂ z)).mono'
    (((meas_x hg₁ z).sub (meas_x hg₂ z)).pow_const 2).aestronglyMeasurable (ae_of_all μX fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
      nlinarith [hg₁.nonneg x z, hg₂.nonneg x z])
private lemma integrable_condDensity_mul_of_lb {μX : Measure 𝒳} {g₀ gHat : 𝒳 → 𝒵 → ℝ}
    {C₀ C_G : ℝ} (hg₀ : IsCondDensity μX g₀) (hgHat : IsCondDensity μX gHat) (hC₀ : 0 < C₀)
    (hCG : 0 < C_G) (hg₀_lb : ∀ x z, C₀ ≤ g₀ x z) (hgHat_ub : ∀ x z, gHat x z ≤ C_G)
    {h' : 𝒳 → ℝ} (hh' : Measurable h') {z : 𝒵} (hfz : Integrable (fun x ↦ g₀ x z * h' x) μX) :
    Integrable (fun x ↦ gHat x z * h' x) μX :=
  (hfz.norm.const_mul (C_G / C₀)).mono' ((meas_x hgHat z).mul hh').aestronglyMeasurable
    (ae_of_all μX fun x ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hgHat.nonneg x z),
        abs_of_nonneg (hg₀.nonneg x z), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((hgHat_ub x z).trans
        ((div_mul_cancel₀ C_G hC₀.ne').symm.trans_le
          (mul_le_mul_of_nonneg_left (hg₀_lb x z) (div_nonneg hCG.le hC₀.le)))) (abs_nonneg _))
private lemma abs_condExpFn_sub_le (μX : Measure 𝒳) {g₀ gHat : 𝒳 → 𝒵 → ℝ} {M : ℝ}
    (hg₀ : IsCondDensity μX g₀) (hgHat : IsCondDensity μX gHat) {h : 𝒳 → ℝ} (hh : Measurable h)
    (hh_bdd : ∀ x, |h x| ≤ M) (z : 𝒵) : |condExpFn μX gHat h z - condExpFn μX g₀ h z| ≤ 2 * M := by
  linarith [abs_sub (condExpFn μX gHat h z) (condExpFn μX g₀ h z),
    abs_condExpFn_le μX hgHat hh hh_bdd z, abs_condExpFn_le μX hg₀ hh hh_bdd z]
private lemma integrable_mul_prod_of_jointXZ (μX : Measure 𝒳) (PZ : Measure 𝒵) {g₀ : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) {f : 𝒳 × 𝒵 → ℝ} (hf : Integrable f (jointXZMeasure μX PZ g₀)) :
    Integrable (fun p : 𝒳 × 𝒵 ↦ g₀ p.1 p.2 * f p) (μX.prod PZ) :=
  ((integrable_withDensity_iff hg₀.measurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp (jointXZMeasure_def μX PZ g₀ ▸ hf)).congr
    (ae_of_all _ fun p ↦ by
      dsimp only [Function.uncurry]; rw [ENNReal.toReal_ofReal (hg₀.nonneg p.1 p.2), mul_comm])
private lemma toReal_klDiv_withDensity_eq {μX : Measure 𝒳} [SigmaFinite μX]
    {p q : 𝒳 → ℝ} {C₀ C_G : ℝ} (hp : Measurable p) (hq : Measurable q) (hC₀ : 0 < C₀)
    (hp_bnd : ∀ x, C₀ ≤ p x ∧ p x ≤ C_G) (hq_bnd : ∀ x, C₀ ≤ q x ∧ q x ≤ C_G)
    (hp1 : ∫ x, p x ∂μX = 1) (hq1 : ∫ x, q x ∂μX = 1) :
    (InformationTheory.klDiv (μX.withDensity (fun x ↦ ENNReal.ofReal (p x)))
        (μX.withDensity (fun x ↦ ENNReal.ofReal (q x)))).toReal =
      ∫ x, p x * Real.log (p x / q x) ∂μX := by
  let P := μX.withDensity (fun x ↦ ENNReal.ofReal (p x))
  let Q := μX.withDensity (fun x ↦ ENNReal.ofReal (q x))
  have hp0 : ∀ x, 0 ≤ p x := fun x ↦ hC₀.le.trans (hp_bnd x).1
  have hq0 : ∀ x, 0 ≤ q x := fun x ↦ hC₀.le.trans (hq_bnd x).1
  have := InformationTheory.isProbabilityMeasure_withDensity_ofReal hp0 hp1
  have := InformationTheory.isProbabilityMeasure_withDensity_ofReal hq0 hq1
  have hdiv : Measurable (fun x ↦ ENNReal.ofReal (p x / q x)) := (hp.div hq).ennreal_ofReal
  have hP_eq : P = Q.withDensity (fun x ↦ ENNReal.ofReal (p x / q x)) := by
    dsimp [P, Q]; rw [← withDensity_mul μX hq.ennreal_ofReal hdiv]; congr 1; ext x
    have hqx := hC₀.trans_le (hq_bnd x).1
    simp only [Pi.mul_apply, ← ENNReal.ofReal_mul hqx.le, mul_div_cancel₀ _ hqx.ne']
  have hac : P ≪ Q := hP_eq ▸ withDensity_absolutelyContinuous _ _
  rw [InformationTheory.toReal_klDiv_of_measure_eq hac (by simp [measure_univ]),
    integral_congr_ae (show MeasureTheory.llr P Q =ᵐ[P] fun x ↦ Real.log (p x / q x) by
      filter_upwards [hac.ae_le (hP_eq ▸ Measure.rnDeriv_withDensity Q hdiv)] with x hx
      rw [MeasureTheory.llr_def]; dsimp only
      rw [hx, ENNReal.toReal_ofReal (div_nonneg (hp0 x) (hq0 x))]),
    integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all μX fun x ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (hp0 x), smul_eq_mul])
variable (μX : Measure 𝒳) (PZ : Measure 𝒵) [IsFiniteMeasure μX] [IsProbabilityMeasure PZ]
private lemma integrable_uncurry_isCondDensity {g : 𝒳 → 𝒵 → ℝ} (hg : IsCondDensity μX g) :
    Integrable (fun p : 𝒳 × 𝒵 ↦ g p.1 p.2) (μX.prod PZ) := by
  refine ⟨hg.measurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (f := fun p : 𝒳 × 𝒵 ↦ g p.1 p.2)
      (ae_of_all _ fun p ↦ hg.nonneg p.1 p.2), lintegral_prod_symm
      (fun p : 𝒳 × 𝒵 ↦ ENNReal.ofReal (g p.1 p.2)) hg.measurable.ennreal_ofReal.aemeasurable]
  simp_rw [show ∀ z : 𝒵, ∫⁻ x, ENNReal.ofReal (g x z) ∂μX = 1 from fun z ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hg.integrable z) (ae_of_all μX (hg.nonneg · z)),
      hg.integral_eq_one z, ENNReal.ofReal_one]]; simp
private lemma integrable_prod_right_of_jointXZ {g₀ : 𝒳 → 𝒵 → ℝ} (hg₀ : IsCondDensity μX g₀)
    {f : 𝒳 × 𝒵 → ℝ} (hf : Integrable f (jointXZMeasure μX PZ g₀)) :
    Integrable (fun z ↦ ∫ x, g₀ x z * f (x, z) ∂μX) PZ := by
  simpa using (integrable_mul_prod_of_jointXZ μX PZ hg₀ hf).integral_prod_right
private lemma integrable_sqHellingerIntegral_cond {g₁ g₂ : 𝒳 → 𝒵 → ℝ}
    (hg₁ : IsCondDensity μX g₁) (hg₂ : IsCondDensity μX g₂) :
    Integrable (fun z ↦ InformationTheory.sqHellingerIntegral μX
      (fun x ↦ g₁ x z) (fun x ↦ g₂ x z)) PZ := by
  simp_rw [InformationTheory.sqHellingerIntegral_def]
  refine integrable_of_abs_le ((hg₁.measurable.sqrt.sub hg₂.measurable.sqrt).pow_const
    2).stronglyMeasurable.integral_prod_left.measurable (C := 2) fun z ↦ ?_
  rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hadd : Integrable (fun x ↦ g₁ x z + g₂ x z) μX := (hg₁.integrable z).add (hg₂.integrable z)
  exact (integral_mono (InformationTheory.integrable_sq_sqrt_sub (hg₁.nonneg · z) (hg₂.nonneg · z)
    (hg₁.integrable z) (hg₂.integrable z)) hadd fun x ↦ by
      rw [sub_sq, Real.sq_sqrt (hg₁.nonneg x z), Real.sq_sqrt (hg₂.nonneg x z)]
      linarith [mul_nonneg (Real.sqrt_nonneg (g₁ x z)) (Real.sqrt_nonneg (g₂ x z))]).trans_eq
    (by rw [integral_add (hg₁.integrable z) (hg₂.integrable z),
      hg₁.integral_eq_one z, hg₂.integral_eq_one z]; norm_num)
private lemma integrable_sq_sub_fiber {g₁ g₂ : 𝒳 → 𝒵 → ℝ} {C_G : ℝ}
    (hg₁ : IsCondDensity μX g₁) (hg₂ : IsCondDensity μX g₂)
    (hb₁ : ∀ x z, g₁ x z ≤ C_G) (hb₂ : ∀ x z, g₂ x z ≤ C_G) :
    Integrable (fun z ↦ ∫ x, (g₁ x z - g₂ x z) ^ 2 ∂μX) PZ := by
  refine integrable_of_abs_le ((hg₁.measurable.sub hg₂.measurable).pow_const
    2).stronglyMeasurable.integral_prod_left.measurable (C := 2 * C_G) fun z ↦ ?_
  rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hadd : Integrable (fun x ↦ g₁ x z + g₂ x z) μX := (hg₁.integrable z).add (hg₂.integrable z)
  exact (integral_mono (integrable_sq_sub_condDensity_x hg₁ hg₂ hb₁ hb₂ z) (hadd.const_mul C_G)
    fun x ↦ by nlinarith [hg₁.nonneg x z, hg₂.nonneg x z, hb₁ x z, hb₂ x z]).trans_eq
    (by rw [integral_const_mul, integral_add (hg₁.integrable z) (hg₂.integrable z),
      hg₁.integral_eq_one z, hg₂.integral_eq_one z]; ring)
private lemma l2Norm_sq_sub_le_mul_condL2 {g₀ g₁ g₂ : 𝒳 → 𝒵 → ℝ} {C_G : ℝ}
    (hg₀ : IsCondDensity μX g₀) (hg₁ : IsCondDensity μX g₁) (hg₂ : IsCondDensity μX g₂)
    (hb₀ : ∀ x z, g₀ x z ≤ C_G) (hb₁ : ∀ x z, g₁ x z ≤ C_G) (hb₂ : ∀ x z, g₂ x z ≤ C_G) :
    (l2Norm (jointXZMeasure μX PZ g₀) (fun p ↦ g₁ p.1 p.2 - g₂ p.1 p.2)) ^ 2 ≤
      C_G * ∫ z, ∫ x, (g₁ x z - g₂ x z) ^ 2 ∂μX ∂PZ := by
  have hsq : Integrable (fun p : 𝒳 × 𝒵 ↦ (g₁ p.1 p.2 - g₂ p.1 p.2) ^ 2) (jointXZMeasure μX PZ g₀) :=
    integrable_jointXZMeasure_of_bdd μX PZ hg₀ ((hg₁.measurable.sub hg₂.measurable).pow_const 2)
      fun p ↦ abs_sq_le_of_abs_le (abs_sub_le_of_nonneg_le (hg₁.nonneg p.1 p.2) (hg₂.nonneg p.1 p.2)
        (hb₁ p.1 p.2) (hb₂ p.1 p.2))
  rw [l2Norm_sq, integral_jointXZMeasure μX PZ hg₀ hsq, ← integral_const_mul]
  refine integral_mono (integrable_prod_right_of_jointXZ μX PZ hg₀ hsq)
    ((integrable_sq_sub_fiber μX PZ hg₁ hg₂ hb₁ hb₂).const_mul C_G) fun z ↦ ?_
  have hr := (integrable_sq_sub_condDensity_x hg₁ hg₂ hb₁ hb₂ z).const_mul C_G
  rw [← integral_const_mul]
  exact integral_mono (hr.mono' ((meas_x hg₀ z).mul
    (((meas_x hg₁ z).sub (meas_x hg₂ z)).pow_const 2)).aestronglyMeasurable
    (ae_of_all μX fun x ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hg₀.nonneg x z) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hb₀ x z) (sq_nonneg _)))
    hr fun x ↦ mul_le_mul_of_nonneg_right (hb₀ x z) (sq_nonneg _)
private lemma integrable_log_div_jointXZ {g₀ gD : 𝒳 → 𝒵 → ℝ} {C₀ C_G : ℝ}
    (hg₀ : IsCondDensity μX g₀) (hgD : IsCondDensity μX gD) (hC₀ : 0 < C₀)
    (hg₀_lb : ∀ x z, C₀ ≤ g₀ x z) (hg₀_ub : ∀ x z, g₀ x z ≤ C_G)
    (hgD_lb : ∀ x z, C₀ ≤ gD x z) (hgD_ub : ∀ x z, gD x z ≤ C_G) :
    Integrable (fun p : 𝒳 × 𝒵 ↦ Real.log (g₀ p.1 p.2 / gD p.1 p.2)) (jointXZMeasure μX PZ g₀) :=
  integrable_jointXZMeasure_of_bdd μX PZ hg₀ (hg₀.measurable.div hgD.measurable).log fun p ↦
    abs_log_div_le_of_bounds hC₀ (pos_of_isCondDensity_le PZ hg₀ hg₀_ub)
      ⟨hg₀_lb p.1 p.2, hg₀_ub p.1 p.2⟩ ⟨hgD_lb p.1 p.2, hgD_ub p.1 p.2⟩
private lemma integrable_condKLDiv_z {g₀ gD : 𝒳 → 𝒵 → ℝ} {C₀ C_G : ℝ}
    (hg₀ : IsCondDensity μX g₀) (hgD : IsCondDensity μX gD) (hC₀ : 0 < C₀)
    (hg₀_lb : ∀ x z, C₀ ≤ g₀ x z) (hg₀_ub : ∀ x z, g₀ x z ≤ C_G)
    (hgD_lb : ∀ x z, C₀ ≤ gD x z) (hgD_ub : ∀ x z, gD x z ≤ C_G) :
    Integrable (fun z ↦ (InformationTheory.klDiv (μX.withDensity (fun x ↦ ENNReal.ofReal (g₀ x z)))
      (μX.withDensity (fun x ↦ ENNReal.ofReal (gD x z)))).toReal) PZ :=
  (integrable_prod_right_of_jointXZ μX PZ hg₀
    (integrable_log_div_jointXZ μX PZ hg₀ hgD hC₀ hg₀_lb hg₀_ub hgD_lb hgD_ub)).congr
    (ae_of_all PZ fun z ↦ (toReal_klDiv_withDensity_eq (meas_x hg₀ z) (meas_x hgD z) hC₀
      (fun x ↦ ⟨hg₀_lb x z, hg₀_ub x z⟩) (fun x ↦ ⟨hgD_lb x z, hgD_ub x z⟩)
      (hg₀.integral_eq_one z) (hgD.integral_eq_one z)).symm)
end DensityHelpers
end PrivateHelpers

/-! ### 1. Auxiliary Divergence and Localization Bridges -/
section AuxiliaryBridges
/-- Relative-entropy upper bound on the density-level squared Hellinger integral. -/
theorem sqHellinger_le_two_klDiv {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    {p q : α → ℝ} (hp : Measurable p) (hq : Measurable q) (hp0 : ∀ x, 0 ≤ p x)
    (hq0 : ∀ x, 0 ≤ q x) (hp1 : ∫ x, p x ∂μ = 1) (hq1 : ∫ x, q x ∂μ = 1) :
    ENNReal.ofReal (InformationTheory.sqHellingerIntegral μ p q) ≤
      2 * InformationTheory.klDiv (μ.withDensity (fun x ↦ ENNReal.ofReal (p x)))
        (μ.withDensity (fun x ↦ ENNReal.ofReal (q x))) :=
  InformationTheory.sqHellingerIntegral_le_two_mul_klDiv hp hq hp0 hq0 hp1 hq1
/-- Two-sided weighted-mixture Hellinger comparison with sharp prefactor `4 / (1 - u) ^ 2`. -/
theorem sqHellinger_weighted_mixture_bounds {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : α → ℝ} {u : ℝ} (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ) (hu0 : 0 < u) (hu1 : u < 1) :
    (1 / (4 * (1 - u))) * InformationTheory.sqHellingerIntegral μ p
        (fun x ↦ u * p x + (1 - u) * q x) ≤ InformationTheory.sqHellingerIntegral μ p q ∧
    InformationTheory.sqHellingerIntegral μ p q ≤ (4 / (1 - u) ^ 2) *
        InformationTheory.sqHellingerIntegral μ p (fun x ↦ u * p x + (1 - u) * q x) :=
  ⟨by rw [one_div_mul_eq_div, div_le_iff₀ (by linarith : 0 < 4 * (1 - u)), mul_comm]
      exact InformationTheory.sqHellingerIntegral_mixture_le_four_mul hp0 hq0 hp_int hq_int
        hu0.le hu1.le,
   InformationTheory.sqHellingerIntegral_le_four_div_sq_mul_mixture hp0 hq0 hp_int hq_int
     hu0.le hu1⟩
/-- Localized excess-loss concentration inequality for $L$-Lipschitz losses. -/
theorem localized_lipschitz_concentration {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {ℱ : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f) {B : ℝ} (hB : 0 < B)
    (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B) {f₀ : α → ℝ} (hf₀ : f₀ ∈ ℱ) {ℓ : α → ℝ → ℝ}
    (hℓ_meas : ∀ u, Measurable (fun x ↦ ℓ x u)) {L : ℝ} (hL : 0 < L)
    (hℓ_lip : ∀ x u v, |ℓ x u - ℓ x v| ≤ L * |u - v|) {δ : ℝ} (hcrit : IsCriticalRadius μ n ℱ δ)
    (hnδ : 2 * Real.log (2 + B / δ) ≤ (n : ℝ) * δ ^ 2) :
    1 - 2 * Real.exp (-(1 / 40 : ℝ) * (n : ℝ) * δ ^ 2 / (1 + B)) ≤
      (Measure.pi fun _ : Fin n ↦ μ).real { ω | ∀ f ∈ ℱ,
        |empiricalExpectation ω (fun x ↦ ℓ x (f x) - ℓ x (f₀ x)) -
          ∫ x, (ℓ x (f x) - ℓ x (f₀ x)) ∂μ| ≤ 32 * L * (δ * l2Norm μ (f - f₀) + δ ^ 2) } :=
  measureReal_iSup_lipschitz_localized_le μ hn hsep hmeas hB hbdd hf₀ hℓ_meas hL hℓ_lip hcrit hnδ
/-- Two-condition localized Lipschitz concentration dichotomy. -/
theorem two_condition_localized_lipschitz {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {ℱ : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f) {B : ℝ} (hB : 0 < B)
    (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B) {fStar : α → ℝ} (hfStar : fStar ∈ ℱ) {ℓ : α → ℝ → ℝ}
    (hℓ_meas : ∀ u, Measurable (fun x ↦ ℓ x u)) {L : ℝ} (hL : 0 < L)
    (hℓ_lip : ∀ x u v, |ℓ x u - ℓ x v| ≤ L * |u - v|) {δ : ℝ} (hcrit : IsCriticalRadius μ n ℱ δ)
    (hnδ : 2 * Real.log (2 + B / δ) ≤ (n : ℝ) * δ ^ 2) :
    1 - 2 * Real.exp (-(1 / 40 : ℝ) * (n : ℝ) * δ ^ 2 / (1 + B)) ≤
      (Measure.pi fun _ : Fin n ↦ μ).real { ω | ∀ f ∈ ℱ, l2Norm μ (f - fStar) ≤ δ ∨
        |empiricalExpectation ω (fun x ↦ ℓ x (f x) - ℓ x (fStar x)) -
          ∫ x, (ℓ x (f x) - ℓ x (fStar x)) ∂μ| ≤ 64 * L * δ * l2Norm μ (f - fStar) } :=
  (localized_lipschitz_concentration μ hn hsep hmeas hB hbdd hfStar hℓ_meas hL hℓ_lip
    hcrit hnδ).trans (measureReal_mono fun ω hω f hf ↦ Classical.byCases
      (p := l2Norm μ (f - fStar) ≤ δ) Or.inl fun hgt ↦
        Or.inr ((hω f hf).trans (by nlinarith [mul_pos hL hcrit.1])))
/-- High-probability localized empirical $L^2$ concentration for star-shaped classes. -/
theorem localized_empirical_l2_concentration {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {ℱ₀ : Set (α → ℝ)}
    (hstar : ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ f ∈ ℱ₀, γ • f ∈ ℱ₀)
    (hsep : HasCountablePointwiseDense ℱ₀) (hmeas : ∀ f ∈ ℱ₀, Measurable f) {B : ℝ} (hB : 0 < B)
    (hbdd : ∀ f ∈ ℱ₀, ∀ x, |f x| ≤ B) {δ : ℝ} (hcrit : IsStarCriticalRadius μ n ℱ₀ δ) :
    1 - 2 * Real.exp (-(1 / 2 : ℝ) * (n : ℝ) * δ ^ 2) ≤ (Measure.pi fun _ : Fin n ↦ μ).real
      { ω | ∀ f ∈ ℱ₀, |empiricalExpectation ω (fun x ↦ (f x) ^ 2) - ∫ x, (f x) ^ 2 ∂μ| ≤
        (1 / 2) * (l2Norm μ f) ^ 2 + 2048 * (max 1 B) ^ 2 * δ ^ 2 } :=
  measureReal_compl_ge_of_bad_le
    (measureReal_iSup_sq_localized_of_isStarCriticalRadius_le μ hn hstar hsep hmeas hB hbdd hcrit)
    (fun ω ↦ (Classical.em _).imp_right fun h ↦ by
      simp only [mem_ofPred_eq] at h ⊢; push Not at h; exact h)
end AuxiliaryBridges

/-! ### 2. Conditional MLE Strong Convexity, Convergence Rates, and Operator Error -/
section ConditionalMLE
variable {𝒳 𝒵 : Type*}
/-- Square-root mixture-ratio transformation `f_g(x, z) = √((g(x|z) + g₀(x|z)) / (2 g₀(x|z)))`. -/
def mleTransformedFn (g₀ g : 𝒳 → 𝒵 → ℝ) (p : 𝒳 × 𝒵) : ℝ :=
  Real.sqrt ((g p.1 p.2 + g₀ p.1 p.2) / (2 * g₀ p.1 p.2))
/-- Definitional formula for `mleTransformedFn`. -/
theorem mleTransformedFn_def (g₀ g : 𝒳 → 𝒵 → ℝ) (p : 𝒳 × 𝒵) :
    mleTransformedFn g₀ g p = Real.sqrt ((g p.1 p.2 + g₀ p.1 p.2) / (2 * g₀ p.1 p.2)) := by rfl
/-- Evaluation rule for `mleTransformedFn`. -/
@[grind =] theorem mleTransformedFn_apply (g₀ g : 𝒳 → 𝒵 → ℝ) (p : 𝒳 × 𝒵) :
    mleTransformedFn g₀ g p = Real.sqrt ((g p.1 p.2 + g₀ p.1 p.2) / (2 * g₀ p.1 p.2)) := by rfl
/-- Pointwise lower bound `1 / √2 ≤ mleTransformedFn g₀ g p`. -/
theorem mleTransformedFn_lower_bound {g₀ g : 𝒳 → 𝒵 → ℝ} {p : 𝒳 × 𝒵}
    (hg : 0 ≤ g p.1 p.2) (hg₀ : 0 < g₀ p.1 p.2) : 1 / Real.sqrt 2 ≤ mleTransformedFn g₀ g p := by
  rw [mleTransformedFn_apply, show (1 : ℝ) / Real.sqrt 2 = Real.sqrt (1 / 2) by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]]
  exact Real.sqrt_le_sqrt ((le_div_iff₀ (by positivity)).mpr (by linarith))
/-- Pointwise upper bound on `mleTransformedFn g₀ g p`. -/
theorem mleTransformedFn_upper_bound {g₀ g : 𝒳 → 𝒵 → ℝ} {p : 𝒳 × 𝒵} {C₀ C_G : ℝ}
    (hC₀ : 0 < C₀) (hg₀ : C₀ ≤ g₀ p.1 p.2) (hg0 : 0 ≤ g p.1 p.2) (hgC : g p.1 p.2 ≤ C_G) :
    mleTransformedFn g₀ g p ≤ Real.sqrt ((C_G + C₀) / (2 * C₀)) := by
  have := div_le_div₀ (hg0.trans hgC) hgC hC₀ hg₀
  refine Real.sqrt_le_sqrt (by
    rw [show (g p.1 p.2 + g₀ p.1 p.2) / (2 * g₀ p.1 p.2) = (g p.1 p.2 / g₀ p.1 p.2 + 1) / 2 by
      field_simp [(hC₀.trans_le hg₀).ne'],
      show (C_G + C₀) / (2 * C₀) = (C_G / C₀ + 1) / 2 by field_simp [hC₀.ne']]; linarith)
/-- Clamped mixture negative log-likelihood loss. -/
def mleMixLoss (g₀ : 𝒳 → 𝒵 → ℝ) (p : 𝒳 × 𝒵) (u : ℝ) : ℝ :=
  -(1 / 2) * Real.log ((max 0 u + g₀ p.1 p.2) / (2 * g₀ p.1 p.2))
/-- Definitional formula for `mleMixLoss`. -/
theorem mleMixLoss_def (g₀ : 𝒳 → 𝒵 → ℝ) (p : 𝒳 × 𝒵) (u : ℝ) :
    mleMixLoss g₀ p u = -(1 / 2) * Real.log ((max 0 u + g₀ p.1 p.2) / (2 * g₀ p.1 p.2)) := by rfl
/-- `mleMixLoss g₀ p` is `(1 / (2 * C₀))`-Lipschitz on `ℝ` whenever `0 < C₀ ≤ g₀ p`. -/
theorem mleMixLoss_lipschitz {g₀ : 𝒳 → 𝒵 → ℝ} {p : 𝒳 × 𝒵} {C₀ : ℝ}
    (hC₀ : 0 < C₀) (hg₀ : C₀ ≤ g₀ p.1 p.2) (u v : ℝ) :
    |mleMixLoss g₀ p u - mleMixLoss g₀ p v| ≤ (1 / (2 * C₀)) * |u - v| := by
  set a := g₀ p.1 p.2; have ha := hC₀.trans_le hg₀
  have hhalf : ∀ x y : ℝ, max 0 x ≤ max 0 y → 0 ≤ mleMixLoss g₀ p x - mleMixLoss g₀ p y ∧
      mleMixLoss g₀ p x - mleMixLoss g₀ p y ≤ (1 / (2 * C₀)) * |x - y| := fun x y hxy ↦ by
    have hx' : 0 < max 0 x + a := by linarith [le_max_left (0 : ℝ) x]
    have hy' : 0 < max 0 y + a := by linarith [le_max_left (0 : ℝ) y]
    have hsub : mleMixLoss g₀ p x - mleMixLoss g₀ p y =
        (1 / 2) * Real.log ((max 0 y + a) / (max 0 x + a)) := by
      rw [mleMixLoss_def, mleMixLoss_def, Real.log_div hx'.ne' (by positivity),
        Real.log_div hy'.ne' (by positivity), Real.log_div hy'.ne' hx'.ne']; ring
    have hmax : max 0 y - max 0 x ≤ |x - y| := by
      rw [abs_sub_comm]; rcases le_total 0 y with hy | hy
      · rw [max_eq_right hy]; linarith [le_max_right (0 : ℝ) x, le_abs_self (y - x)]
      · rw [max_eq_left hy]; linarith [le_max_left (0 : ℝ) x, abs_nonneg (y - x)]
    refine ⟨hsub ▸ mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hx').mpr (by linarith))),
      hsub ▸ (mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos (div_pos hy' hx')).trans
        ((show (max 0 y + a) / (max 0 x + a) - 1 = (max 0 y - max 0 x) / (max 0 x + a) by
          field_simp [hx'.ne']; ring) ▸ div_le_div₀ (abs_nonneg _) hmax hC₀
          (by linarith [le_max_left (0 : ℝ) x]))) (by norm_num)).trans_eq (by ring)⟩
  rcases le_total (max 0 u) (max 0 v) with h | h
  · exact (abs_of_nonneg (hhalf u v h).1).symm ▸ (hhalf u v h).2
  · rw [abs_sub_comm, abs_of_nonneg (hhalf v u h).1, abs_sub_comm u v]; exact (hhalf v u h).2
/-- Identification of `mleMixLoss` with `-Real.log (mleTransformedFn g₀ g p)` for `0 ≤ g`. -/
theorem mleMixLoss_eq_neg_log_mleTransformedFn {g₀ g : 𝒳 → 𝒵 → ℝ} {p : 𝒳 × 𝒵}
    (hg : 0 ≤ g p.1 p.2) (hg₀ : 0 < g₀ p.1 p.2) :
    mleMixLoss g₀ p (g p.1 p.2) = -Real.log (mleTransformedFn g₀ g p) := by
  rw [mleMixLoss_def, max_eq_right hg, mleTransformedFn_apply,
    Real.log_sqrt (div_nonneg (by linarith) (by linarith))]; ring
/-- `mleMixLoss g₀ p` vanishes at `g₀ p.1 p.2` whenever `0 < g₀ p.1 p.2`. -/
theorem mleMixLoss_self {g₀ : 𝒳 → 𝒵 → ℝ} {p : 𝒳 × 𝒵} (hg₀ : 0 < g₀ p.1 p.2) :
    mleMixLoss g₀ p (g₀ p.1 p.2) = 0 := by
  rw [mleMixLoss_def, max_eq_right hg₀.le,
    show (g₀ p.1 p.2 + g₀ p.1 p.2) / (2 * g₀ p.1 p.2) = 1 by field_simp [hg₀.ne']; ring,
    Real.log_one, mul_zero]
private lemma mleTransformedFn_sq_sub_one_mul {g₀ g : 𝒳 → 𝒵 → ℝ} (p : 𝒳 × 𝒵)
    (hg : 0 ≤ g p.1 p.2) (hg₀ : 0 < g₀ p.1 p.2) : g₀ p.1 p.2 * (mleTransformedFn g₀ g p - 1) ^ 2 =
      (Real.sqrt ((g p.1 p.2 + g₀ p.1 p.2) / 2) - Real.sqrt (g₀ p.1 p.2)) ^ 2 := by
  rw [← show Real.sqrt (g₀ p.1 p.2) * mleTransformedFn g₀ g p =
      Real.sqrt ((g p.1 p.2 + g₀ p.1 p.2) / 2) by
    rw [mleTransformedFn_apply, show (g p.1 p.2 + g₀ p.1 p.2) / (2 * g₀ p.1 p.2) =
      ((g p.1 p.2 + g₀ p.1 p.2) / 2) / g₀ p.1 p.2 by ring, Real.sqrt_div (by linarith),
      mul_div_cancel₀ _ (Real.sqrt_pos.mpr hg₀).ne'], ← mul_sub_one, mul_pow, Real.sq_sqrt hg₀.le]
private lemma mleMixLoss_le_quarter_log_div {g₀ g : 𝒳 → 𝒵 → ℝ} {p : 𝒳 × 𝒵} (hg₀ : 0 < g₀ p.1 p.2)
    (hg : 0 < g p.1 p.2) : mleMixLoss g₀ p (g p.1 p.2) ≤
      (1 / 4) * (-Real.log (g p.1 p.2) - -Real.log (g₀ p.1 p.2)) := by
  have hlog := Real.log_le_log (Real.sqrt_pos.mpr (div_pos hg hg₀)) (show
      Real.sqrt (g p.1 p.2 / g₀ p.1 p.2) ≤ (g p.1 p.2 + g₀ p.1 p.2) / (2 * g₀ p.1 p.2) by
    have hsq := sq_nonneg (Real.sqrt (g p.1 p.2 / g₀ p.1 p.2) - 1)
    rw [sub_sq, Real.sq_sqrt (div_nonneg hg.le hg₀.le)] at hsq
    rw [show (g p.1 p.2 + g₀ p.1 p.2) / (2 * g₀ p.1 p.2) = (g p.1 p.2 / g₀ p.1 p.2 + 1) / 2 by
      field_simp [hg₀.ne']]; linarith)
  rw [Real.log_sqrt (div_nonneg hg.le hg₀.le), Real.log_div hg.ne' hg₀.ne'] at hlog
  rw [mleMixLoss_def, max_eq_right hg.le]; linarith
private lemma emp_mleMixLoss_le_quarter_sub {n : ℕ} (hn : 0 < n) (ω : Fin n → 𝒳 × 𝒵)
    {g₀ gHat : 𝒳 → 𝒵 → ℝ} (hg₀_pos : ∀ x z, 0 < g₀ x z)
    (hgHat_pos : ∀ i : Fin n, 0 < gHat (ω i).1 (ω i).2) :
    empiricalExpectation ω (fun p ↦ mleMixLoss g₀ p (gHat p.1 p.2)) ≤
      (1 / 4) * (empiricalExpectation ω (fun p ↦ -Real.log (gHat p.1 p.2)) -
        empiricalExpectation ω (fun p ↦ -Real.log (g₀ p.1 p.2))) := by
  simp only [empiricalExpectation_def, Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ mleMixLoss_le_quarter_log_div
    (hg₀_pos _ _) (hgHat_pos i)) (inv_nonneg.mpr (Nat.cast_pos.mpr hn).le)).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]; ring
section MLEMeas
variable [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
/-- Expected conditional Kullback–Leibler divergence `E_Z[KL(g₀(·|Z) ‖ g(·|Z))]` in `ℝ≥0∞`. -/
def condKLDiv (μX : Measure 𝒳) (PZ : Measure 𝒵) (g₀ g : 𝒳 → 𝒵 → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, InformationTheory.klDiv (μX.withDensity (fun x ↦ ENNReal.ofReal (g₀ x z)))
    (μX.withDensity (fun x ↦ ENNReal.ofReal (g x z))) ∂PZ
/-- Definitional formula for `condKLDiv`. -/
theorem condKLDiv_def (μX : Measure 𝒳) (PZ : Measure 𝒵) (g₀ g : 𝒳 → 𝒵 → ℝ) :
    condKLDiv μX PZ g₀ g = ∫⁻ z, InformationTheory.klDiv
      (μX.withDensity (fun x ↦ ENNReal.ofReal (g₀ x z)))
      (μX.withDensity (fun x ↦ ENNReal.ofReal (g x z))) ∂PZ := by rfl
/-- Expected conditional squared Hellinger integral `E_Z[H²(g(·|Z), g₀(·|Z))]`. -/
def condSqHellinger (μX : Measure 𝒳) (PZ : Measure 𝒵) (g₀ g : 𝒳 → 𝒵 → ℝ) : ℝ :=
  ∫ z, InformationTheory.sqHellingerIntegral μX (fun x ↦ g x z) (fun x ↦ g₀ x z) ∂PZ
/-- Definitional formula for `condSqHellinger`. -/
theorem condSqHellinger_def (μX : Measure 𝒳) (PZ : Measure 𝒵) (g₀ g : 𝒳 → 𝒵 → ℝ) :
    condSqHellinger μX PZ g₀ g =
      ∫ z, InformationTheory.sqHellingerIntegral μX (fun x ↦ g x z) (fun x ↦ g₀ x z) ∂PZ := by
  rfl
/-- Nonnegativity of `condSqHellinger`. -/
theorem condSqHellinger_nonneg (μX : Measure 𝒳) (PZ : Measure 𝒵) (g₀ g : 𝒳 → 𝒵 → ℝ) :
    0 ≤ condSqHellinger μX PZ g₀ g :=
  integral_nonneg fun _ ↦ InformationTheory.sqHellingerIntegral_nonneg μX _ _
/-- Symmetry of `condSqHellinger`. -/
theorem condSqHellinger_comm (μX : Measure 𝒳) (PZ : Measure 𝒵) (g₀ g : 𝒳 → 𝒵 → ℝ) :
    condSqHellinger μX PZ g₀ g = condSqHellinger μX PZ g g₀ :=
  integral_congr_ae (ae_of_all _ fun _ ↦ InformationTheory.sqHellingerIntegral_comm μX _ _)
/-- `condSqHellinger` vanishes on identical conditional densities. -/
@[simp, grind =] theorem condSqHellinger_self (μX : Measure 𝒳) (PZ : Measure 𝒵) (g₀ : 𝒳 → 𝒵 → ℝ) :
    condSqHellinger μX PZ g₀ g₀ = 0 := by simp [condSqHellinger_def]
variable (μX : Measure 𝒳) (PZ : Measure 𝒵) [IsFiniteMeasure μX] [IsProbabilityMeasure PZ]
/-- For uniformly pinched conditional densities `0 < C₀ ≤ g₀, gD ≤ C_G`, `condKLDiv` equals
`ENNReal.ofReal` of the `PZ`-integral of `.toReal` fiberwise KL divergences. -/
theorem condKLDiv_eq_ofReal_integral_toReal {g₀ gD : 𝒳 → 𝒵 → ℝ} {C₀ C_G : ℝ}
    (hg₀ : IsCondDensity μX g₀) (hgD : IsCondDensity μX gD) (hC₀ : 0 < C₀)
    (hg₀_lb : ∀ x z, C₀ ≤ g₀ x z) (hg₀_ub : ∀ x z, g₀ x z ≤ C_G)
    (hgD_lb : ∀ x z, C₀ ≤ gD x z) (hgD_ub : ∀ x z, gD x z ≤ C_G) :
    condKLDiv μX PZ g₀ gD = ENNReal.ofReal (∫ z, (InformationTheory.klDiv
      (μX.withDensity (fun x ↦ ENNReal.ofReal (g₀ x z)))
      (μX.withDensity (fun x ↦ ENNReal.ofReal (gD x z)))).toReal ∂PZ) := by
  rw [ofReal_integral_eq_lintegral_ofReal
      (integrable_condKLDiv_z μX PZ hg₀ hgD hC₀ hg₀_lb hg₀_ub hgD_lb hgD_ub)
      (ae_of_all PZ fun _ ↦ ENNReal.toReal_nonneg),
    condKLDiv_def]
  refine lintegral_congr fun z ↦ (ENNReal.ofReal_toReal ?_).symm
  exact InformationTheory.klDiv_withDensity_ne_top_of_bounds (meas_x hg₀ z) (meas_x hgD z) hC₀
    (fun x ↦ ⟨hg₀_lb x z, hg₀_ub x z⟩) (fun x ↦ ⟨hgD_lb x z, hgD_ub x z⟩)
    (hg₀.integral_eq_one z)
/-- Real-valued bound on the `PZ`-integral of fiberwise KL divergences deduced from
`condKLDiv μX PZ g₀ gD ≤ ENNReal.ofReal ε_G` under uniform two-sided density bounds. -/
theorem integral_toReal_klDiv_le_of_condKLDiv_le {g₀ gD : 𝒳 → 𝒵 → ℝ} {C₀ C_G ε_G : ℝ}
    (hg₀ : IsCondDensity μX g₀) (hgD : IsCondDensity μX gD) (hC₀ : 0 < C₀)
    (hg₀_lb : ∀ x z, C₀ ≤ g₀ x z) (hg₀_ub : ∀ x z, g₀ x z ≤ C_G)
    (hgD_lb : ∀ x z, C₀ ≤ gD x z) (hgD_ub : ∀ x z, gD x z ≤ C_G)
    (hεG : 0 ≤ ε_G) (hkl : condKLDiv μX PZ g₀ gD ≤ ENNReal.ofReal ε_G) :
    ∫ z, (InformationTheory.klDiv (μX.withDensity (fun x ↦ ENNReal.ofReal (g₀ x z)))
      (μX.withDensity (fun x ↦ ENNReal.ofReal (gD x z)))).toReal ∂PZ ≤ ε_G := by
  rw [condKLDiv_eq_ofReal_integral_toReal μX PZ hg₀ hgD hC₀ hg₀_lb hg₀_ub hgD_lb hgD_ub] at hkl
  exact (ENNReal.ofReal_le_ofReal_iff hεG).mp hkl
private lemma integrable_g0_mul_sq_mleTransformedFn {g₀ g : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) (hg : IsCondDensity μX g) (hg₀_pos : ∀ x z, 0 < g₀ x z) :
    Integrable (fun p : 𝒳 × 𝒵 ↦ g₀ p.1 p.2 * (mleTransformedFn g₀ g p - 1) ^ 2) (μX.prod PZ) :=
  (((integrable_uncurry_isCondDensity μX PZ hg).div_const 2).add
    ((integrable_uncurry_isCondDensity μX PZ hg₀).const_mul (3 / 2))).mono'
    (hg₀.measurable.mul ((((hg.measurable.add hg₀.measurable).div
      (hg₀.measurable.const_mul 2)).sqrt.sub measurable_const).pow_const 2)).aestronglyMeasurable
    (ae_of_all _ fun p ↦ by
      dsimp only [Pi.add_apply]
      rw [mleTransformedFn_sq_sub_one_mul p (hg.nonneg p.1 p.2) (hg₀_pos p.1 p.2),
        Real.norm_of_nonneg (sq_nonneg _), sub_sq,
        Real.sq_sqrt (by linarith [hg.nonneg p.1 p.2, hg₀.nonneg p.1 p.2]),
        Real.sq_sqrt (hg₀.nonneg p.1 p.2)]
      linarith [mul_nonneg (Real.sqrt_nonneg ((g p.1 p.2 + g₀ p.1 p.2) / 2))
        (Real.sqrt_nonneg (g₀ p.1 p.2))])
/-- Exact $L^2(P_{XZ})$ identification of `mleTransformedFn g₀ g - 1`. -/
theorem l2Norm_sq_mleTransformedFn_sub_one {g₀ g : 𝒳 → 𝒵 → ℝ} (hg₀ : IsCondDensity μX g₀)
    (hg : IsCondDensity μX g) (hg₀_pos : ∀ x z, 0 < g₀ x z) :
    (l2Norm (jointXZMeasure μX PZ g₀) (fun p ↦ mleTransformedFn g₀ g p - 1)) ^ 2 =
      ∫ z, InformationTheory.sqHellingerIntegral μX (fun x ↦ (g x z + g₀ x z) / 2)
        (fun x ↦ g₀ x z) ∂PZ := by
  rw [l2Norm_sq, integral_jointXZ_eq_prod μX PZ hg₀,
    integral_prod_symm _ (integrable_g0_mul_sq_mleTransformedFn μX PZ hg₀ hg hg₀_pos)]
  exact integral_congr_ae (ae_of_all PZ fun z ↦ by
    dsimp only; rw [InformationTheory.sqHellingerIntegral_def]
    exact integral_congr_ae (ae_of_all μX fun x ↦
      mleTransformedFn_sq_sub_one_mul (x, z) (hg.nonneg x z) (hg₀_pos x z)))
/-- Negative-log transformed loss is `1`-strongly convex at `fStar ≡ 1`. -/
theorem isStronglyConvexLossAt_negLog_mle {g₀ : 𝒳 → 𝒵 → ℝ} (hg₀ : IsCondDensity μX g₀)
    (hg₀_pos : ∀ x z, 0 < g₀ x z) {𝒢 : Set (𝒳 → 𝒵 → ℝ)} (h𝒢 : ∀ g ∈ 𝒢, IsCondDensity μX g) :
    IsStronglyConvexLossAt (jointXZMeasure μX PZ g₀) (fun f p ↦ -Real.log (f p)) (fun _ _ ↦ 0)
      (mleTransformedFn g₀ '' 𝒢) (fun _ ↦ 1) 1 := by
  rintro _ ⟨g, hg_mem, rfl⟩; have hg := h𝒢 g hg_mem
  have hg_int := integrable_uncurry_isCondDensity μX PZ hg
  have hg₀_int := integrable_uncurry_isCondDensity μX PZ hg₀
  have hlog_int : Integrable (fun p : 𝒳 × 𝒵 ↦
      g₀ p.1 p.2 * (-Real.log (mleTransformedFn g₀ g p))) (μX.prod PZ) :=
    ((hg₀_int.const_mul (Real.log 2 + 1 / 2)).add (hg_int.const_mul (1 / 2))).mono'
      (hg₀.measurable.mul (((hg.measurable.add hg₀.measurable).div
        (hg₀.measurable.const_mul 2)).sqrt.log.neg)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        dsimp only [mleTransformedFn, Pi.add_apply]
        have ha := hg.nonneg p.1 p.2; have hb := hg₀_pos p.1 p.2
        set r := (g p.1 p.2 + g₀ p.1 p.2) / (2 * g₀ p.1 p.2); have hr : 0 < r := by positivity
        have hlo : -Real.log 2 ≤ Real.log r := by
          rw [← Real.log_inv, ← one_div]
          exact Real.log_le_log (by norm_num) ((le_div_iff₀ (by positivity)).mpr (by linarith))
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hb, mul_comm]
        exact (mul_le_mul_of_nonneg_right (show |-Real.log (Real.sqrt r)| ≤ Real.log 2 + r by
          rw [Real.log_sqrt hr.le, abs_le]; have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
          have := Real.log_le_sub_one_of_pos hr; constructor <;> linarith) hb.le).trans_eq
          (by dsimp [r]; field_simp [hb.ne']; ring))
  have hdiff_int : Integrable (fun p : 𝒳 × 𝒵 ↦ (1 / 4 : ℝ) * (g p.1 p.2 - g₀ p.1 p.2))
      (μX.prod PZ) := (hg_int.sub hg₀_int).const_mul (1 / 4 : ℝ)
  simp only [Real.log_one, neg_zero, sub_zero, zero_mul]
  rw [l2Norm_sq, integral_jointXZ_eq_prod μX PZ hg₀, integral_jointXZ_eq_prod μX PZ hg₀,
    ← integral_const_mul, show ∫ p, g₀ p.1 p.2 * -Real.log (mleTransformedFn g₀ g p) ∂(μX.prod PZ) =
      ∫ p, (g₀ p.1 p.2 * -Real.log (mleTransformedFn g₀ g p) +
        (1 / 4) * (g p.1 p.2 - g₀ p.1 p.2)) ∂(μX.prod PZ) by
      rw [integral_add hlog_int hdiff_int, integral_const_mul, integral_sub hg_int hg₀_int,
        integral_prod_symm _ hg_int, integral_prod_symm _ hg₀_int]
      simp [hg.integral_eq_one, hg₀.integral_eq_one]]
  refine integral_mono ((integrable_g0_mul_sq_mleTransformedFn μX PZ hg₀ hg hg₀_pos).const_mul _)
    (hlog_int.add hdiff_int) fun p ↦ ?_
  have h0 := hg₀_pos p.1 p.2; have h1 := hg.nonneg p.1 p.2
  have hrat : 0 < (g p.1 p.2 + g₀ p.1 p.2) / (2 * g₀ p.1 p.2) := by positivity
  have ht2 : g₀ p.1 p.2 * (mleTransformedFn g₀ g p ^ 2 - 1) = (1 / 2) * (g p.1 p.2 - g₀ p.1 p.2) :=
    by rw [mleTransformedFn_apply, Real.sq_sqrt hrat.le]; field_simp [h0.ne']; ring
  have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hrat)
  rw [← mleTransformedFn_apply] at hlog; nlinarith
/-- Conditional squared Hellinger risk is bounded by `32` times the expected `mleMixLoss`. -/
theorem condSqHellinger_le_mul_integral_mleMixLoss {g₀ g : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) (hg : IsCondDensity μX g) (hg₀_pos : ∀ x z, 0 < g₀ x z) :
    condSqHellinger μX PZ g₀ g ≤
      32 * ∫ p, mleMixLoss g₀ p (g p.1 p.2) ∂(jointXZMeasure μX PZ g₀) := by
  have hmix : IsCondDensity μX (fun x z ↦ (g x z + g₀ x z) / 2) :=
    ⟨(hg.measurable.add hg₀.measurable).div_const 2,
      fun x z ↦ div_nonneg (add_nonneg (hg.nonneg x z) (hg₀.nonneg x z)) (by norm_num),
      fun z ↦ by rw [integral_div, integral_add (hg.integrable z) (hg₀.integrable z),
        hg.integral_eq_one z, hg₀.integral_eq_one z]; norm_num⟩
  have hsc := isStronglyConvexLossAt_negLog_mle μX PZ hg₀ hg₀_pos (𝒢 := {g})
    (by rintro _ rfl; exact hg) (mleTransformedFn g₀ g) (mem_image_of_mem _ rfl)
  simp only [Real.log_one, neg_zero, sub_zero, zero_mul] at hsc
  rw [l2Norm_sq_mleTransformedFn_sub_one μX PZ hg₀ hg hg₀_pos,
    integral_congr_ae (ae_of_all _ fun p ↦ (mleMixLoss_eq_neg_log_mleTransformedFn
      (hg.nonneg p.1 p.2) (hg₀_pos p.1 p.2)).symm)] at hsc
  refine le_trans (show condSqHellinger μX PZ g₀ g ≤ 16 * ∫ z, InformationTheory.sqHellingerIntegral
      μX (fun x ↦ (g x z + g₀ x z) / 2) (fun x ↦ g₀ x z) ∂PZ by
    rw [condSqHellinger_def, ← integral_const_mul]
    refine integral_mono (integrable_sqHellingerIntegral_cond μX PZ hg hg₀)
      ((integrable_sqHellingerIntegral_cond μX PZ hmix hg₀).const_mul 16) fun z ↦ ?_
    rw [InformationTheory.sqHellingerIntegral_comm μX (fun x ↦ g x z),
      InformationTheory.sqHellingerIntegral_comm μX (fun x ↦ (g x z + g₀ x z) / 2)]
    simpa only [show (fun x ↦ (1 / 2 : ℝ) * g₀ x z + (1 - 1 / 2) * g x z) =
        fun x ↦ (g x z + g₀ x z) / 2 by ext; ring, show (4 : ℝ) / (1 - 1 / 2) ^ 2 = 16 by norm_num]
      using InformationTheory.sqHellingerIntegral_le_four_div_sq_mul_mixture (u := 1 / 2)
        (hg₀.nonneg · z) (hg.nonneg · z) (hg₀.integrable z) (hg.integrable z) (by norm_num)
        (by norm_num)) (by linarith)
/-- Squared $L^2(P_{XZ})$ discrepancy of bounded densities is controlled by `condSqHellinger`. -/
theorem l2Norm_sq_sub_le_mul_condSqHellinger {g₀ g : 𝒳 → 𝒵 → ℝ} {C_G : ℝ}
    (hg₀ : IsCondDensity μX g₀) (hg : IsCondDensity μX g)
    (hg₀_ub : ∀ x z, g₀ x z ≤ C_G) (hg_ub : ∀ x z, g x z ≤ C_G) :
    (l2Norm (jointXZMeasure μX PZ g₀) (fun p ↦ g p.1 p.2 - g₀ p.1 p.2)) ^ 2 ≤
      4 * C_G ^ 2 * condSqHellinger μX PZ g₀ g := by
  have hCG := pos_of_isCondDensity_le PZ hg₀ hg₀_ub
  refine (l2Norm_sq_sub_le_mul_condL2 μX PZ hg₀ hg hg₀ hg₀_ub hg_ub hg₀_ub).trans ?_
  rw [condSqHellinger_def, show 4 * C_G ^ 2 = C_G * (4 * C_G) by ring, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hCG.le; rw [← integral_const_mul]
  exact integral_mono (integrable_sq_sub_fiber μX PZ hg hg₀ hg_ub hg₀_ub)
    ((integrable_sqHellingerIntegral_cond μX PZ hg hg₀).const_mul (4 * C_G)) fun z ↦
      InformationTheory.integral_sq_sub_le_four_mul_sqHellingerIntegral (hg.nonneg · z)
        (hg₀.nonneg · z) (hg_ub · z) (hg₀_ub · z) hCG.le (hg.integrable z) (hg₀.integrable z)
private lemma l2Norm_sub_le_sqrt_hellinger {g₀ g : 𝒳 → 𝒵 → ℝ} {C_G : ℝ}
    (hg₀ : IsCondDensity μX g₀) (hg : IsCondDensity μX g)
    (hg₀_ub : ∀ x z, g₀ x z ≤ C_G) (hg_ub : ∀ x z, g x z ≤ C_G) :
    l2Norm (jointXZMeasure μX PZ g₀) (fun p ↦ g p.1 p.2 - g₀ p.1 p.2) ≤
      2 * C_G * Real.sqrt (condSqHellinger μX PZ g₀ g) := by
  have hCG := pos_of_isCondDensity_le PZ hg₀ hg₀_ub
  rw [← sq_le_sq₀ (l2Norm_nonneg _ _) (by positivity), mul_pow, mul_pow,
    Real.sq_sqrt (condSqHellinger_nonneg μX PZ g₀ g)]
  exact (l2Norm_sq_sub_le_mul_condSqHellinger μX PZ hg₀ hg hg₀_ub hg_ub).trans_eq (by ring)
private lemma mleMixLoss_localized_prob {n : ℕ} (hn : 0 < n) {g₀ gRef : 𝒳 → 𝒵 → ℝ}
    {𝒢 : Set (𝒳 → 𝒵 → ℝ)} {C₀ C_G δ_G : ℝ} (hg₀ : IsCondDensity μX g₀) (hC₀ : 0 < C₀)
    (hCG : 0 < C_G) (hg₀_lb : ∀ x z, C₀ ≤ g₀ x z)
    (h𝒢 : ∀ g ∈ 𝒢, IsCondDensity μX g ∧ ∀ x z, g x z ≤ C_G) (hgRef : gRef ∈ 𝒢)
    (hsep : HasCountablePointwiseDense (Function.uncurry '' 𝒢))
    (hcrit : IsCriticalRadius (jointXZMeasure μX PZ g₀) n (Function.uncurry '' 𝒢) δ_G)
    (hnδ : 2 * Real.log (2 + C_G / δ_G) ≤ (n : ℝ) * δ_G ^ 2) :
    1 - 2 * Real.exp (-(1 / 40 : ℝ) * (n : ℝ) * δ_G ^ 2 / (1 + C_G)) ≤
      (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).real
        { ω | ∀ f ∈ Function.uncurry '' 𝒢,
          |empiricalExpectation ω (fun p ↦ mleMixLoss g₀ p (f p) -
              mleMixLoss g₀ p (Function.uncurry gRef p)) -
            ∫ p, (mleMixLoss g₀ p (f p) -
              mleMixLoss g₀ p (Function.uncurry gRef p)) ∂(jointXZMeasure μX PZ g₀)| ≤
            32 * (1 / (2 * C₀)) *
              (δ_G * l2Norm (jointXZMeasure μX PZ g₀) (f - Function.uncurry gRef) + δ_G ^ 2) } := by
  have := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  exact localized_lipschitz_concentration (jointXZMeasure μX PZ g₀) hn hsep
    (by rintro _ ⟨g, hg, rfl⟩; exact (h𝒢 g hg).1.measurable) hCG
    (by rintro _ ⟨g, hg, rfl⟩ p; exact (abs_of_nonneg ((h𝒢 g hg).1.nonneg p.1 p.2)).symm ▸
      (h𝒢 g hg).2 p.1 p.2) (mem_image_of_mem Function.uncurry hgRef) (ℓ := mleMixLoss g₀)
    (fun _ ↦ (((measurable_const.add hg₀.measurable).div
      (hg₀.measurable.const_mul 2)).log).const_mul (-(1 / 2)))
    (L := 1 / (2 * C₀)) (by positivity)
    (fun p u v ↦ mleMixLoss_lipschitz hC₀ (hg₀_lb p.1 p.2) u v) hcrit hnδ

private lemma measurableSet_mleMixLoss_good {n : ℕ} {g₀ gRef : 𝒳 → 𝒵 → ℝ}
    {𝒢 : Set (𝒳 → 𝒵 → ℝ)} {C₀ C_G δ_G : ℝ} (hg₀ : IsCondDensity μX g₀) (hC₀ : 0 < C₀)
    (hg₀_lb : ∀ x z, C₀ ≤ g₀ x z)
    (h𝒢 : ∀ g ∈ 𝒢, IsCondDensity μX g ∧ ∀ x z, g x z ≤ C_G) (hgRef : gRef ∈ 𝒢)
    (hsep : HasCountablePointwiseDense (Function.uncurry '' 𝒢)) :
    MeasurableSet { ω : Fin n → 𝒳 × 𝒵 | ∀ f ∈ Function.uncurry '' 𝒢,
      |empiricalExpectation ω (fun p ↦ mleMixLoss g₀ p (f p) -
          mleMixLoss g₀ p (Function.uncurry gRef p)) -
        ∫ p, (mleMixLoss g₀ p (f p) -
          mleMixLoss g₀ p (Function.uncurry gRef p)) ∂(jointXZMeasure μX PZ g₀)| ≤
        32 * (1 / (2 * C₀)) *
          (δ_G * l2Norm (jointXZMeasure μX PZ g₀) (f - Function.uncurry gRef) + δ_G ^ 2) } := by
  have := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  let P := jointXZMeasure μX PZ g₀
  have hL : 0 < 1 / (2 * C₀) := by positivity
  have hℓ_lip : ∀ p u v, |mleMixLoss g₀ p u - mleMixLoss g₀ p v| ≤ (1 / (2 * C₀)) * |u - v| :=
    fun p u v ↦ mleMixLoss_lipschitz hC₀ (hg₀_lb p.1 p.2) u v
  have hfm : ∀ f ∈ Function.uncurry '' 𝒢, Measurable f := by
    rintro _ ⟨g, hg, rfl⟩; exact (h𝒢 g hg).1.measurable
  have hfb : ∀ f ∈ Function.uncurry '' 𝒢, ∀ p, |f p| ≤ C_G := by
    rintro _ ⟨g, hg, rfl⟩ p
    exact (abs_of_nonneg ((h𝒢 g hg).1.nonneg p.1 p.2)).symm ▸ (h𝒢 g hg).2 p.1 p.2
  have hℓm : ∀ f ∈ Function.uncurry '' 𝒢, Measurable (fun p ↦ mleMixLoss g₀ p (f p)) := fun f hf ↦
    ((((measurable_const.max (hfm f hf)).add hg₀.measurable).div
      (hg₀.measurable.const_mul 2)).log).const_mul _
  obtain ⟨𝒟, hsub, hcnt, hlim⟩ := hsep
  let f₀ := Function.uncurry gRef
  have hf₀ : f₀ ∈ Function.uncurry '' 𝒢 := mem_image_of_mem _ hgRef
  have heq : { ω : Fin n → 𝒳 × 𝒵 | ∀ f ∈ Function.uncurry '' 𝒢,
        |empiricalExpectation ω (fun p ↦ mleMixLoss g₀ p (f p) - mleMixLoss g₀ p (f₀ p)) -
          ∫ p, (mleMixLoss g₀ p (f p) - mleMixLoss g₀ p (f₀ p)) ∂P| ≤
          32 * (1 / (2 * C₀)) * (δ_G * l2Norm P (f - f₀) + δ_G ^ 2) } =
      ⋂ f ∈ 𝒟, { ω : Fin n → 𝒳 × 𝒵 |
        |empiricalExpectation ω (fun p ↦ mleMixLoss g₀ p (f p) - mleMixLoss g₀ p (f₀ p)) -
          ∫ p, (mleMixLoss g₀ p (f p) - mleMixLoss g₀ p (f₀ p)) ∂P| ≤
          32 * (1 / (2 * C₀)) * (δ_G * l2Norm P (f - f₀) + δ_G ^ 2) } := by
    ext ω; simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun hω f hf ↦ hω f (hsub hf), fun hω f hf ↦ ?_⟩
    obtain ⟨u, hu, hu_lim⟩ := hlim f hf
    have hℓ_lim : ∀ p, Tendsto (fun k ↦ mleMixLoss g₀ p (u k p) - mleMixLoss g₀ p (f₀ p))
        atTop (𝓝 (mleMixLoss g₀ p (f p) - mleMixLoss g₀ p (f₀ p))) := fun p ↦ by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      have h0 : Tendsto (fun k ↦ (1 / (2 * C₀)) * |u k p - f p|) atTop (𝓝 0) := by
        simpa using ((hu_lim p).sub (tendsto_const_nhds (x := f p))).abs.const_mul (1 / (2 * C₀))
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ by rw [Real.norm_eq_abs, sub_sub_sub_cancel_right]; exact hℓ_lip p (u k p) (f p))
        h0
    have hemp_lim : Tendsto (fun k ↦ empiricalExpectation ω (fun p ↦
          mleMixLoss g₀ p (u k p) - mleMixLoss g₀ p (f₀ p))) atTop
        (𝓝 (empiricalExpectation ω (fun p ↦ mleMixLoss g₀ p (f p) - mleMixLoss g₀ p (f₀ p)))) := by
      simp_rw [empiricalExpectation_def]
      exact tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦ hℓ_lim (ω i))
    have hint_lim : Tendsto (fun k ↦ ∫ p, (mleMixLoss g₀ p (u k p) - mleMixLoss g₀ p (f₀ p)) ∂P)
        atTop (𝓝 (∫ p, (mleMixLoss g₀ p (f p) - mleMixLoss g₀ p (f₀ p)) ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ (1 / (2 * C₀)) * (2 * C_G))
        (fun k ↦ ((hℓm _ (hsub (hu k))).sub (hℓm f₀ hf₀)).aestronglyMeasurable)
        (integrable_const _) (fun k ↦ ae_of_all P fun p ↦ by
          rw [Real.norm_eq_abs]; exact (hℓ_lip p _ _).trans (mul_le_mul_of_nonneg_left
            (by linarith [abs_sub (u k p) (f₀ p), hfb _ (hsub (hu k)) p, hfb f₀ hf₀ p]) hL.le))
        (ae_of_all P hℓ_lim)
    have hl2_lim : Tendsto (fun k ↦ l2Norm P (u k - f₀)) atTop (𝓝 (l2Norm P (f - f₀))) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp <|
        tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * C_G) ^ 2)
          (fun k ↦ (((hfm _ (hsub (hu k))).sub (hfm f₀ hf₀)).pow_const 2).aestronglyMeasurable)
          (integrable_const _) (fun k ↦ ae_of_all P fun p ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (by
              dsimp only [Pi.sub_apply]
              linarith [abs_sub (u k p) (f₀ p), hfb _ (hsub (hu k)) p, hfb f₀ hf₀ p]) 2)
          (ae_of_all P fun p ↦ ((hu_lim p).sub tendsto_const_nhds).pow 2)
    exact le_of_tendsto_of_tendsto (hemp_lim.sub hint_lim).abs
      (((hl2_lim.const_mul δ_G).add tendsto_const_nhds).const_mul (32 * (1 / (2 * C₀))))
      (Eventually.of_forall fun k ↦ hω (u k) (hu k))
  rw [heq]
  exact MeasurableSet.biInter hcnt fun f hf ↦ measurableSet_le
    (continuous_abs.measurable.comp ((measurable_empiricalExpectation
      ((hℓm f (hsub hf)).sub (hℓm f₀ hf₀))).sub measurable_const)) measurable_const

/-- Measurable Stage-1 good event and complement tail bound for well-specified conditional MLE
squared Hellinger convergence. -/
theorem mle_wellSpecified_good_subset {n : ℕ} (hn : 0 < n) {g₀ : 𝒳 → 𝒵 → ℝ}
    {𝒢 : Set (𝒳 → 𝒵 → ℝ)} {C₀ C_G δ_G : ℝ} (hg₀_mem : g₀ ∈ 𝒢) (hC₀ : 0 < C₀)
    (hg₀_lb : ∀ x z, C₀ ≤ g₀ x z) (h𝒢 : ∀ g ∈ 𝒢, IsCondDensity μX g ∧ ∀ x z, g x z ≤ C_G)
    (hsep : HasCountablePointwiseDense (Function.uncurry '' 𝒢))
    (hcrit : IsCriticalRadius (jointXZMeasure μX PZ g₀) n (Function.uncurry '' 𝒢) δ_G)
    (hnδ : 2 * Real.log (2 + C_G / δ_G) ≤ (n : ℝ) * δ_G ^ 2) :
    ∃ M_good : Set (Fin n → 𝒳 × 𝒵), MeasurableSet M_good ∧
      (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).real M_goodᶜ ≤
        2 * Real.exp (-(1 / 40 : ℝ) * (n : ℝ) * δ_G ^ 2 / (1 + C_G)) ∧
      M_good ⊆ { ω | ∀ gHat, IsConditionalMLE ω 𝒢 gHat →
        condSqHellinger μX PZ g₀ gHat ≤ ((1024 * C_G / C₀) ^ 2 + 1024 / C₀) * δ_G ^ 2 } := by
  have hg₀ := (h𝒢 g₀ hg₀_mem).1; have hg₀_ub := (h𝒢 g₀ hg₀_mem).2
  have hCG := pos_of_isCondDensity_le PZ hg₀ hg₀_ub
  have := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  let M_good : Set (Fin n → 𝒳 × 𝒵) := { ω | ∀ f ∈ Function.uncurry '' 𝒢,
    |empiricalExpectation ω (fun p ↦ mleMixLoss g₀ p (f p) -
        mleMixLoss g₀ p (Function.uncurry g₀ p)) -
      ∫ p, (mleMixLoss g₀ p (f p) -
        mleMixLoss g₀ p (Function.uncurry g₀ p)) ∂(jointXZMeasure μX PZ g₀)| ≤
      32 * (1 / (2 * C₀)) *
        (δ_G * l2Norm (jointXZMeasure μX PZ g₀) (f - Function.uncurry g₀) + δ_G ^ 2) }
  have hM_m : MeasurableSet M_good :=
    measurableSet_mleMixLoss_good μX PZ hg₀ hC₀ hg₀_lb h𝒢 hg₀_mem hsep
  refine ⟨M_good, hM_m, ?_, ?_⟩
  · rw [probReal_compl_eq_one_sub hM_m]
    linarith [mleMixLoss_localized_prob μX PZ hn hg₀ hC₀ hCG hg₀_lb h𝒢 hg₀_mem hsep hcrit hnδ]
  · intro ω hω gHat hmle
    have hgHat := (h𝒢 gHat hmle.1).1; have hgHat_ub := (h𝒢 gHat hmle.1).2
    have hgHat_pos := hmle.pos_of_exists_pos ⟨g₀, hg₀_mem, fun i ↦ hC₀.trans_le (hg₀_lb _ _)⟩
    have hloc := (neg_le_abs _).trans (hω (Function.uncurry gHat) (mem_image_of_mem _ hmle.1))
    simp_rw [show ∀ p, mleMixLoss g₀ p (Function.uncurry g₀ p) = 0 from
      fun p ↦ mleMixLoss_self (hC₀.trans_le (hg₀_lb p.1 p.2)), sub_zero] at hloc
    have hle := hmle.empiricalExpectation_neg_log_le hg₀_mem (fun i ↦ hC₀.trans_le (hg₀_lb _ _))
    have hemp : empiricalExpectation ω (fun p ↦ mleMixLoss g₀ p (gHat p.1 p.2)) ≤ 0 :=
      (emp_mleMixLoss_le_quarter_sub hn ω (fun x z ↦ hC₀.trans_le (hg₀_lb x z)) hgHat_pos).trans
        (by linarith)
    set x := Real.sqrt (condSqHellinger μX PZ g₀ gHat)
    have hx_sq : x ^ 2 = condSqHellinger μX PZ g₀ gHat :=
      Real.sq_sqrt (condSqHellinger_nonneg μX PZ g₀ gHat)
    have hl2 : l2Norm (jointXZMeasure μX PZ g₀) (Function.uncurry gHat - Function.uncurry g₀) ≤
        2 * C_G * x := l2Norm_sub_le_sqrt_hellinger μX PZ hg₀ hgHat hg₀_ub hgHat_ub
    have h1 := mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left hl2 hcrit.1.le)
      (δ_G ^ 2)) (show 0 ≤ 16 / C₀ by positivity)
    rw [show 32 * (1 / (2 * C₀)) = 16 / C₀ by ring] at hloc
    change -(empiricalExpectation ω (fun p ↦ mleMixLoss g₀ p (gHat p.1 p.2)) -
      ∫ p, mleMixLoss g₀ p (gHat p.1 p.2) ∂(jointXZMeasure μX PZ g₀)) ≤ _ at hloc
    have h2 := hx_sq.symm ▸ condSqHellinger_le_mul_integral_mleMixLoss μX PZ hg₀ hgHat
      (fun x z ↦ hC₀.trans_le (hg₀_lb x z))
    exact hx_sq ▸ (quad_rate_bound (show x ^ 2 ≤
        (1024 * C_G / C₀) * δ_G * x + (512 / C₀) * δ_G ^ 2 by
      linarith [show 32 * ((16 / C₀) * (δ_G * (2 * C_G * x) + δ_G ^ 2)) =
        (1024 * C_G / C₀) * δ_G * x + (512 / C₀) * δ_G ^ 2 by ring])).trans_eq (by ring)

/-- Well-specified conditional MLE Hellinger convergence rate. -/
theorem mle_hellinger_convergence_wellSpecified {n : ℕ} (hn : 0 < n) {g₀ : 𝒳 → 𝒵 → ℝ}
    {𝒢 : Set (𝒳 → 𝒵 → ℝ)} {C₀ C_G δ_G : ℝ} (hg₀_mem : g₀ ∈ 𝒢) (hC₀ : 0 < C₀)
    (hg₀_lb : ∀ x z, C₀ ≤ g₀ x z) (h𝒢 : ∀ g ∈ 𝒢, IsCondDensity μX g ∧ ∀ x z, g x z ≤ C_G)
    (hsep : HasCountablePointwiseDense (Function.uncurry '' 𝒢))
    (hcrit : IsCriticalRadius (jointXZMeasure μX PZ g₀) n (Function.uncurry '' 𝒢) δ_G)
    (hnδ : 2 * Real.log (2 + C_G / δ_G) ≤ (n : ℝ) * δ_G ^ 2) :
    1 - 2 * Real.exp (-(1 / 40 : ℝ) * (n : ℝ) * δ_G ^ 2 / (1 + C_G)) ≤
      (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).real
        { ω | ∀ gHat, IsConditionalMLE ω 𝒢 gHat →
          condSqHellinger μX PZ g₀ gHat ≤ ((1024 * C_G / C₀) ^ 2 + 1024 / C₀) * δ_G ^ 2 } := by
  have := isProbabilityMeasure_jointXZMeasure μX PZ (h𝒢 g₀ hg₀_mem).1
  obtain ⟨M_good, hMm, hMc, hsub⟩ :=
    mle_wellSpecified_good_subset μX PZ hn hg₀_mem hC₀ hg₀_lb h𝒢 hsep hcrit hnδ
  have hM : 1 - 2 * Real.exp (-(1 / 40 : ℝ) * (n : ℝ) * δ_G ^ 2 / (1 + C_G)) ≤
      (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).real M_good := by
    rw [probReal_compl_eq_one_sub hMm] at hMc; linarith
  exact hM.trans (measureReal_mono hsub)

/-- Complement tail bound for well-specified conditional MLE Hellinger convergence. -/
theorem mle_hellinger_convergence_wellSpecified_compl_le {n : ℕ} (hn : 0 < n) {g₀ : 𝒳 → 𝒵 → ℝ}
    {𝒢 : Set (𝒳 → 𝒵 → ℝ)} {C₀ C_G δ_G : ℝ} (hg₀_mem : g₀ ∈ 𝒢) (hC₀ : 0 < C₀)
    (hg₀_lb : ∀ x z, C₀ ≤ g₀ x z) (h𝒢 : ∀ g ∈ 𝒢, IsCondDensity μX g ∧ ∀ x z, g x z ≤ C_G)
    (hsep : HasCountablePointwiseDense (Function.uncurry '' 𝒢))
    (hcrit : IsCriticalRadius (jointXZMeasure μX PZ g₀) n (Function.uncurry '' 𝒢) δ_G)
    (hnδ : 2 * Real.log (2 + C_G / δ_G) ≤ (n : ℝ) * δ_G ^ 2) :
    (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).real
        { ω | ∀ gHat, IsConditionalMLE ω 𝒢 gHat →
          condSqHellinger μX PZ g₀ gHat ≤ ((1024 * C_G / C₀) ^ 2 + 1024 / C₀) * δ_G ^ 2 }ᶜ ≤
      2 * Real.exp (-(1 / 40 : ℝ) * (n : ℝ) * δ_G ^ 2 / (1 + C_G)) := by
  have := isProbabilityMeasure_jointXZMeasure μX PZ (h𝒢 g₀ hg₀_mem).1
  obtain ⟨M_good, _, hMc, hsub⟩ :=
    mle_wellSpecified_good_subset μX PZ hn hg₀_mem hC₀ hg₀_lb h𝒢 hsep hcrit hnδ
  exact (measureReal_mono (compl_subset_compl.mpr hsub)).trans hMc
private lemma bernstein_mle_remainder_tail {n : ℕ} (hn : 0 < n) {g₀ gD : 𝒳 → 𝒵 → ℝ}
    {C₀ C_G δ_G ε_G : ℝ} (hg₀ : IsCondDensity μX g₀) (hgD : IsCondDensity μX gD) (hC₀ : 0 < C₀)
    (hg₀_lb : ∀ x z, C₀ ≤ g₀ x z) (hg₀_ub : ∀ x z, g₀ x z ≤ C_G)
    (hgD_lb : ∀ x z, C₀ ≤ gD x z) (hgD_ub : ∀ x z, gD x z ≤ C_G)
    (hεG : 0 ≤ ε_G) (hkl : condKLDiv μX PZ g₀ gD ≤ ENNReal.ofReal ε_G) (hδ : 0 < δ_G) :
    let P := jointXZMeasure μX PZ g₀
    let r : 𝒳 × 𝒵 → ℝ := fun p ↦
      (1 / 4) * Real.log (g₀ p.1 p.2 / gD p.1 p.2) - mleMixLoss g₀ p (gD p.1 p.2)
    (Measure.pi fun _ : Fin n ↦ P).real
        { ω | (C_G / C₀) * (δ_G ^ 2 + ε_G) < empiricalExpectation ω r - ∫ p, r p ∂P } ≤
      Real.exp (-(1 / 40 : ℝ) * (n : ℝ) * δ_G ^ 2 / (1 + C_G)) := by
  intro P r; have := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  have hCG := pos_of_isCondDensity_le PZ hg₀ hg₀_ub
  have hK_ge : 1 ≤ C_G / C₀ := let ⟨⟨x₀⟩, ⟨z₀⟩⟩ := nonempty_of_isCondDensity PZ hg₀
    (one_le_div hC₀).mpr ((hg₀_lb x₀ z₀).trans (hg₀_ub x₀ z₀))
  have hkl_real := integral_toReal_klDiv_le_of_condKLDiv_le μX PZ hg₀ hgD hC₀ hg₀_lb hg₀_ub
    hgD_lb hgD_ub hεG hkl
  have hr_bnd : ∀ p, 0 ≤ r p ∧ r p ≤ (1 / 4) * |Real.log (g₀ p.1 p.2 / gD p.1 p.2)| := fun p ↦ by
    have ha := hC₀.trans_le (hg₀_lb p.1 p.2); have hb := hC₀.trans_le (hgD_lb p.1 p.2)
    refine ⟨by dsimp [r]; have := mleMixLoss_le_quarter_log_div ha hb
               rw [Real.log_div ha.ne' hb.ne']; linarith, ?_⟩
    dsimp only [r]; rw [mleMixLoss_def, max_eq_right hb.le]
    rcases le_total (gD p.1 p.2) (g₀ p.1 p.2) with hle | hle
    · linarith [Real.log_nonpos (by positivity) ((div_le_one (by positivity)).mpr
        (by linarith : gD p.1 p.2 + g₀ p.1 p.2 ≤ 2 * g₀ p.1 p.2)),
        le_abs_self (Real.log (g₀ p.1 p.2 / gD p.1 p.2))]
    · have : Real.log ((gD p.1 p.2 + g₀ p.1 p.2) / (2 * g₀ p.1 p.2)) ≤
          -Real.log (g₀ p.1 p.2 / gD p.1 p.2) := by
        rw [← Real.log_inv, inv_div]; exact Real.log_le_log (by positivity)
          ((div_le_div_iff₀ (by positivity) ha).mpr (by nlinarith))
      linarith [neg_le_abs (Real.log (g₀ p.1 p.2 / gD p.1 p.2))]
  have hr_meas : Measurable r := ((hg₀.measurable.div hgD.measurable).log.const_mul _).sub
    (((((measurable_const.max hgD.measurable).add hg₀.measurable).div
      (hg₀.measurable.const_mul 2)).log).const_mul _)
  have hr_le_b : ∀ p, r p ≤ (1 / 4) * (C_G / C₀) := fun p ↦ by
    linarith [(hr_bnd p).2, abs_log_div_le_of_bounds hC₀ hCG ⟨hg₀_lb p.1 p.2, hg₀_ub p.1 p.2⟩
      ⟨hgD_lb p.1 p.2, hgD_ub p.1 p.2⟩, Real.log_le_sub_one_of_pos (div_pos hCG hC₀)]
  have hr_int : Integrable r P :=
    integrable_of_abs_le hr_meas fun p ↦ (abs_of_nonneg (hr_bnd p).1).symm ▸ hr_le_b p
  have hr_sq_le : ∫ p, (r p - ∫ q, r q ∂P) ^ 2 ∂P ≤ (C_G / (4 * C₀)) * ε_G := by
    have hr2 : Integrable (fun p ↦ (r p) ^ 2) P := integrable_of_abs_le (hr_meas.pow_const 2)
      fun p ↦ abs_sq_le_of_abs_le ((abs_of_nonneg (hr_bnd p).1).symm ▸ hr_le_b p)
    have hl2i : Integrable (fun p ↦ (Real.log (g₀ p.1 p.2 / gD p.1 p.2)) ^ 2) P :=
      integrable_of_abs_le ((hg₀.measurable.div hgD.measurable).log.pow_const 2) fun p ↦
        abs_sq_le_of_abs_le (abs_log_div_le_of_bounds hC₀ hCG
          ⟨hg₀_lb p.1 p.2, hg₀_ub p.1 p.2⟩ ⟨hgD_lb p.1 p.2, hgD_ub p.1 p.2⟩)
    have hlog2_le : ∫ p, (Real.log (g₀ p.1 p.2 / gD p.1 p.2)) ^ 2 ∂P ≤ (4 * C_G / C₀) * ε_G := by
      rw [integral_jointXZMeasure μX PZ hg₀ hl2i]
      refine ((integral_mono (integrable_prod_right_of_jointXZ μX PZ hg₀ hl2i)
        ((integrable_condKLDiv_z μX PZ hg₀ hgD hC₀ hg₀_lb hg₀_ub hgD_lb hgD_ub).const_mul _)
        fun z ↦ InformationTheory.integral_sq_log_div_le_of_klDiv (meas_x hg₀ z) (meas_x hgD z)
          hC₀ (fun x ↦ ⟨hg₀_lb x z, hg₀_ub x z⟩) (fun x ↦ ⟨hgD_lb x z, hgD_ub x z⟩)
          (hg₀.integral_eq_one z) (hgD.integral_eq_one z)).trans_eq
          (integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left hkl_real (by positivity))
    refine (show ∫ p, (r p - ∫ q, r q ∂P) ^ 2 ∂P ≤ ∫ p, (r p) ^ 2 ∂P by
      set μr := ∫ q, r q ∂P
      have hsub : Integrable (fun p ↦ (r p) ^ 2 - (2 * μr) * r p) P := hr2.sub (hr_int.const_mul _)
      rw [show (fun p ↦ (r p - μr) ^ 2) = fun p ↦ ((r p) ^ 2 - (2 * μr) * r p) + μr ^ 2 by
          ext; ring, integral_add hsub (integrable_const _), integral_sub hr2 (hr_int.const_mul _),
        integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
      nlinarith [sq_nonneg μr]).trans ((integral_mono hr2 (hl2i.const_mul (1 / 16)) fun p ↦ by
        have := pow_le_pow_left₀ (hr_bnd p).1 (hr_bnd p).2 2; rw [mul_pow, sq_abs] at this; linarith
      ).trans ((integral_const_mul _ _).le.trans
        ((mul_le_mul_of_nonneg_left hlog2_le (by norm_num)).trans_eq (by ring))))
  let Pn : Measure (Fin n → 𝒳 × 𝒵) := Measure.pi fun _ : Fin n ↦ P
  let f : 𝒳 × 𝒵 → ℝ := fun p ↦ r p - ∫ q, r q ∂P
  let X : Fin n → (Fin n → 𝒳 × 𝒵) → ℝ := fun i ω ↦ f (ω i)
  have hf_m : Measurable f := hr_meas.sub measurable_const
  have hind : iIndepFun X Pn := (iIndepFun_pi (μ := fun _ : Fin n ↦ P)
    (fun _ ↦ aemeasurable_id)).comp (fun _ ↦ f) (fun _ ↦ hf_m)
  have hμ_nn : 0 ≤ ∫ q, r q ∂P := integral_nonneg fun p ↦ (hr_bnd p).1
  have hX_mem : ∀ i ∈ (Finset.univ : Finset (Fin n)), MemLp (X i) 2 Pn := fun i _ ↦
    memLp_two_of_abs_le (hf_m.comp (measurable_pi_apply i)) (C := (1 / 4) * (C_G / C₀)) fun ω ↦
      abs_sub_le_of_nonneg_le (hr_bnd (ω i)).1 hμ_nn (hr_le_b (ω i))
        ((integral_mono hr_int (integrable_const _) hr_le_b).trans_eq (by simp))
  have hX_mean : ∀ i ∈ (Finset.univ : Finset (Fin n)), Pn[X i] = 0 := fun i _ ↦ by
    dsimp only [Pn, X]; rw [integral_eval_pi P i f hf_m]; dsimp only [f]
    rw [integral_sub hr_int (integrable_const _)]; simp
  let t : ℝ := (C_G / C₀) * (δ_G ^ 2 + ε_G); have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine (measureReal_mono (show { ω | t < empiricalExpectation ω r - ∫ p, r p ∂P } ⊆
    { ω | (n : ℝ) * t ≤ ∑ i ∈ Finset.univ, X i ω } from fun ω hω ↦ by
      change (n : ℝ) * t ≤ _
      rw [show ∑ i ∈ Finset.univ, X i ω = (n : ℝ) * (empiricalExpectation ω r - ∫ p, r p ∂P) by
        simp only [X, f, empiricalExpectation_def, Fintype.card_fin, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_sub,
          mul_inv_cancel_left₀ hn_pos.ne']]
      exact (mul_lt_mul_of_pos_left hω hn_pos).le) (measure_ne_top Pn _)).trans ?_
  set V : ℝ := ∑ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω, (X i ω) ^ 2 ∂Pn
  have hV_eq : V = (n : ℝ) * ∫ p, (f p) ^ 2 ∂P := by
    simp only [V, show ∀ i : Fin n, ∫ ω, (X i ω) ^ 2 ∂Pn = ∫ p, (f p) ^ 2 ∂P from
      fun i ↦ integral_eval_pi P i (fun p ↦ (f p) ^ 2) (hf_m.pow_const 2),
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rcases (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _ : 0 ≤ V).eq_or_lt
      with hV0 | hVp
  · rw [hind.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero hX_mem hV0.symm (by positivity)]
    exact (Real.exp_pos _).le
  · refine ((hind.measureReal_sum_ge_le_exp_bennettRate (b := (1 / 4) * (C_G / C₀)) hX_mem hX_mean
      (fun i _ ↦ ae_of_all _ fun ω ↦ by dsimp [X, f]; linarith [hr_le_b (ω i)])
      (by positivity) hVp (by positivity)).trans (exp_neg_bennettRate_le_exp_neg_bernstein
        (by positivity) hVp (by positivity))).trans (Real.exp_le_exp.mpr ?_)
    have hV_le := hV_eq.le.trans (mul_le_mul_of_nonneg_left hr_sq_le hn_pos.le)
    have hden : 2 * (V + (1 / 4) * (C_G / C₀) * ((n : ℝ) * t) / 3) ≤
        (2 / 3) * (C_G / C₀) * ((n : ℝ) * t) := by
      have : (C_G / (4 * C₀)) * ε_G ≤ (1 / 4) * (C_G / C₀) * t :=
        (show C_G / (4 * C₀) = (1 / 4) * (C_G / C₀) by ring) ▸ mul_le_mul_of_nonneg_left
          (by dsimp [t]; nlinarith [sq_nonneg δ_G]) (by positivity)
      nlinarith
    rw [neg_div, show -(1 / 40 : ℝ) * (n : ℝ) * δ_G ^ 2 / (1 + C_G) =
      -((1 / 40 : ℝ) * (n : ℝ) * δ_G ^ 2 / (1 + C_G)) by ring]
    exact neg_le_neg (((div_le_self (by positivity) (by linarith : 1 ≤ 1 + C_G)).trans
      (by nlinarith : (1 / 40 : ℝ) * (n : ℝ) * δ_G ^ 2 ≤ (3 / 2) * (n : ℝ) * (δ_G ^ 2 + ε_G))
      ).trans ((by dsimp [t]; field_simp [hn_pos.ne', hCG.ne', hC₀.ne'] :
        (3 / 2) * (n : ℝ) * (δ_G ^ 2 + ε_G) =
          ((n : ℝ) * t) ^ 2 / ((2 / 3) * (C_G / C₀) * ((n : ℝ) * t))) ▸
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden))
/-- Measurable Stage-1 good event and complement tail bound for misspecified conditional MLE
squared Hellinger convergence. -/
theorem mle_misspecified_good_subset {n : ℕ} (hn : 0 < n) {g₀ gDagger : 𝒳 → 𝒵 → ℝ}
    {𝒢 : Set (𝒳 → 𝒵 → ℝ)} {C₀ C_G δ_G ε_G : ℝ} (hg₀ : IsCondDensity μX g₀) (hC₀ : 0 < C₀)
    (hg₀_lb : ∀ x z, C₀ ≤ g₀ x z) (hg₀_ub : ∀ x z, g₀ x z ≤ C_G)
    (h𝒢 : ∀ g ∈ 𝒢, IsCondDensity μX g ∧ ∀ x z, g x z ≤ C_G)
    (hgD_mem : gDagger ∈ 𝒢) (hgD_lb : ∀ x z, C₀ ≤ gDagger x z)
    (hεG : 0 ≤ ε_G) (hkl : condKLDiv μX PZ g₀ gDagger ≤ ENNReal.ofReal ε_G)
    (hsep : HasCountablePointwiseDense (Function.uncurry '' 𝒢))
    (hcrit : IsCriticalRadius (jointXZMeasure μX PZ g₀) n (Function.uncurry '' 𝒢) δ_G)
    (hnδ : 2 * Real.log (2 + C_G / δ_G) ≤ (n : ℝ) * δ_G ^ 2) :
    ∃ M_good : Set (Fin n → 𝒳 × 𝒵), MeasurableSet M_good ∧
      (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).real M_goodᶜ ≤
        3 * Real.exp (-(1 / 40 : ℝ) * (n : ℝ) * δ_G ^ 2 / (1 + C_G)) ∧
      M_good ⊆ { ω | ∀ gHat, IsConditionalMLE ω 𝒢 gHat →
        condSqHellinger μX PZ g₀ gHat ≤
          ((1024 * C_G / C₀) ^ 2 + (1088 * C_G + 1024) / C₀ + 16) * (δ_G ^ 2 + ε_G) } := by
  have hgD := (h𝒢 gDagger hgD_mem).1; have hgD_ub := (h𝒢 gDagger hgD_mem).2
  have hCG := pos_of_isCondDensity_le PZ hg₀ hg₀_ub
  have := isProbabilityMeasure_jointXZMeasure μX PZ hg₀; let P := jointXZMeasure μX PZ g₀
  let r : 𝒳 × 𝒵 → ℝ := fun p ↦
    (1 / 4) * Real.log (g₀ p.1 p.2 / gDagger p.1 p.2) - mleMixLoss g₀ p (gDagger p.1 p.2)
  have hmix_int : ∀ g ∈ 𝒢, Integrable (fun p : 𝒳 × 𝒵 ↦ mleMixLoss g₀ p (g p.1 p.2)) P := fun g hg ↦
    integrable_of_abs_le (((((measurable_const.max (h𝒢 g hg).1.measurable).add hg₀.measurable).div
      (hg₀.measurable.const_mul 2)).log).const_mul _) (C := C_G / (2 * C₀)) fun p ↦ by
        have h1 := mleMixLoss_lipschitz hC₀ (hg₀_lb p.1 p.2) (g p.1 p.2) (g₀ p.1 p.2)
        rw [mleMixLoss_self (hC₀.trans_le (hg₀_lb p.1 p.2)), sub_zero] at h1
        exact h1.trans ((mul_le_mul_of_nonneg_left (abs_sub_le_of_nonneg_le
          ((h𝒢 g hg).1.nonneg p.1 p.2) (hg₀.nonneg p.1 p.2) ((h𝒢 g hg).2 p.1 p.2) (hg₀_ub p.1 p.2))
          (by positivity)).trans_eq (by ring))
  have hlog_int := integrable_log_div_jointXZ μX PZ hg₀ hgD hC₀ hg₀_lb hg₀_ub hgD_lb hgD_ub
  have hkl_real := integral_toReal_klDiv_le_of_condKLDiv_le μX PZ hg₀ hgD hC₀ hg₀_lb hg₀_ub
    hgD_lb hgD_ub hεG hkl
  have hhell_gD : condSqHellinger μX PZ g₀ gDagger ≤ ε_G := le_trans (by
    rw [condSqHellinger_def]
    refine integral_mono (integrable_sqHellingerIntegral_cond μX PZ hgD hg₀)
      (integrable_condKLDiv_z μX PZ hg₀ hgD hC₀ hg₀_lb hg₀_ub hgD_lb hgD_ub) fun z ↦ by
        rw [InformationTheory.sqHellingerIntegral_comm]
        exact InformationTheory.sqHellingerIntegral_le_toReal_klDiv (meas_x hg₀ z) (meas_x hgD z)
          (hg₀.nonneg · z) (hgD.nonneg · z) (hg₀.integral_eq_one z) (hgD.integral_eq_one z)
          (InformationTheory.klDiv_withDensity_ne_top_of_bounds (meas_x hg₀ z) (meas_x hgD z) hC₀
            (fun x ↦ ⟨hg₀_lb x z, hg₀_ub x z⟩) (fun x ↦ ⟨hgD_lb x z, hgD_ub x z⟩)
            (hg₀.integral_eq_one z))) hkl_real
  have hint_r_add : (∫ p, r p ∂P) + ∫ p, mleMixLoss g₀ p (gDagger p.1 p.2) ∂P ≤ (1 / 4) * ε_G := by
    have hr_int : Integrable r P := (hlog_int.const_mul _).sub (hmix_int gDagger hgD_mem)
    rw [← integral_add hr_int (hmix_int gDagger hgD_mem), show (fun p ↦ r p + mleMixLoss g₀ p
        (gDagger p.1 p.2)) = fun p ↦ (1 / 4) * Real.log (g₀ p.1 p.2 / gDagger p.1 p.2) by
        ext p; dsimp [r]; ring, integral_const_mul, ← show ∫ z, (InformationTheory.klDiv
          (μX.withDensity (fun x ↦ ENNReal.ofReal (g₀ x z)))
          (μX.withDensity (fun x ↦ ENNReal.ofReal (gDagger x z)))).toReal ∂PZ =
        ∫ p, Real.log (g₀ p.1 p.2 / gDagger p.1 p.2) ∂P by
        rw [integral_jointXZMeasure μX PZ hg₀ hlog_int]
        exact integral_congr_ae (ae_of_all PZ fun z ↦ toReal_klDiv_withDensity_eq (meas_x hg₀ z)
          (meas_x hgD z) hC₀ (fun x ↦ ⟨hg₀_lb x z, hg₀_ub x z⟩) (fun x ↦ ⟨hgD_lb x z, hgD_ub x z⟩)
          (hg₀.integral_eq_one z) (hgD.integral_eq_one z))]; linarith
  let E₁ : Set (Fin n → 𝒳 × 𝒵) := { ω | ∀ f ∈ Function.uncurry '' 𝒢,
    |empiricalExpectation ω (fun p ↦ mleMixLoss g₀ p (f p) -
        mleMixLoss g₀ p (Function.uncurry gDagger p)) -
      ∫ p, (mleMixLoss g₀ p (f p) -
        mleMixLoss g₀ p (Function.uncurry gDagger p)) ∂(jointXZMeasure μX PZ g₀)| ≤
      32 * (1 / (2 * C₀)) *
        (δ_G * l2Norm (jointXZMeasure μX PZ g₀) (f - Function.uncurry gDagger) + δ_G ^ 2) }
  have hE1_m : MeasurableSet E₁ :=
    measurableSet_mleMixLoss_good μX PZ hg₀ hC₀ hg₀_lb h𝒢 hgD_mem hsep
  have hr_meas : Measurable r := ((hg₀.measurable.div hgD.measurable).log.const_mul _).sub
    (((((measurable_const.max hgD.measurable).add hg₀.measurable).div
      (hg₀.measurable.const_mul 2)).log).const_mul _)
  let E₂ : Set (Fin n → 𝒳 × 𝒵) :=
    { ω | empiricalExpectation ω r - ∫ p, r p ∂P ≤ (C_G / C₀) * (δ_G ^ 2 + ε_G) }
  have hE2_m : MeasurableSet E₂ := measurableSet_le
    ((measurable_empiricalExpectation hr_meas).sub measurable_const) measurable_const
  have hE1_c : (Measure.pi fun _ : Fin n ↦ P).real E₁ᶜ ≤
      2 * Real.exp (-(1 / 40 : ℝ) * (n : ℝ) * δ_G ^ 2 / (1 + C_G)) := by
    rw [probReal_compl_eq_one_sub hE1_m]
    linarith [mleMixLoss_localized_prob μX PZ hn hg₀ hC₀ hCG hg₀_lb h𝒢 hgD_mem hsep hcrit hnδ]
  have hE2_c : (Measure.pi fun _ : Fin n ↦ P).real E₂ᶜ ≤
      Real.exp (-(1 / 40 : ℝ) * (n : ℝ) * δ_G ^ 2 / (1 + C_G)) := by
    rw [show E₂ᶜ = { ω | (C_G / C₀) * (δ_G ^ 2 + ε_G) < empiricalExpectation ω r - ∫ p, r p ∂P } by
      ext; simp only [E₂, mem_compl_iff, mem_ofPred_eq, not_le]]
    exact bernstein_mle_remainder_tail μX PZ hn hg₀ hgD hC₀ hg₀_lb hg₀_ub hgD_lb hgD_ub hεG hkl
      hcrit.1
  refine ⟨E₁ ∩ E₂, hE1_m.inter hE2_m, ?_, ?_⟩
  · rw [compl_inter]
    exact (measureReal_union_le _ _).trans (by linarith)
  · intro ω ⟨hω1, hω2⟩ gHat hmle
    have hgHat := (h𝒢 gHat hmle.1).1; have hgHat_ub := (h𝒢 gHat hmle.1).2
    have hgHat_pos := hmle.pos_of_exists_pos ⟨gDagger, hgD_mem, fun i ↦ hC₀.trans_le (hgD_lb _ _)⟩
    let Δℓ : 𝒳 × 𝒵 → ℝ := fun p ↦ mleMixLoss g₀ p (gHat p.1 p.2) - mleMixLoss g₀ p (gDagger p.1 p.2)
    have hemp_le : empiricalExpectation ω Δℓ ≤ empiricalExpectation ω r := by
      have h1 := (emp_mleMixLoss_le_quarter_sub hn ω (fun x z ↦ hC₀.trans_le (hg₀_lb x z))
        hgHat_pos).trans (mul_le_mul_of_nonneg_left (sub_le_sub_right
          (hmle.empiricalExpectation_neg_log_le hgD_mem (fun i ↦ hC₀.trans_le (hgD_lb _ _))) _)
          (by norm_num))
      have h2 : ∑ i : Fin n,
          ((1 / 4 : ℝ) * Real.log (g₀ (ω i).1 (ω i).2 / gDagger (ω i).1 (ω i).2)) =
          (1 / 4) * (∑ i : Fin n, -Real.log (gDagger (ω i).1 (ω i).2) -
            ∑ i : Fin n, -Real.log (g₀ (ω i).1 (ω i).2)) := by
        rw [← Finset.mul_sum, ← Finset.sum_sub_distrib]; congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.log_div (hC₀.trans_le (hg₀_lb _ _)).ne' (hC₀.trans_le (hgD_lb _ _)).ne']; ring
      simp only [r, Δℓ, empiricalExpectation_def, Fintype.card_fin,
        Finset.sum_sub_distrib, mul_sub] at h1 ⊢
      rw [h2, mul_left_comm ((n : ℝ)⁻¹) (1 / 4 : ℝ), mul_sub, mul_sub]; linarith
    set x := Real.sqrt (condSqHellinger μX PZ g₀ gHat)
    have hx_sq : x ^ 2 = condSqHellinger μX PZ g₀ gHat := Real.sq_sqrt (condSqHellinger_nonneg ..)
    have hl2_tri : l2Norm P (Function.uncurry gHat - Function.uncurry gDagger) ≤
        2 * C_G * x + 2 * C_G * Real.sqrt ε_G := by
      have hmem : ∀ g ∈ 𝒢, MemLp (fun p : 𝒳 × 𝒵 ↦ g p.1 p.2 - g₀ p.1 p.2) 2 P := fun g hg ↦
        memLp_two_of_abs_le ((h𝒢 g hg).1.measurable.sub hg₀.measurable) fun p ↦
          abs_sub_le_of_nonneg_le ((h𝒢 g hg).1.nonneg p.1 p.2) (hg₀.nonneg p.1 p.2)
            ((h𝒢 g hg).2 p.1 p.2) (hg₀_ub p.1 p.2)
      rw [show Function.uncurry gHat - Function.uncurry gDagger =
        (fun p ↦ gHat p.1 p.2 - g₀ p.1 p.2) - (fun p ↦ gDagger p.1 p.2 - g₀ p.1 p.2) by
          ext p; dsimp only [Pi.sub_apply, Function.uncurry]; ring]
      exact (l2Norm_sub_le (hmem gHat hmle.1) (hmem gDagger hgD_mem)).trans (add_le_add
        (l2Norm_sub_le_sqrt_hellinger μX PZ hg₀ hgHat hg₀_ub hgHat_ub)
        ((l2Norm_sub_le_sqrt_hellinger μX PZ hg₀ hgD hg₀_ub hgD_ub).trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hhell_gD) (by positivity))))
    have h1 := (neg_le_abs _).trans (hω1 (Function.uncurry gHat) (mem_image_of_mem _ hmle.1))
    change -(empiricalExpectation ω Δℓ - ∫ p, Δℓ p ∂P) ≤ _ at h1
    rw [show 32 * (1 / (2 * C₀)) = 16 / C₀ by ring, show ∫ p, Δℓ p ∂P =
      ∫ p, mleMixLoss g₀ p (gHat p.1 p.2) ∂P - ∫ p, mleMixLoss g₀ p (gDagger p.1 p.2) ∂P from
      integral_sub (hmix_int gHat hmle.1) (hmix_int gDagger hgD_mem)] at h1
    have hlip := mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left hl2_tri
      hcrit.1.le) (δ_G ^ 2)) (show 0 ≤ 16 / C₀ by positivity)
    change empiricalExpectation ω r - ∫ p, r p ∂P ≤ (C_G / C₀) * (δ_G ^ 2 + ε_G) at hω2
    have hsc := hx_sq.symm ▸ condSqHellinger_le_mul_integral_mleMixLoss μX PZ hg₀ hgHat
      (fun x z ↦ hC₀.trans_le (hg₀_lb x z))
    have ham : 512 * (C_G / C₀) * (2 * δ_G * Real.sqrt ε_G) ≤
        512 * (C_G / C₀) * (δ_G ^ 2 + ε_G) :=
      mul_le_mul_of_nonneg_left (by
        have := sq_nonneg (δ_G - Real.sqrt ε_G); rw [sub_sq, Real.sq_sqrt hεG] at this; linarith)
        (by positivity)
    have hq := quad_rate_bound (show x ^ 2 ≤ (1024 * C_G / C₀) * δ_G * x + (544 * (C_G / C₀) *
        (δ_G ^ 2 + ε_G) + (512 / C₀) * δ_G ^ 2 + 8 * ε_G) by
      linarith [show 32 * ((C_G / C₀) * (δ_G ^ 2 + ε_G) + (1 / 4) * ε_G + (16 / C₀) * (δ_G *
          (2 * C_G * x + 2 * C_G * Real.sqrt ε_G) + δ_G ^ 2)) = (1024 * C_G / C₀) * δ_G * x +
          512 * (C_G / C₀) * (2 * δ_G * Real.sqrt ε_G) + 32 * (C_G / C₀) * (δ_G ^ 2 + ε_G) +
          (512 / C₀) * δ_G ^ 2 + 8 * ε_G by ring])
    rw [← hx_sq]; linarith [show ((1024 * C_G / C₀) * δ_G) ^ 2 + 2 * (544 * (C_G / C₀) *
        (δ_G ^ 2 + ε_G) + (512 / C₀) * δ_G ^ 2 + 8 * ε_G) + ((1024 * C_G / C₀) ^ 2 * ε_G +
        (1024 / C₀) * ε_G + 16 * δ_G ^ 2) =
        ((1024 * C_G / C₀) ^ 2 + (1088 * C_G + 1024) / C₀ + 16) * (δ_G ^ 2 + ε_G) by ring,
      show 0 ≤ (1024 * C_G / C₀) ^ 2 * ε_G + (1024 / C₀) * ε_G + 16 * δ_G ^ 2 by positivity]

/-- Misspecified conditional MLE Hellinger convergence rate with explicit lower bound
`C₀ ≤ gDagger` and KL misspecification `condKLDiv μX PZ g₀ gDagger ≤ ENNReal.ofReal ε_G`. -/
theorem mle_hellinger_convergence_misspecified {n : ℕ} (hn : 0 < n) {g₀ gDagger : 𝒳 → 𝒵 → ℝ}
    {𝒢 : Set (𝒳 → 𝒵 → ℝ)} {C₀ C_G δ_G ε_G : ℝ} (hg₀ : IsCondDensity μX g₀) (hC₀ : 0 < C₀)
    (hg₀_lb : ∀ x z, C₀ ≤ g₀ x z) (hg₀_ub : ∀ x z, g₀ x z ≤ C_G)
    (h𝒢 : ∀ g ∈ 𝒢, IsCondDensity μX g ∧ ∀ x z, g x z ≤ C_G)
    (hgD_mem : gDagger ∈ 𝒢) (hgD_lb : ∀ x z, C₀ ≤ gDagger x z)
    (hεG : 0 ≤ ε_G) (hkl : condKLDiv μX PZ g₀ gDagger ≤ ENNReal.ofReal ε_G)
    (hsep : HasCountablePointwiseDense (Function.uncurry '' 𝒢))
    (hcrit : IsCriticalRadius (jointXZMeasure μX PZ g₀) n (Function.uncurry '' 𝒢) δ_G)
    (hnδ : 2 * Real.log (2 + C_G / δ_G) ≤ (n : ℝ) * δ_G ^ 2) :
    1 - 3 * Real.exp (-(1 / 40 : ℝ) * (n : ℝ) * δ_G ^ 2 / (1 + C_G)) ≤
      (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).real
        { ω | ∀ gHat, IsConditionalMLE ω 𝒢 gHat →
          condSqHellinger μX PZ g₀ gHat ≤
            ((1024 * C_G / C₀) ^ 2 + (1088 * C_G + 1024) / C₀ + 16) * (δ_G ^ 2 + ε_G) } := by
  have := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  obtain ⟨M_good, hMm, hMc, hsub⟩ := mle_misspecified_good_subset μX PZ hn hg₀ hC₀ hg₀_lb hg₀_ub
    h𝒢 hgD_mem hgD_lb hεG hkl hsep hcrit hnδ
  have hM : 1 - 3 * Real.exp (-(1 / 40 : ℝ) * (n : ℝ) * δ_G ^ 2 / (1 + C_G)) ≤
      (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).real M_good := by
    rw [probReal_compl_eq_one_sub hMm] at hMc; linarith
  exact hM.trans (measureReal_mono hsub)

/-- Complement tail bound for misspecified conditional MLE Hellinger convergence. -/
theorem mle_hellinger_convergence_misspecified_compl_le {n : ℕ} (hn : 0 < n)
    {g₀ gDagger : 𝒳 → 𝒵 → ℝ} {𝒢 : Set (𝒳 → 𝒵 → ℝ)} {C₀ C_G δ_G ε_G : ℝ}
    (hg₀ : IsCondDensity μX g₀) (hC₀ : 0 < C₀) (hg₀_lb : ∀ x z, C₀ ≤ g₀ x z)
    (hg₀_ub : ∀ x z, g₀ x z ≤ C_G) (h𝒢 : ∀ g ∈ 𝒢, IsCondDensity μX g ∧ ∀ x z, g x z ≤ C_G)
    (hgD_mem : gDagger ∈ 𝒢) (hgD_lb : ∀ x z, C₀ ≤ gDagger x z)
    (hεG : 0 ≤ ε_G) (hkl : condKLDiv μX PZ g₀ gDagger ≤ ENNReal.ofReal ε_G)
    (hsep : HasCountablePointwiseDense (Function.uncurry '' 𝒢))
    (hcrit : IsCriticalRadius (jointXZMeasure μX PZ g₀) n (Function.uncurry '' 𝒢) δ_G)
    (hnδ : 2 * Real.log (2 + C_G / δ_G) ≤ (n : ℝ) * δ_G ^ 2) :
    (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).real
        { ω | ∀ gHat, IsConditionalMLE ω 𝒢 gHat →
          condSqHellinger μX PZ g₀ gHat ≤
            ((1024 * C_G / C₀) ^ 2 + (1088 * C_G + 1024) / C₀ + 16) * (δ_G ^ 2 + ε_G) }ᶜ ≤
      3 * Real.exp (-(1 / 40 : ℝ) * (n : ℝ) * δ_G ^ 2 / (1 + C_G)) := by
  have := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  obtain ⟨M_good, _, hMc, hsub⟩ := mle_misspecified_good_subset μX PZ hn hg₀ hC₀ hg₀_lb hg₀_ub
    h𝒢 hgD_mem hgD_lb hεG hkl hsep hcrit hnδ
  exact (measureReal_mono (compl_subset_compl.mpr hsub)).trans hMc
/-- Deterministic $L^1(P_Z)$ operator error bound from conditional squared Hellinger risk. -/
theorem mle_operator_l1_error_of_hellinger {g₀ gHat : 𝒳 → 𝒵 → ℝ} {C₀ C_G : ℝ}
    (hg₀ : IsCondDensity μX g₀) (hgHat : IsCondDensity μX gHat) (hC₀ : 0 < C₀)
    (hg₀_lb : ∀ x z, C₀ ≤ g₀ x z) (hgHat_ub : ∀ x z, gHat x z ≤ C_G)
    {h' : 𝒳 → ℝ} (hh' : Measurable h') (hh'_mem : MemLp h' 2 (marginalXMeasure μX PZ g₀)) :
    ∫ z, |condExpFn μX gHat h' z - condExpFn μX g₀ h' z| ∂PZ ≤
      (Real.sqrt (C_G / C₀) + 1) * l2Norm (marginalXMeasure μX PZ g₀) h' *
        Real.sqrt (condSqHellinger μX PZ g₀ gHat) := by
  have hCG := pos_of_isCondDensity_le PZ hgHat hgHat_ub
  have := isProbabilityMeasure_marginalXMeasure μX PZ hg₀
  have hprod_joint : Integrable (fun p : 𝒳 × 𝒵 ↦ (h' p.1) ^ 2) (jointXZMeasure μX PZ g₀) :=
    (integrable_map_measure (hh'.pow_const 2).aestronglyMeasurable measurable_fst.aemeasurable).mp
      (by simpa [marginalXMeasure_def, Real.norm_eq_abs, sq_abs] using hh'_mem.integrable_sq)
  rw [show ∫ z, |condExpFn μX gHat h' z - condExpFn μX g₀ h' z| ∂PZ =
      ∫ z, |∫ x, (gHat x z - g₀ x z) * h' x ∂μX| ∂PZ from integral_congr_ae
    ((memLp_two_and_integral_sq_condExpFn_le μX PZ hg₀ hh'_mem hh').1.mono fun z hfz ↦ by
      simp only [condExpFn_apply]
      rw [← integral_sub (integrable_condDensity_mul_of_lb hg₀ hgHat hC₀ hCG hg₀_lb hgHat_ub hh'
        hfz) hfz]; congr 1; exact integral_congr_ae (ae_of_all μX fun _ ↦ by ring))]
  have hbr := InformationTheory.integral_abs_integral_sub_mul_le_of_integrable_prod hgHat.measurable
    hg₀.measurable hh' hC₀ hCG hg₀_lb (fun x z ↦ ⟨hgHat.nonneg x z, hgHat_ub x z⟩)
    hgHat.integral_eq_one hg₀.integral_eq_one
    ((integrable_mul_prod_of_jointXZ μX PZ hg₀ hprod_joint).congr
      (ae_of_all _ fun _ ↦ mul_comm _ _))
  rwa [show ∫ z, ∫ x, (h' x) ^ 2 * g₀ x z ∂μX ∂PZ = ∫ x, (h' x) ^ 2 ∂(marginalXMeasure μX PZ g₀) by
      rw [show (fun z ↦ ∫ x, (h' x) ^ 2 * g₀ x z ∂μX) = fun z ↦ ∫ x, g₀ x z * (h' x) ^ 2 ∂μX by
          ext z; exact integral_congr_ae (ae_of_all μX fun _ ↦ mul_comm _ _),
        ← integral_jointXZMeasure μX PZ hg₀ hprod_joint, marginalXMeasure_def,
        integral_map measurable_fst.aemeasurable (hh'.pow_const 2).aestronglyMeasurable],
    ← l2Norm_def, ← condSqHellinger_def] at hbr
/-- Deterministic $L^2(P_Z)$ operator error bound from $L^1(P_Z)$ error for bounded `|h' x| ≤ M`. -/
theorem mle_operator_l2_error_of_l1 {g₀ gHat : 𝒳 → 𝒵 → ℝ} {M : ℝ}
    (hg₀ : IsCondDensity μX g₀) (hgHat : IsCondDensity μX gHat)
    {h' : 𝒳 → ℝ} (hh' : Measurable h') (hh'_bdd : ∀ x, |h' x| ≤ M) :
    l2Norm PZ (fun z ↦ condExpFn μX gHat h' z - condExpFn μX g₀ h' z) ≤
      Real.sqrt (2 * M) *
        Real.sqrt (∫ z, |condExpFn μX gHat h' z - condExpFn μX g₀ h' z| ∂PZ) := by
  obtain ⟨⟨x₀⟩, _⟩ := nonempty_of_isCondDensity PZ hg₀
  have hM : 0 ≤ M := (abs_nonneg _).trans (hh'_bdd x₀)
  have hd_m := (measurable_condExpFn μX hgHat hh').sub (measurable_condExpFn μX hg₀ hh')
  have hd_bdd := abs_condExpFn_sub_le μX hg₀ hgHat hh' hh'_bdd
  rw [l2Norm_def, ← Real.sqrt_mul (by positivity), ← integral_const_mul]
  exact Real.sqrt_le_sqrt (integral_mono
    (integrable_of_abs_le (hd_m.pow_const 2) fun z ↦ abs_sq_le_of_abs_le (hd_bdd z))
    ((integrable_of_abs_le (continuous_abs.measurable.comp hd_m) (C := 2 * M) fun z ↦ by
      dsimp only [Function.comp_apply, Pi.sub_apply]; rw [abs_abs]; exact hd_bdd z).const_mul _)
    fun z ↦ by rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right (hd_bdd z) (abs_nonneg _))
/-- Deterministic $L^2(P_Z)$ operator error bound under an $L^4$--$L^2$ moment equivalence
condition `∫ (h')^4 ∂PX ≤ C24^4 * (l2Norm PX h')^4`. -/
theorem mle_operator_l2_error_of_l4_moment {g₀ gHat : 𝒳 → 𝒵 → ℝ} {C₀ C_G C24 : ℝ}
    (hg₀ : IsCondDensity μX g₀) (hgHat : IsCondDensity μX gHat) (hC₀ : 0 < C₀)
    (hg₀_lb : ∀ x z, C₀ ≤ g₀ x z) (hgHat_ub : ∀ x z, gHat x z ≤ C_G) {h' : 𝒳 → ℝ}
    (hh' : Measurable h') (hh'_mem4 : MemLp h' 4 (marginalXMeasure μX PZ g₀)) (hC24 : 0 ≤ C24)
    (hmom : ∫ x, (h' x) ^ 4 ∂(marginalXMeasure μX PZ g₀) ≤
      C24 ^ 4 * (l2Norm (marginalXMeasure μX PZ g₀) h') ^ 4) :
    l2Norm PZ (fun z ↦ condExpFn μX gHat h' z - condExpFn μX g₀ h' z) ≤
      Real.sqrt ((C_G / C₀ + 1) * (Real.sqrt (C_G / C₀) + 1)) * C24 *
        l2Norm (marginalXMeasure μX PZ g₀) h' *
        (condSqHellinger μX PZ g₀ gHat) ^ (1 / 4 : ℝ) := by
  have hCG := pos_of_isCondDensity_le PZ hgHat hgHat_ub
  have := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  have := isProbabilityMeasure_marginalXMeasure μX PZ hg₀
  let P := jointXZMeasure μX PZ g₀; let PX := marginalXMeasure μX PZ g₀
  let φ : 𝒳 × 𝒵 → ℝ := fun p ↦ gHat p.1 p.2 / g₀ p.1 p.2 - 1
  let d : 𝒵 → ℝ := fun z ↦ condExpFn μX gHat h' z - condExpFn μX g₀ h' z
  have hφ_m : Measurable φ := (hgHat.measurable.div hg₀.measurable).sub measurable_const
  have hφ_bdd : ∀ p, |φ p| ≤ C_G / C₀ + 1 := fun p ↦ abs_le.mpr
    ⟨by linarith [div_nonneg (hgHat.nonneg p.1 p.2) (hC₀.le.trans (hg₀_lb p.1 p.2)),
          div_pos hCG hC₀],
     by linarith [div_le_div₀ hCG.le (hgHat_ub p.1 p.2) hC₀ (hg₀_lb p.1 p.2)]⟩
  have hh4_int : Integrable (fun x ↦ (h' x) ^ 4) (P.map Prod.fst) := by
    rw [← marginalXMeasure_def μX PZ g₀]
    exact (hh'_mem4.integrable_norm_rpow (by norm_num) (by norm_num)).congr
      (ae_of_all PX fun x ↦ by
        dsimp only; rw [show (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          Real.norm_eq_abs, show |h' x| ^ 4 = (|h' x| ^ 2) ^ 2 by ring, sq_abs]; ring)
  have hh2_mem : MemLp (fun p : 𝒳 × 𝒵 ↦ (h' p.1) ^ 2) 2 P :=
    (memLp_two_iff_integrable_sq ((hh'.comp measurable_fst).pow_const 2).aestronglyMeasurable).mpr
      (((integrable_map_measure (hh'.pow_const 4).aestronglyMeasurable
        measurable_fst.aemeasurable).mp hh4_int).congr
        (ae_of_all P fun _ ↦ by dsimp only [Function.comp_apply]; ring))
  have hφ2_mem : MemLp (fun p : 𝒳 × 𝒵 ↦ (φ p) ^ 2) 2 P :=
    memLp_two_of_abs_le (hφ_m.pow_const 2) fun p ↦ abs_sq_le_of_abs_le (hφ_bdd p)
  have hprod_int : Integrable (fun p : 𝒳 × 𝒵 ↦ (φ p) ^ 2 * (h' p.1) ^ 2) P :=
    hφ2_mem.integrable_mul hh2_mem
  have hae_cs : ∀ᵐ z ∂PZ, (d z) ^ 2 ≤ ∫ x, g₀ x z * ((φ (x, z)) ^ 2 * (h' x) ^ 2) ∂μX := by
    filter_upwards [(memLp_two_and_integral_sq_condExpFn_le μX PZ hg₀
      (hh'_mem4.mono_exponent (by norm_num)) hh').1,
      (integrable_mul_prod_of_jointXZ μX PZ hg₀ hprod_int).prod_left_ae] with z hfz hsqz
    have hu : MemLp (fun x ↦ Real.sqrt (g₀ x z)) 2 μX :=
      (memLp_two_iff_integrable_sq (meas_x hg₀ z).sqrt.aestronglyMeasurable).mpr
        ((hg₀.integrable z).congr (ae_of_all μX fun x ↦ (Real.sq_sqrt (hg₀.nonneg x z)).symm))
    have hv : MemLp (fun x ↦ Real.sqrt (g₀ x z) * |φ (x, z) * h' x|) 2 μX :=
      (memLp_two_iff_integrable_sq ((meas_x hg₀ z).sqrt.mul (continuous_abs.measurable.comp
        ((hφ_m.comp measurable_prodMk_right).mul hh'))).aestronglyMeasurable).mpr
        (hsqz.congr (ae_of_all μX fun x ↦ by
          dsimp only [Pi.mul_apply, Function.comp_apply, Function.uncurry]
          rw [mul_pow, Real.sq_sqrt (hg₀.nonneg x z), sq_abs, mul_pow]))
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hu hv
    rw [(integral_congr_ae (ae_of_all μX fun x ↦ Real.sq_sqrt (hg₀.nonneg x z))).trans
        (hg₀.integral_eq_one z), one_mul, show ∫ x, (Real.sqrt (g₀ x z) * |φ (x, z) * h' x|) ^ 2
        ∂μX = ∫ x, g₀ x z * ((φ (x, z)) ^ 2 * (h' x) ^ 2) ∂μX from integral_congr_ae
          (ae_of_all μX fun x ↦ by
            dsimp only; rw [mul_pow, Real.sq_sqrt (hg₀.nonneg x z), sq_abs, mul_pow])] at hcs
    rw [← sq_abs]; refine (pow_le_pow_left₀ (abs_nonneg _) ?_ 2).trans hcs
    rw [show d z = ∫ x, g₀ x z * (φ (x, z) * h' x) ∂μX by
      simp only [d, condExpFn_apply]
      rw [← integral_sub (integrable_condDensity_mul_of_lb hg₀ hgHat hC₀ hCG hg₀_lb hgHat_ub hh'
        hfz) hfz]; exact integral_congr_ae (ae_of_all μX fun x ↦ by
          have := (hC₀.trans_le (hg₀_lb x z)).ne'; dsimp only [φ]; field_simp [this])]
    exact abs_integral_le_integral_abs.trans_eq (integral_congr_ae (ae_of_all μX fun x ↦ by
      dsimp only; rw [abs_mul, abs_of_nonneg (hg₀.nonneg x z), ← mul_assoc,
        Real.mul_self_sqrt (hg₀.nonneg x z)]))
  have hz_int := integrable_prod_right_of_jointXZ μX PZ hg₀ hprod_int
  have hl2_sq_le : (l2Norm PZ d) ^ 2 ≤ ∫ p, (φ p) ^ 2 * (h' p.1) ^ 2 ∂P := by
    rw [l2Norm_sq, integral_jointXZMeasure μX PZ hg₀ hprod_int]
    exact integral_mono_ae (hz_int.mono' (((measurable_condExpFn μX hgHat hh').sub
      (measurable_condExpFn μX hg₀ hh')).pow_const 2).aestronglyMeasurable
      (hae_cs.mono fun _ hz ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hz)) hz_int hae_cs
  set K := (C_G / C₀ + 1) * (Real.sqrt (C_G / C₀) + 1)
  have hφ4_le : ∫ p, (φ p) ^ 4 ∂P ≤ K ^ 2 * condSqHellinger μX PZ g₀ gHat := by
    have hφ4_int : Integrable (fun p ↦ (φ p) ^ 4) P :=
      integrable_of_abs_le (hφ_m.pow_const 4) (C := (C_G / C₀ + 1) ^ 4) fun p ↦ by
        rw [abs_of_nonneg (by positivity), show (φ p) ^ 4 = |φ p| ^ 4 by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
        exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bdd p) 4
    rw [integral_jointXZMeasure μX PZ hg₀ hφ4_int, condSqHellinger_def, ← integral_const_mul]
    refine integral_mono (integrable_prod_right_of_jointXZ μX PZ hg₀ hφ4_int)
      ((integrable_sqHellingerIntegral_cond μX PZ hgHat hg₀).const_mul _) fun z ↦ ?_
    rw [InformationTheory.sqHellingerIntegral_def, ← integral_const_mul]
    have hpt : ∀ x, g₀ x z * (φ (x, z)) ^ 4 ≤
        K ^ 2 * (Real.sqrt (gHat x z) - Real.sqrt (g₀ x z)) ^ 2 := fun x ↦ by
      have h0 := hC₀.trans_le (hg₀_lb x z); have h1 := hgHat.nonneg x z
      have hfac : Real.sqrt (g₀ x z) * (Real.sqrt (gHat x z / g₀ x z) - 1) =
          Real.sqrt (gHat x z) - Real.sqrt (g₀ x z) := by
        rw [mul_sub, mul_one, Real.sqrt_div h1, mul_comm (Real.sqrt _),
          div_mul_cancel₀ _ (Real.sqrt_pos.mpr h0).ne']
      have hdiff : (Real.sqrt (gHat x z / g₀ x z) - 1) * (Real.sqrt (gHat x z / g₀ x z) + 1) =
          φ (x, z) := by dsimp [φ]; nlinarith [Real.sq_sqrt (div_nonneg h1 h0.le)]
      rw [show g₀ x z * (φ (x, z)) ^ 4 = (φ (x, z)) ^ 2 * (Real.sqrt (gHat x z / g₀ x z) + 1) ^ 2
          * (Real.sqrt (gHat x z) - Real.sqrt (g₀ x z)) ^ 2 by
        rw [← hfac, ← hdiff, mul_pow (Real.sqrt (g₀ x z)), Real.sq_sqrt h0.le]; ring,
        show K ^ 2 = (C_G / C₀ + 1) ^ 2 * (Real.sqrt (C_G / C₀) + 1) ^ 2 by dsimp [K]; ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bdd (x, z)) 2)
        (pow_le_pow_left₀ (by positivity) (add_le_add_left (Real.sqrt_le_sqrt
          (div_le_div₀ hCG.le (hgHat_ub x z) hC₀ (hg₀_lb x z))) 1) 2)
        (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    have hhi := (InformationTheory.integrable_sq_sqrt_sub (hgHat.nonneg · z) (hg₀.nonneg · z)
      (hgHat.integrable z) (hg₀.integrable z)).const_mul (K ^ 2)
    exact integral_mono (hhi.mono' ((meas_x hg₀ z).mul
        ((hφ_m.comp measurable_prodMk_right).pow_const 4)).aestronglyMeasurable
      (ae_of_all μX fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hg₀.nonneg x z) (by positivity))]; exact hpt x))
      hhi hpt
  have hcs_P := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hφ2_mem hh2_mem
  rw [show (fun p ↦ ((φ p) ^ 2) ^ 2) = fun p ↦ (φ p) ^ 4 by ext; ring,
    show (fun p : 𝒳 × 𝒵 ↦ ((h' p.1) ^ 2) ^ 2) = fun p ↦ (h' p.1) ^ 4 by ext; ring,
    (integral_map measurable_fst.aemeasurable (hh'.pow_const 4).aestronglyMeasurable).symm,
    ← marginalXMeasure_def μX PZ g₀] at hcs_P
  have hH_nn := condSqHellinger_nonneg μX PZ g₀ gHat; have hK_nn : 0 ≤ K := by positivity
  refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (mul_nonneg (mul_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) hC24) (l2Norm_nonneg _ _)) (Real.rpow_nonneg hH_nn _)) ?_
  exact ((show (l2Norm PZ d) ^ 4 ≤ (∫ p, (φ p) ^ 2 * (h' p.1) ^ 2 ∂P) ^ 2 by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) hl2_sq_le 2)
    ).trans (hcs_P.trans ((mul_le_mul hφ4_le hmom (integral_nonneg fun _ ↦ by positivity)
      (by positivity)).trans_eq (by
        simp only [mul_pow, show Real.sqrt K ^ 4 = K ^ 2 by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hK_nn],
          show ((condSqHellinger μX PZ g₀ gHat) ^ (1 / 4 : ℝ)) ^ 4 = condSqHellinger μX PZ g₀ gHat
            by rw [← Real.rpow_natCast, ← Real.rpow_mul hH_nn]; norm_num]; dsimp only [K]; ring)))
/-- High-probability well-specified conditional MLE $L^1(P_Z)$ operator error bound. -/
theorem mle_operator_error_wellSpecified {n : ℕ} (hn : 0 < n) {g₀ : 𝒳 → 𝒵 → ℝ}
    {𝒢 : Set (𝒳 → 𝒵 → ℝ)} {C₀ C_G δ_G : ℝ} (hg₀_mem : g₀ ∈ 𝒢) (hC₀ : 0 < C₀)
    (hg₀_lb : ∀ x z, C₀ ≤ g₀ x z) (h𝒢 : ∀ g ∈ 𝒢, IsCondDensity μX g ∧ ∀ x z, g x z ≤ C_G)
    (hsep : HasCountablePointwiseDense (Function.uncurry '' 𝒢))
    (hcrit : IsCriticalRadius (jointXZMeasure μX PZ g₀) n (Function.uncurry '' 𝒢) δ_G)
    (hnδ : 2 * Real.log (2 + C_G / δ_G) ≤ (n : ℝ) * δ_G ^ 2) :
    1 - 2 * Real.exp (-(1 / 40 : ℝ) * (n : ℝ) * δ_G ^ 2 / (1 + C_G)) ≤
      (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).real
        { ω | ∀ gHat, IsConditionalMLE ω 𝒢 gHat →
          ∀ h' : 𝒳 → ℝ, Measurable h' → MemLp h' 2 (marginalXMeasure μX PZ g₀) →
            ∫ z, |condExpFn μX gHat h' z - condExpFn μX g₀ h' z| ∂PZ ≤
              (Real.sqrt (C_G / C₀) + 1) * Real.sqrt ((1024 * C_G / C₀) ^ 2 + 1024 / C₀) *
                l2Norm (marginalXMeasure μX PZ g₀) h' * δ_G } := by
  have hg₀ := (h𝒢 g₀ hg₀_mem).1; have := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  exact (mle_hellinger_convergence_wellSpecified μX PZ hn hg₀_mem hC₀ hg₀_lb h𝒢 hsep hcrit
    hnδ).trans (measureReal_mono fun ω hω gHat hmle h' hh' hh'_mem ↦
      (mle_operator_l1_error_of_hellinger μX PZ hg₀ (h𝒢 gHat hmle.1).1 hC₀ hg₀_lb
        (h𝒢 gHat hmle.1).2 hh' hh'_mem).trans ((mul_le_mul_of_nonneg_left
          ((Real.sqrt_le_sqrt (hω gHat hmle)).trans_eq (by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hcrit.1.le]))
          (mul_nonneg (by positivity) (l2Norm_nonneg _ _))).trans_eq (by ring)))
/-- High-probability misspecified conditional MLE $L^1(P_Z)$ and $L^2(P_Z)$ operator bounds. -/
theorem mle_operator_error_misspecified {n : ℕ} (hn : 0 < n) {g₀ gDagger : 𝒳 → 𝒵 → ℝ}
    {𝒢 : Set (𝒳 → 𝒵 → ℝ)} {C₀ C_G δ_G ε_G : ℝ} (hg₀ : IsCondDensity μX g₀) (hC₀ : 0 < C₀)
    (hg₀_lb : ∀ x z, C₀ ≤ g₀ x z) (hg₀_ub : ∀ x z, g₀ x z ≤ C_G)
    (h𝒢 : ∀ g ∈ 𝒢, IsCondDensity μX g ∧ ∀ x z, g x z ≤ C_G)
    (hgD_mem : gDagger ∈ 𝒢) (hgD_lb : ∀ x z, C₀ ≤ gDagger x z)
    (hεG : 0 ≤ ε_G) (hkl : condKLDiv μX PZ g₀ gDagger ≤ ENNReal.ofReal ε_G)
    (hsep : HasCountablePointwiseDense (Function.uncurry '' 𝒢))
    (hcrit : IsCriticalRadius (jointXZMeasure μX PZ g₀) n (Function.uncurry '' 𝒢) δ_G)
    (hnδ : 2 * Real.log (2 + C_G / δ_G) ≤ (n : ℝ) * δ_G ^ 2) :
    let C_mle := (1024 * C_G / C₀) ^ 2 + (1088 * C_G + 1024) / C₀ + 16
    1 - 3 * Real.exp (-(1 / 40 : ℝ) * (n : ℝ) * δ_G ^ 2 / (1 + C_G)) ≤
      (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).real
        { ω | ∀ gHat, IsConditionalMLE ω 𝒢 gHat →
          (∀ h' : 𝒳 → ℝ, Measurable h' → MemLp h' 2 (marginalXMeasure μX PZ g₀) →
            ∫ z, |condExpFn μX gHat h' z - condExpFn μX g₀ h' z| ∂PZ ≤
              (Real.sqrt (C_G / C₀) + 1) * Real.sqrt C_mle *
                l2Norm (marginalXMeasure μX PZ g₀) h' * Real.sqrt (δ_G ^ 2 + ε_G)) ∧
          (∀ (h' : 𝒳 → ℝ) (M : ℝ), Measurable h' → (∀ x, |h' x| ≤ M) →
            l2Norm PZ (fun z ↦ condExpFn μX gHat h' z - condExpFn μX g₀ h' z) ≤
              Real.sqrt (2 * M * ((Real.sqrt (C_G / C₀) + 1) * Real.sqrt C_mle *
                l2Norm (marginalXMeasure μX PZ g₀) h')) * (δ_G ^ 2 + ε_G) ^ (1 / 4 : ℝ)) ∧
          (∀ (h' : 𝒳 → ℝ) (C24 : ℝ), Measurable h' → MemLp h' 4 (marginalXMeasure μX PZ g₀) →
            0 ≤ C24 → ∫ x, (h' x) ^ 4 ∂(marginalXMeasure μX PZ g₀) ≤
              C24 ^ 4 * (l2Norm (marginalXMeasure μX PZ g₀) h') ^ 4 →
            l2Norm PZ (fun z ↦ condExpFn μX gHat h' z - condExpFn μX g₀ h' z) ≤
              Real.sqrt ((C_G / C₀ + 1) * (Real.sqrt (C_G / C₀) + 1)) * C_mle ^ (1 / 4 : ℝ) * C24 *
                l2Norm (marginalXMeasure μX PZ g₀) h' * (δ_G ^ 2 + ε_G) ^ (1 / 4 : ℝ)) } := by
  intro C_mle; have hCG := pos_of_isCondDensity_le PZ hg₀ hg₀_ub
  have := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  have hCm_nn : 0 ≤ C_mle := by dsimp only [C_mle]; positivity
  refine (mle_hellinger_convergence_misspecified μX PZ hn hg₀ hC₀ hg₀_lb hg₀_ub h𝒢 hgD_mem hgD_lb
    hεG hkl hsep hcrit hnδ).trans (measureReal_mono fun ω hω gHat hmle ↦ ?_)
  have hH := hω gHat hmle
  have hL1 : ∀ h' : 𝒳 → ℝ, Measurable h' → MemLp h' 2 (marginalXMeasure μX PZ g₀) →
      ∫ z, |condExpFn μX gHat h' z - condExpFn μX g₀ h' z| ∂PZ ≤
        (Real.sqrt (C_G / C₀) + 1) * Real.sqrt C_mle *
          l2Norm (marginalXMeasure μX PZ g₀) h' * Real.sqrt (δ_G ^ 2 + ε_G) :=
    fun h' hh' hh'_mem ↦ (mle_operator_l1_error_of_hellinger μX PZ hg₀ (h𝒢 gHat hmle.1).1 hC₀
      hg₀_lb (h𝒢 gHat hmle.1).2 hh' hh'_mem).trans ((mul_le_mul_of_nonneg_left
        ((Real.sqrt_le_sqrt hH).trans_eq (Real.sqrt_mul hCm_nn _))
        (mul_nonneg (by positivity) (l2Norm_nonneg _ _))).trans_eq (by ring))
  refine ⟨hL1, fun h' M hh' hh'_bdd ↦ ?_, fun h' C24 hh' hh'_mem4 hC24 hmom ↦
    (mle_operator_l2_error_of_l4_moment μX PZ hg₀ (h𝒢 gHat hmle.1).1 hC₀ hg₀_lb
      (h𝒢 gHat hmle.1).2 hh' hh'_mem4 hC24 hmom).trans ((mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow (condSqHellinger_nonneg μX PZ g₀ gHat) hH (by norm_num)).trans_eq
          (Real.mul_rpow hCm_nn (by positivity))) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
            hC24) (l2Norm_nonneg _ _))).trans_eq (by ring))⟩
  obtain ⟨⟨x₀⟩, _⟩ := nonempty_of_isCondDensity PZ hg₀
  have hM : 0 ≤ M := (abs_nonneg _).trans (hh'_bdd x₀)
  exact ((mle_operator_l2_error_of_l1 μX PZ hg₀ (h𝒢 gHat hmle.1).1 hh' hh'_bdd).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hL1 h' hh'
      (memLp_two_marginalXMeasure_of_bdd μX PZ hg₀ hh' hh'_bdd))) (Real.sqrt_nonneg _))).trans_eq
    (by rw [Real.sqrt_mul (mul_nonneg (by positivity) (l2Norm_nonneg _ _)), ← mul_assoc,
      ← Real.sqrt_mul (by positivity), show Real.sqrt (Real.sqrt (δ_G ^ 2 + ε_G)) =
        (δ_G ^ 2 + ε_G) ^ (1 / 4 : ℝ) by rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          ← Real.rpow_mul (by positivity)]; norm_num])
end MLEMeas
end ConditionalMLE
end Papers.arxiv_2403_04236
