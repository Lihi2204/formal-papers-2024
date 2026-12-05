module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijie J. Su, "A Statistical Viewpoint on
   Differential Privacy: Hypothesis Testing, Representation and Blackwell's Theorem",
   arXiv:2409.09558 (v2), https://arxiv.org/abs/2409.09558. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Divergence
public import Papers.arxiv_2409_09558.ApproxDPLink
public import Papers.arxiv_2409_09558.LinkFunctions

import PaperLib.InformationTheory.Renyi.Gaussian
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Calculus.Rademacher

/-!
# Rényi Differential Privacy Link and Gaussian–Bernoulli Separation

This module formalizes the Rényi differential privacy link functional $d_\gamma(f)$ relating
Rényi divergence $D_\gamma(P \Vert Q)$ to the hypothesis testing trade-off function $T(P, Q)$ via
the canonical Lebesgue decomposition and Tonelli hockey-stick representation, together with the
Gaussian–Bernoulli post-processing separation theorem under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2409.09558».hellingerIntegral_eq_of_tradeOff_eq`: invariance of supercritical
  Hellinger integrals ($\gamma > 1$) under trade-off equivalence.
- `Papers.«arxiv-2409.09558».renyiDPLink`,
  `Papers.«arxiv-2409.09558».renyiDiv_eq_renyiDPLink_tradeOff`: Rényi divergence link theorem
  $D_\gamma(P \Vert Q) = d_\gamma(T(P, Q))$ for $\gamma > 1$.
- `Papers.«arxiv-2409.09558».bernoulliLogisticPos`,
  `Papers.«arxiv-2409.09558».bernoulliLogisticNeg`,
  `Papers.«arxiv-2409.09558».renyiDiv_bernoulliLogistic_le_gaussianReal`,
  `Papers.«arxiv-2409.09558».exists_pos_renyiDiv_ge_and_statTV_lt`: all-order Rényi dominance
  of shifted Gaussians over logistic Bernoullis together with strict total-variation separation.

## Source correspondence

Corresponds to `arXiv:2409.09558v2` (`ht.tex`):
- `ht.tex:148–164` — `hellingerIntegral_eq_of_tradeOff_eq`, `renyiDPLink`,
  `renyiDiv_eq_renyiDPLink_tradeOff`.
- `ht.tex:199–206` (`\label{prop:renyi_fail}`) — `bernoulliLogisticPos`, `bernoulliLogisticNeg`,
  `renyiDiv_bernoulliLogistic_le_gaussianReal`, `exists_pos_renyiDiv_ge_and_statTV_lt`.
-/

public section

namespace Papers.arxiv_2409_09558

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

section RenyiDifferentialPrivacy

private lemma canonicalAltMeasure_eq_dirac_add_withDensity {f : ℝ → ℝ} (hf : IsTradeOffFun f) :
    canonicalAltMeasure f hf =
      ENNReal.ofReal (1 - f 0) • Measure.dirac (0 : ℝ) +
        (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity
          (fun x ↦ ENNReal.ofReal |deriv f x|) := by
  let Q := canonicalAltMeasure f hf
  let μ₀ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let w : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |deriv f x|
  have habs_eq : ∀ x, |deriv f x| = -deriv f x := fun x ↦
    abs_of_nonpos (isTradeOffFun_deriv_nonpos hf x)
  have hwd_Iic : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (μ₀.withDensity w) (Set.Iic t) = ENNReal.ofReal (f 0 - f t) := fun t ht ↦ by
    have hrest : μ₀.restrict (Set.Iic t) = volume.restrict (Set.Ioo 0 t) := by
      dsimp only [μ₀]; rw [Measure.restrict_restrict measurableSet_Iic]
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · rw [inter_eq_self_of_subset_right (Ioo_subset_Icc_self.trans Icc_subset_Iic_self)]
      · have hinter : Set.Iic t ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioc 0 t := by
          ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
          exact ⟨fun ⟨hxt, h0, _⟩ ↦ ⟨h0, hxt⟩, fun ⟨h0, hxt⟩ ↦ ⟨hxt, h0, hxt.trans_lt hlt⟩⟩
        rw [hinter, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    have hint : IntegrableOn (fun x ↦ -deriv f x) (Set.Ioo 0 t) volume :=
      (isTradeOffFun_integrableOn_deriv hf).neg.mono_set
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
    rw [withDensity_apply _ measurableSet_Iic, hrest]
    simp_rw [w, habs_eq]
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x ↦ neg_nonneg.mpr (isTradeOffFun_deriv_nonpos hf x)),
      integral_neg, isTradeOffFun_setIntegral_deriv_Ioo hf le_rfl ht.1 ht.2, neg_sub]
  refine Measure.ext_of_Iic Q _ fun t ↦ ?_
  simp only [FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul]
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have hQ0 : Q (Set.Iic t) = 0 :=
      measure_mono_null (fun x (hx : x ≤ t) ↦ fun (hmem : x ∈ Set.Icc 0 1) ↦ by linarith [hmem.1])
        (canonicalAltMeasure_compl_Icc_zero_one hf)
    have hd0 : Measure.dirac (0 : ℝ) (Set.Iic t) = 0 := by simp [mem_Iic, not_le.mpr ht0]
    have hw0 : (μ₀.withDensity w) (Set.Iic t) = 0 := by
      rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
      have hempty : Set.Iic t ∩ Set.Ioo (0 : ℝ) 1 = ∅ := by
        ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false]
        rintro ⟨hxt, h0, _⟩; linarith
      simp [hempty]
    rw [hQ0, hd0, hw0, mul_zero, add_zero]
  · have hQ0 : Q (Set.Iic 0) = ENNReal.ofReal (1 - f 0) := by
      have hdiff : Q (Set.Iic 0 \ Set.Icc 0 0) = 0 :=
        measure_mono_null (fun x hx ↦ fun hmem ↦ hx.2 ⟨hmem.1, hx.1⟩)
          (canonicalAltMeasure_compl_Icc_zero_one hf)
      have hunion : Set.Iic (0 : ℝ) = (Set.Iic 0 \ Set.Icc 0 0) ∪ Set.Icc 0 0 := by
        ext x; simp only [mem_Iic, mem_union, Set.mem_sdiff, mem_Icc]
        exact ⟨fun hx ↦ by by_cases h0 : 0 ≤ x
                           · exact Or.inr ⟨h0, hx⟩
                           · exact Or.inl ⟨hx, fun h ↦ h0 h.1⟩,
          fun h ↦ h.elim And.left And.right⟩
      rw [hunion, measure_union (disjoint_sdiff_self_left) measurableSet_Icc, hdiff, zero_add,
        ← ofReal_measureReal, canonicalAltMeasure_Icc_zero hf ⟨le_rfl, zero_le_one⟩]
    rw [hQ0, Measure.dirac_apply' 0 measurableSet_Iic, indicator_of_mem (mem_Iic.mpr le_rfl),
      Pi.one_apply, mul_one, hwd_Iic 0 ⟨le_rfl, zero_le_one⟩, sub_self, ENNReal.ofReal_zero,
      add_zero]
  · by_cases ht1 : t ≤ 1
    · have hQt : Q (Set.Iic t) = ENNReal.ofReal (1 - f t) := by
        have hdiff : Q (Set.Iic t \ Set.Icc 0 t) = 0 :=
          measure_mono_null (fun x hx ↦ fun hmem ↦ hx.2 ⟨hmem.1, hx.1⟩)
            (canonicalAltMeasure_compl_Icc_zero_one hf)
        have hunion : Set.Iic t = (Set.Iic t \ Set.Icc 0 t) ∪ Set.Icc 0 t := by
          ext x; simp only [mem_Iic, mem_union, Set.mem_sdiff, mem_Icc]
          exact ⟨fun hx ↦ by by_cases h0 : 0 ≤ x
                             · exact Or.inr ⟨h0, hx⟩
                             · exact Or.inl ⟨hx, fun h ↦ h0 h.1⟩,
            fun h ↦ h.elim And.left And.right⟩
        rw [hunion, measure_union disjoint_sdiff_self_left measurableSet_Icc, hdiff, zero_add,
          ← ofReal_measureReal, canonicalAltMeasure_Icc_zero hf ⟨ht0.le, ht1⟩]
      rw [hQt, Measure.dirac_apply' 0 measurableSet_Iic, indicator_of_mem (mem_Iic.mpr ht0.le),
        Pi.one_apply, mul_one, hwd_Iic t ⟨ht0.le, ht1⟩,
        ← ENNReal.ofReal_add (sub_nonneg.mpr (hf.le_one 0)) (sub_nonneg.mpr (hf.antitone ht0.le))]
      congr 1; ring
    · push Not at ht1
      have hQt : Q (Set.Iic t) = 1 := by
        have hsub : (Set.Iic t)ᶜ ⊆ (Set.Icc (0 : ℝ) 1)ᶜ := fun x hx hmem ↦ by
          have hlt : t < x := not_le.mp hx
          linarith [hmem.2]
        have hcompl : Q (Set.Iic t)ᶜ = 0 :=
          measure_mono_null hsub (canonicalAltMeasure_compl_Icc_zero_one hf)
        exact prob_compl_eq_zero_iff (s := Set.Iic t) measurableSet_Iic |>.mp hcompl
      have hw1 : (μ₀.withDensity w) (Set.Iic t) = (μ₀.withDensity w) (Set.Iic 1) := by
        have hsub1 : Set.Ioo (0 : ℝ) 1 ⊆ Set.Iic t :=
          Ioo_subset_Icc_self.trans (Icc_subset_Iic_self.trans (Iic_subset_Iic.mpr ht1.le))
        rw [withDensity_apply _ measurableSet_Iic, withDensity_apply _ measurableSet_Iic,
          Measure.restrict_restrict measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
          inter_eq_self_of_subset_right hsub1,
          inter_eq_self_of_subset_right (Ioo_subset_Icc_self.trans Icc_subset_Iic_self)]
      rw [hQt, Measure.dirac_apply' 0 measurableSet_Iic, indicator_of_mem (mem_Iic.mpr ht0.le),
        Pi.one_apply, mul_one, hw1, hwd_Iic 1 ⟨zero_le_one, le_rfl⟩, hf.apply_one, sub_zero,
        ← ENNReal.ofReal_add (sub_nonneg.mpr (hf.le_one 0)) (hf.nonneg 0), sub_add_cancel,
        ENNReal.ofReal_one]

private lemma tradeOff_restrict_Ioo_canonicalAltMeasure {f : ℝ → ℝ} (hf : IsTradeOffFun f) :
    have : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]⟩
    tradeOff (volume.restrict (Set.Ioo (0 : ℝ) 1)) (canonicalAltMeasure f hf) = f := by
  let μ₀ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have _ : IsProbabilityMeasure μ₀ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]⟩
  let Q := canonicalAltMeasure f hf
  have hQ_decomp : Q = ENNReal.ofReal (1 - f 0) • Measure.dirac (0 : ℝ) +
      μ₀.withDensity (fun x ↦ ENNReal.ofReal |deriv f x|) :=
    canonicalAltMeasure_eq_dirac_add_withDensity hf
  have habs_eq : ∀ x, |deriv f x| = -deriv f x := fun x ↦
    abs_of_nonpos (isTradeOffFun_deriv_nonpos hf x)
  have hw_int : Integrable (fun x ↦ |deriv f x|) μ₀ := by
    simp_rw [habs_eq]; exact (isTradeOffFun_integrableOn_deriv hf).neg.mono_set Ioo_subset_Icc_self
  have htestQ : ∀ {φ : ℝ → ℝ}, IsRandomizedTest φ →
      testPower φ Q = (1 - f 0) * φ 0 + ∫ x, φ x * (-deriv f x) ∂μ₀ := fun {φ} hφ ↦ by
    have hw_meas : Measurable fun x ↦ ENNReal.ofReal |deriv f x| :=
      (measurable_deriv f).norm.ennreal_ofReal
    have hint_dirac : Integrable φ (ENNReal.ofReal (1 - f 0) • Measure.dirac (0 : ℝ)) := by
      have hfin : (ENNReal.ofReal (1 - f 0) • Measure.dirac (0 : ℝ)) univ < ⊤ := by simp
      have _ : IsFiniteMeasure (ENNReal.ofReal (1 - f 0) • Measure.dirac (0 : ℝ)) := ⟨hfin⟩
      exact hφ.integrable _
    have hint_wd : Integrable φ (μ₀.withDensity fun x ↦ ENNReal.ofReal |deriv f x|) := by
      rw [integrable_withDensity_iff hw_meas (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine hw_int.mono' ((hφ.measurable.mul hw_meas.ennreal_toReal).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ.nonneg x),
        abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.toReal_ofReal (abs_nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hφ.le_one x)
    have h_wd_int : ∫ x, φ x ∂(μ₀.withDensity fun x ↦ ENNReal.ofReal |deriv f x|) =
        ∫ x, φ x * (-deriv f x) ∂μ₀ := by
      rw [integral_withDensity_eq_integral_toReal_smul hw_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [ENNReal.toReal_ofReal (abs_nonneg _), habs_eq, smul_eq_mul, mul_comm]
    rw [testPower_def, hQ_decomp, integral_add_measure hint_dirac hint_wd, integral_smul_measure,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (hf.le_one 0)), smul_eq_mul,
      integral_dirac' _ _ hφ.measurable.stronglyMeasurable, h_wd_int]
  refine (isTradeOffFun_tradeOff μ₀ Q).ext_Icc hf fun α hα ↦ le_antisymm ?_ ?_
  · let φα := (Set.Icc (0 : ℝ) α).indicator (1 : ℝ → ℝ)
    have hφα : IsRandomizedTest φα := isRandomizedTest_indicator_one measurableSet_Icc
    have hPα : testPower φα μ₀ ≤ α := by
      rw [testPower_indicator_one measurableSet_Icc, measureReal_def,
        Measure.restrict_apply measurableSet_Icc]
      have hsub : Set.Icc (0 : ℝ) α ∩ Set.Ioo 0 1 ⊆ Set.Ioc 0 α := fun x hx ↦
        ⟨hx.2.1, hx.1.2⟩
      have hfin : volume (Set.Ioc (0 : ℝ) α) ≠ ∞ := by
        rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
      refine (ENNReal.toReal_mono hfin (measure_mono hsub)).trans ?_
      rw [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hα.1]
    exact (tradeOff_le_one_sub_testPower μ₀ Q hφα hPα).trans_eq
      (by rw [testPower_indicator_one measurableSet_Icc, canonicalAltMeasure_Icc_zero hf hα]; ring)
  · rw [le_tradeOff_iff μ₀ Q hα]
    intro φ hφ hPφ
    rcases eq_or_lt_of_le hα.2 with rfl | hα_lt1
    · rw [hf.apply_one]; exact sub_nonneg.mpr (hφ.testPower_le_one Q)
    rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
    · have hint0 : ∫ x, φ x ∂μ₀ = 0 := le_antisymm (by rwa [← testPower_def])
        (integral_nonneg hφ.nonneg)
      have hae0 : φ =ᵐ[μ₀] 0 :=
        (integral_eq_zero_iff_of_nonneg hφ.nonneg (hφ.integrable μ₀)).mp hint0
      have hint_w0 : ∫ x, φ x * (-deriv f x) ∂μ₀ = 0 :=
        integral_eq_zero_of_ae (hae0.mono fun x hx ↦ by simp [hx])
      rw [htestQ hφ, hint_w0, add_zero]
      nlinarith [hf.le_one 0, hφ.le_one 0]
    · let φα := (Set.Icc (0 : ℝ) α).indicator (1 : ℝ → ℝ)
      have hφα : IsRandomizedTest φα := isRandomizedTest_indicator_one measurableSet_Icc
      have hα_int : α ∈ interior (Set.Icc (0 : ℝ) 1) := by
        rw [interior_Icc]; exact ⟨hα_pos, hα_lt1⟩
      let k : ℝ := -derivWithin f (Set.Ioi α) α
      have hk_nonneg : 0 ≤ k := by
        have hsl := hf.convexOn.rightDeriv_le_slope_of_mem_interior hα_int
          ⟨zero_le_one, le_rfl⟩ hα_lt1
        rw [slope_def_field, hf.apply_one, zero_sub] at hsl
        have hle0 : -f α / (1 - α) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hf.nonneg α)) (sub_pos.mpr hα_lt1).le
        dsimp [k]; linarith
      have hPφα : testPower φα μ₀ = α := by
        rw [testPower_indicator_one measurableSet_Icc, measureReal_def,
          Measure.restrict_apply measurableSet_Icc]
        have hinter : Set.Icc (0 : ℝ) α ∩ Set.Ioo 0 1 = Set.Ioc 0 α := by
          ext x; simp only [mem_inter_iff, mem_Icc, mem_Ioo, mem_Ioc]
          exact ⟨fun ⟨⟨_, hxα⟩, hx0, _⟩ ↦ ⟨hx0, hxα⟩,
            fun ⟨hx0, hxα⟩ ↦ ⟨⟨hx0.le, hxα⟩, hx0, hxα.trans_lt hα_lt1⟩⟩
        rw [hinter, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hα_pos.le]
      have hae_gap : ∀ᵐ x ∂μ₀, 0 ≤ (φα x - φ x) * (-deriv f x - k) := by
        have hae_d : ∀ᵐ x ∂volume, x ∈ Set.Icc 0 1 → DifferentiableAt ℝ f x :=
          hf.convexOn.ae_differentiableAt_of_mem
        have hae_ne : ∀ᵐ x ∂volume, x ≠ α := by
          rw [ae_iff]; simp only [ne_eq, Decidable.not_not, Set.ofPred_eq_eq_singleton,
            measure_singleton]
        rw [ae_restrict_iff' measurableSet_Ioo]
        filter_upwards [hae_d, hae_ne] with x hxd hxne hx_mem
        have hdf : DifferentiableAt ℝ f x := hxd ⟨hx_mem.1.le, hx_mem.2.le⟩
        rcases lt_or_gt_of_ne hxne with hlt | hgt
        · have hsl1 := hf.convexOn.deriv_le_slope ⟨hx_mem.1.le, hx_mem.2.le⟩ hα hlt hdf
          have hsl2 := hf.convexOn.slope_le_leftDeriv_of_mem_interior
            ⟨hx_mem.1.le, hx_mem.2.le⟩ hα_int hlt
          have hsl3 := hf.convexOn.leftDeriv_le_rightDeriv_of_mem_interior hα_int
          have hmem_α : x ∈ Set.Icc (0 : ℝ) α := ⟨hx_mem.1.le, hlt.le⟩
          dsimp only [φα]; rw [indicator_of_mem hmem_α, Pi.one_apply]
          exact mul_nonneg (sub_nonneg.mpr (hφ.le_one x)) (by dsimp [k]; linarith)
        · have hsl1 := hf.convexOn.rightDeriv_le_slope_of_mem_interior hα_int
            ⟨hx_mem.1.le, hx_mem.2.le⟩ hgt
          have hsl2 := hf.convexOn.slope_le_deriv hα ⟨hx_mem.1.le, hx_mem.2.le⟩ hgt hdf
          have hnmem_α : x ∉ Set.Icc (0 : ℝ) α := fun hm ↦ hgt.not_ge hm.2
          dsimp only [φα]; rw [indicator_of_notMem hnmem_α, zero_sub]
          exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hφ.nonneg x))
            (by dsimp [k]; linarith)
      have hint_prod : ∀ {ψ : ℝ → ℝ}, IsRandomizedTest ψ →
          Integrable (fun x ↦ ψ x * (-deriv f x)) μ₀ := fun {ψ} hψ ↦
        hw_int.mono' (hψ.measurable.mul (measurable_deriv f).neg).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ.nonneg x),
              abs_of_nonneg (neg_nonneg.mpr (isTradeOffFun_deriv_nonpos hf x)), habs_eq]
            exact mul_le_of_le_one_left (neg_nonneg.mpr (isTradeOffFun_deriv_nonpos hf x))
              (hψ.le_one x))
      have hint_ge0 : 0 ≤ ∫ x, (φα x - φ x) * (-deriv f x - k) ∂μ₀ :=
        integral_nonneg_of_ae hae_gap
      have hexp_int : ∫ x, (φα x - φ x) * (-deriv f x - k) ∂μ₀ =
          (∫ x, φα x * (-deriv f x) ∂μ₀ - ∫ x, φ x * (-deriv f x) ∂μ₀) -
            k * (testPower φα μ₀ - testPower φ μ₀) := by
        let A : ℝ → ℝ := fun x ↦ φα x * (-deriv f x) - φ x * (-deriv f x)
        let B : ℝ → ℝ := fun x ↦ k * (φα x - φ x)
        have h_eq : (fun x ↦ (φα x - φ x) * (-deriv f x - k)) = fun x ↦ A x - B x := by
          ext x; dsimp [A, B]; ring
        have hA_int : Integrable A μ₀ := (hint_prod hφα).sub (hint_prod hφ)
        have hB_int : Integrable B μ₀ := ((hφα.integrable μ₀).sub (hφ.integrable μ₀)).const_mul k
        rw [h_eq, integral_sub hA_int hB_int]
        congr 1
        · exact integral_sub (hint_prod hφα) (hint_prod hφ)
        · rw [integral_const_mul, integral_sub (hφα.integrable μ₀) (hφ.integrable μ₀),
            ← testPower_def, ← testPower_def]
      have hQφα : testPower φα Q = 1 - f α := by
        rw [testPower_indicator_one measurableSet_Icc, canonicalAltMeasure_Icc_zero hf hα]
      have hQ_diff : testPower φ Q ≤ testPower φα Q := by
        rw [htestQ hφ, htestQ hφα]
        have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) α := ⟨le_rfl, hα.1⟩
        have hφα0 : φα 0 = 1 := indicator_of_mem h0_mem _
        rw [hφα0]
        have hk_term : 0 ≤ k * (testPower φα μ₀ - testPower φ μ₀) :=
          mul_nonneg hk_nonneg (by rw [hPφα]; linarith)
        have hatom : (1 - f 0) * φ 0 ≤ (1 - f 0) * 1 :=
          mul_le_mul_of_nonneg_left (hφ.le_one 0) (sub_nonneg.mpr (hf.le_one 0))
        linarith
      linarith

private lemma lintegral_hockeyStick_kernel {γ t : ℝ} (hγ : 1 < γ) (ht : 0 ≤ t) :
    ∫⁻ r in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (γ * (γ - 1) * r ^ (γ - 2) * max (t - r) 0) =
      ENNReal.ofReal (t ^ γ) := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [Real.zero_rpow hγ0.ne', ENNReal.ofReal_zero]
    refine (setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_).trans lintegral_zero
    rw [zero_sub, max_eq_right (neg_nonpos.mpr hr.le), mul_zero, ENNReal.ofReal_zero]
  · let F : ℝ → ℝ := fun r ↦ γ * t * r ^ (γ - 1) - (γ - 1) * r ^ γ
    let dF : ℝ → ℝ := fun r ↦ γ * (γ - 1) * r ^ (γ - 2) * (t - r)
    have hdF_deriv : ∀ r > 0, HasDerivAt F (dF r) r := fun r hr ↦ by
      have h1 := (Real.hasDerivAt_rpow_const (p := γ - 1) (Or.inl hr.ne')).const_mul (γ * t)
      have h2 := (Real.hasDerivAt_rpow_const (p := γ) (Or.inl hr.ne')).const_mul (γ - 1)
      have hpow1 : r * r ^ (γ - 2) = r ^ (γ - 1) := by
        calc r * r ^ (γ - 2) = r ^ (1 : ℝ) * r ^ (γ - 2) := by rw [Real.rpow_one]
          _ = r ^ (1 + (γ - 2)) := (Real.rpow_add hr 1 (γ - 2)).symm
          _ = r ^ (γ - 1) := by ring_nf
      have hpow2 : r ^ (γ - 1 - 1) = r ^ (γ - 2) := by congr 1; ring
      convert h1.sub h2 using 1
      dsimp only [dF]
      rw [hpow2]
      calc γ * (γ - 1) * r ^ (γ - 2) * (t - r)
          = γ * t * ((γ - 1) * r ^ (γ - 2)) - (γ - 1) * (γ * (r * r ^ (γ - 2))) := by ring
        _ = γ * t * ((γ - 1) * r ^ (γ - 2)) - (γ - 1) * (γ * r ^ (γ - 1)) := by rw [hpow1]
    have hdF_cont : ∀ a > 0, ContinuousOn dF (Set.Icc a t) := fun a ha ↦ by
      refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_)
        (continuousOn_const.sub continuousOn_id)
      intro r hr
      exact (Real.continuousAt_rpow_const r (γ - 2)
        (Or.inl (ha.trans_le hr.1).ne')).continuousWithinAt
    let seq : ℕ → ℝ := fun n ↦ t / ((n : ℝ) + 2)
    have hseq_pos : ∀ n, 0 < seq n := fun n ↦ by dsimp [seq]; positivity
    have hseq_lt : ∀ n, seq n < t := fun n ↦
      div_lt_self ht_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hseq_anti : Antitone seq := fun m n hmn ↦
      div_le_div_of_nonneg_left ht_pos.le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hmn 2)
    have hseq_tendsto : Tendsto seq atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [seq, div_eq_mul_inv] using tendsto_const_nhds.mul h1
    let fn : ℕ → ℝ → ℝ≥0∞ := fun n ↦
      (Set.Ioc (seq n) t).indicator (fun r ↦ ENNReal.ofReal (dF r))
    let fLim : ℝ → ℝ≥0∞ :=
      (Set.Ioi 0).indicator (fun r ↦ ENNReal.ofReal (γ * (γ - 1) * r ^ (γ - 2) * max (t - r) 0))
    have hfn_meas : ∀ n, AEMeasurable (fn n) volume := fun n ↦ by
      refine (Measurable.ennreal_ofReal ?_).indicator measurableSet_Ioc |>.aemeasurable
      exact ((measurable_const.mul (measurable_id.pow_const (γ - 2))).mul
        (measurable_const.sub measurable_id))
    have hfn_mono : ∀ᵐ r ∂volume, Monotone (fun n ↦ fn n r) := ae_of_all _ fun r m n hmn ↦ by
      dsimp only [fn]
      by_cases hm : r ∈ Set.Ioc (seq m) t
      · have hn : r ∈ Set.Ioc (seq n) t := ⟨(hseq_anti hmn).trans_lt hm.1, hm.2⟩
        rw [indicator_of_mem hm, indicator_of_mem hn]
      · rw [indicator_of_notMem hm]; exact _root_.zero_le
    have hfn_tendsto : ∀ᵐ r ∂volume, Tendsto (fun n ↦ fn n r) atTop (𝓝 (fLim r)) :=
      ae_of_all _ fun r ↦ by
        dsimp only [fn, fLim]
        by_cases hr0 : 0 < r
        · rw [indicator_of_mem hr0]
          by_cases hrt : r ≤ t
          · rw [max_eq_left (sub_nonneg.mpr hrt)]
            rcases eq_or_lt_of_le hrt with rfl | hr_lt
            · have heq : (fun n ↦ (Set.Ioc (seq n) r).indicator
                  (fun s ↦ ENNReal.ofReal (dF s)) r) = fun _ ↦ 0 := by
                ext n
                have hm : r ∈ Set.Ioc (seq n) r := ⟨hseq_lt n, le_rfl⟩
                rw [indicator_of_mem hm]; simp [dF]
              rw [heq]; simp
            · refine tendsto_const_nhds.congr' ?_
              filter_upwards [(tendsto_order.mp hseq_tendsto).2 r hr0] with n hn
              have hm : r ∈ Set.Ioc (seq n) t := ⟨hn, hr_lt.le⟩
              exact (indicator_of_mem hm (fun s ↦ ENNReal.ofReal (dF s))).symm
          · push Not at hrt
            rw [max_eq_right (sub_nonpos.mpr hrt.le), mul_zero, ENNReal.ofReal_zero]
            have heq : (fun n ↦ (Set.Ioc (seq n) t).indicator
                (fun s ↦ ENNReal.ofReal (dF s)) r) = fun _ ↦ 0 := by
              ext n; exact indicator_of_notMem (fun (hm : seq n < r ∧ r ≤ t) ↦ hrt.not_ge hm.2) _
            rw [heq]; exact tendsto_const_nhds
        · rw [indicator_of_notMem hr0]
          have heq : (fun n ↦ (Set.Ioc (seq n) t).indicator
              (fun s ↦ ENNReal.ofReal (dF s)) r) = fun _ ↦ 0 := by
            ext n
            exact indicator_of_notMem (fun (hm : seq n < r ∧ r ≤ t) ↦ hr0 ((hseq_pos n).trans hm.1))
              _
          rw [heq]; exact tendsto_const_nhds
    have hlint_lim := lintegral_tendsto_of_tendsto_of_monotone hfn_meas hfn_mono hfn_tendsto
    have hfn_eval : ∀ n, ∫⁻ r, fn n r ∂volume = ENNReal.ofReal (F t - F (seq n)) := fun n ↦ by
      rw [lintegral_indicator measurableSet_Ioc]
      have hcont_n := hdF_cont (seq n) (hseq_pos n)
      have hint_n : IntegrableOn dF (Set.Ioc (seq n) t) volume :=
        hcont_n.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hnonneg_n : ∀ r ∈ Set.Ioc (seq n) t, 0 ≤ dF r := fun r hr ↦ by
        dsimp [dF]
        exact mul_nonneg (mul_nonneg (by positivity)
          (Real.rpow_nonneg ((hseq_pos n).trans hr.1).le _)) (sub_nonneg.mpr hr.2)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_n
        ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ hnonneg_n)),
        ← intervalIntegral.integral_of_le (hseq_lt n).le]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr ↦ hdF_deriv r ((hseq_pos n).trans_le (uIcc_of_le (hseq_lt n).le ▸ hr).1))
        (hcont_n.intervalIntegrable_of_Icc (hseq_lt n).le)
      rw [hftc]
    simp_rw [hfn_eval] at hlint_lim
    have hFt : F t = t ^ γ := by
      dsimp [F]
      have hpow : t * t ^ (γ - 1) = t ^ γ := by
        calc t * t ^ (γ - 1) = t ^ (1 : ℝ) * t ^ (γ - 1) := by rw [Real.rpow_one]
          _ = t ^ (1 + (γ - 1)) := (Real.rpow_add ht_pos 1 (γ - 1)).symm
          _ = t ^ γ := by ring_nf
      calc γ * t * t ^ (γ - 1) - (γ - 1) * t ^ γ
          = γ * (t * t ^ (γ - 1)) - (γ - 1) * t ^ γ := by ring
        _ = γ * t ^ γ - (γ - 1) * t ^ γ := by rw [hpow]
        _ = t ^ γ := by ring
    have hF0 : Tendsto (fun n ↦ F (seq n)) atTop (𝓝 0) := by
      have hF_cont : Continuous F :=
        (continuous_const.mul (Real.continuous_rpow_const hγ1.le)).sub
          (continuous_const.mul (Real.continuous_rpow_const hγ0.le))
      have h0_val : F 0 = 0 := by
        simp [F, Real.zero_rpow hγ1.ne', Real.zero_rpow hγ0.ne']
      exact h0_val ▸ (hF_cont.tendsto 0).comp hseq_tendsto
    have hrhs_lim : Tendsto (fun n ↦ ENNReal.ofReal (F t - F (seq n))) atTop
        (𝓝 (ENNReal.ofReal (t ^ γ))) := by
      rw [← hFt]
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      simpa using (tendsto_const_nhds (x := F t)).sub hF0
    rw [← lintegral_indicator measurableSet_Ioi]
    exact tendsto_nhds_unique hlint_lim hrhs_lim

private lemma hellingerIntegral_eq_lintegral_hockeyStickDiv {X : Type*} [MeasurableSpace X]
    {γ : ℝ} (hγ : 1 < γ) {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) :
    InformationTheory.hellingerIntegral γ P Q =
      ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (γ * (γ - 1) * r ^ (γ - 2) * hockeyStickDiv r P Q) := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  rw [InformationTheory.hellingerIntegral_of_one_lt_of_ac hγ hPQ]
  have hae : ∀ᵐ x ∂Q, (P.rnDeriv Q x) ^ γ =
      ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (γ * (γ - 1) * r ^ (γ - 2) * max ((P.rnDeriv Q x).toReal - r) 0) := by
    filter_upwards [Measure.rnDeriv_ne_top P Q] with x hx
    conv_lhs => rw [← ENNReal.ofReal_toReal hx]
    rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hγ0.le,
      lintegral_hockeyStick_kernel hγ ENNReal.toReal_nonneg]
  rw [lintegral_congr_ae hae, lintegral_lintegral_swap]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hc_nonneg : 0 ≤ γ * (γ - 1) * r ^ (γ - 2) :=
      mul_nonneg (mul_nonneg hγ0.le (sub_pos.mpr hγ).le) (Real.rpow_nonneg hr.le _)
    have hint : Integrable (fun x ↦ max ((P.rnDeriv Q x).toReal - r) 0) Q :=
      (Measure.integrable_toReal_rnDeriv.sub (integrable_const r)).sup (integrable_const 0)
    simp_rw [ENNReal.ofReal_mul hc_nonneg]
    rw [lintegral_const_mul _ (by
      exact ((Measure.measurable_rnDeriv P Q).ennreal_toReal.sub measurable_const |>.sup
        measurable_const).ennreal_ofReal),
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ le_max_right _ _),
      ← hockeyStickDiv_of_ac r hPQ, ← ENNReal.ofReal_mul hc_nonneg]
  · refine Measurable.aemeasurable ?_
    exact ((measurable_const.mul (measurable_snd.pow_const (γ - 2))).mul
      (((Measure.measurable_rnDeriv P Q).ennreal_toReal.comp measurable_fst |>.sub
        measurable_snd).sup measurable_const)).ennreal_ofReal

/-- Supercritical Hellinger integrals depend on $(P, Q)$ solely through $T(P, Q)$. -/
theorem hellingerIntegral_eq_of_tradeOff_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {γ : ℝ} (hγ : 1 < γ) {P Q : Measure X} {P' Q' : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P'] [IsProbabilityMeasure Q']
    (heq : tradeOff P Q = tradeOff P' Q') :
    InformationTheory.hellingerIntegral γ P Q =
      InformationTheory.hellingerIntegral γ P' Q' := by
  by_cases hPQ : P ≪ Q
  · have hP'Q' : P' ≪ Q' := by
      rw [ac_iff_tradeOff_pos_on_Ico, ← heq]; exact (ac_iff_tradeOff_pos_on_Ico P Q).mp hPQ
    rw [hellingerIntegral_eq_lintegral_hockeyStickDiv hγ hPQ,
      hellingerIntegral_eq_lintegral_hockeyStickDiv hγ hP'Q']
    refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    rw [hockeyStickDiv_eq_one_add_mul_tradeOffConj P Q hr,
      hockeyStickDiv_eq_one_add_mul_tradeOffConj P' Q' hr, heq]
  · have hP'Q' : ¬ P' ≪ Q' := by
      rw [ac_iff_tradeOff_pos_on_Ico, ← heq]; rwa [ac_iff_tradeOff_pos_on_Ico] at hPQ
    rw [InformationTheory.hellingerIntegral_of_one_lt_of_not_ac hγ hPQ,
      InformationTheory.hellingerIntegral_of_one_lt_of_not_ac hγ hP'Q']

private lemma hellingerIntegral_canonicalAltMeasure {f : ℝ → ℝ} (hf : IsTradeOffFun f)
    {γ : ℝ} (hγ : 1 < γ) :
    InformationTheory.hellingerIntegral γ
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) (canonicalAltMeasure f hf) =
      ∫⁻ x in Set.Ioo (0 : ℝ) 1, (ENNReal.ofReal |deriv f x|) ^ (1 - γ) := by
  let μ₀ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have _ : IsProbabilityMeasure μ₀ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]⟩
  let Q := canonicalAltMeasure f hf
  let w : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |deriv f x|
  have hw_meas : Measurable w := (measurable_deriv f).norm.ennreal_ofReal
  have hQ_decomp : Q = ENNReal.ofReal (1 - f 0) • Measure.dirac (0 : ℝ) + μ₀.withDensity w :=
    canonicalAltMeasure_eq_dirac_add_withDensity hf
  by_cases hac : μ₀ ≪ Q
  · have hZ0 : μ₀ {x | w x = 0} = 0 := by
      have hQZ : Q ({x | w x = 0} ∩ Set.Ioo 0 1) = 0 := by
        rw [hQ_decomp, FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul]
        have hd0 : Measure.dirac (0 : ℝ) ({x | w x = 0} ∩ Set.Ioo 0 1) = 0 := by
          simp [mem_inter_iff, mem_Ioo]
        have hw0 : (μ₀.withDensity w) ({x | w x = 0} ∩ Set.Ioo 0 1) = 0 := by
          have hS : MeasurableSet ({x | w x = 0} ∩ Set.Ioo (0 : ℝ) 1) :=
            (hw_meas (measurableSet_singleton 0)).inter measurableSet_Ioo
          rw [withDensity_apply _ hS]
          exact (setLIntegral_congr_fun hS fun x hx ↦ hx.1).trans lintegral_zero
        rw [hd0, hw0, mul_zero, add_zero]
      have hμZ := hac hQZ
      have hZ_meas : MeasurableSet ({x | w x = 0} : Set ℝ) := hw_meas (measurableSet_singleton 0)
      change (volume.restrict (Set.Ioo (0 : ℝ) 1)) {x | w x = 0} = 0
      rw [Measure.restrict_apply hZ_meas]
      have hμZ' : volume (({x | w x = 0} ∩ Set.Ioo (0 : ℝ) 1) ∩ Set.Ioo 0 1) = 0 := by
        simpa [μ₀, Measure.restrict_apply (hZ_meas.inter measurableSet_Ioo)] using hμZ
      rwa [inter_assoc, inter_self] at hμZ'
    have hae_pos : ∀ᵐ x ∂μ₀, w x ≠ 0 := by
      rw [ae_iff]; simp only [ne_eq, Decidable.not_not]; exact hZ0
    let g : ℝ → ℝ≥0∞ := (Set.Ioo (0 : ℝ) 1).indicator (fun x ↦ (w x)⁻¹)
    have hg_meas : Measurable g := hw_meas.inv.indicator measurableSet_Ioo
    have hwd_eq : Q.withDensity g = μ₀ := by
      rw [hQ_decomp, withDensity_add_measure, withDensity_smul_measure,
        dirac_withDensity g 0]
      have hg0 : g 0 = 0 := by simp [g]
      have hd0 : ENNReal.ofReal (1 - f 0) • (g 0 • Measure.dirac (0 : ℝ)) = 0 := by
        simp [hg0]
      have hmul : (μ₀.withDensity w).withDensity g = μ₀ := by
        rw [← withDensity_mul μ₀ hw_meas hg_meas]
        have hae1 : w * g =ᵐ[μ₀] 1 := by
          filter_upwards [hae_pos, ae_restrict_mem measurableSet_Ioo] with x hwx hx_mem
          simp only [Pi.mul_apply, Pi.one_apply, g, indicator_of_mem hx_mem]
          exact ENNReal.mul_inv_cancel hwx ENNReal.ofReal_ne_top
        rw [withDensity_congr_ae hae1, withDensity_one]
      rw [hd0, hmul, zero_add]
    change InformationTheory.hellingerIntegral γ μ₀ Q = _
    conv_lhs => rw [← hwd_eq]
    rw [InformationTheory.hellingerIntegral_withDensity hg_meas.aemeasurable (zero_lt_one.trans hγ),
      hQ_decomp, lintegral_add_measure, lintegral_smul_measure,
      lintegral_dirac' _ (hg_meas.pow_const γ)]
    have hg0 : g 0 ^ γ = 0 := by
      simp [g, ENNReal.zero_rpow_of_pos (zero_lt_one.trans hγ)]
    rw [hg0, smul_zero, zero_add,
      lintegral_withDensity_eq_lintegral_mul₀ hw_meas.aemeasurable
        (hg_meas.pow_const γ).aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [hae_pos, ae_restrict_mem measurableSet_Ioo] with x hwx hx_mem
    change w x * (g x ^ γ) = ENNReal.ofReal |deriv f x| ^ (1 - γ)
    dsimp only [g]
    rw [indicator_of_mem hx_mem, ENNReal.inv_rpow, ← ENNReal.rpow_neg]
    calc w x * w x ^ (-γ) = w x ^ (1 : ℝ) * w x ^ (-γ) := by rw [ENNReal.rpow_one]
      _ = w x ^ (1 + -γ) := (ENNReal.rpow_add 1 (-γ) hwx ENNReal.ofReal_ne_top).symm
      _ = ENNReal.ofReal |deriv f x| ^ (1 - γ) := by rw [← sub_eq_add_neg]
  · change InformationTheory.hellingerIntegral γ μ₀ Q = _
    rw [InformationTheory.hellingerIntegral_of_one_lt_of_not_ac hγ hac]
    have hexists : ∃ A, MeasurableSet A ∧ Q A = 0 ∧ μ₀ A ≠ 0 := by
      by_contra hall; push Not at hall
      exact hac (Measure.AbsolutelyContinuous.mk fun A hA hQA ↦ hall A hA hQA)
    obtain ⟨A, hA, hQA, hμA⟩ := hexists
    have hwA0 : ∫⁻ x in A, w x ∂μ₀ = 0 := by
      have hle : (μ₀.withDensity w) A ≤ Q A := by
        rw [hQ_decomp, FunLike.coe_add, Pi.add_apply]; exact le_add_left le_rfl
      rw [← withDensity_apply _ hA]; exact le_antisymm (hle.trans_eq hQA) (_root_.zero_le)
    let Z : Set ℝ := {x ∈ A ∩ Set.Ioo 0 1 | w x = 0}
    have hZ_meas : MeasurableSet Z :=
      (hA.inter measurableSet_Ioo).inter (hw_meas (measurableSet_singleton 0))
    have hμZ : volume Z ≠ 0 := by
      have haeA : ∀ᵐ x ∂μ₀.restrict A, w x = 0 := (lintegral_eq_zero_iff hw_meas).mp hwA0
      have hdiff0 : (μ₀.restrict A) {x | w x ≠ 0} = 0 := by rwa [ae_iff] at haeA
      intro hZ0
      apply hμA
      have hsplit : A ∩ Set.Ioo (0 : ℝ) 1 ⊆ Z ∪ ({x | w x ≠ 0} ∩ (A ∩ Set.Ioo 0 1)) :=
        fun x hx ↦ (eq_or_ne (w x) 0).elim (fun h0 ↦ Or.inl ⟨hx, h0⟩) (fun hne ↦ Or.inr ⟨hne, hx⟩)
      have h0_right : volume ({x | w x ≠ 0} ∩ (A ∩ Set.Ioo 0 1)) = 0 := by
        have hnz_meas : MeasurableSet ({x | w x ≠ 0} : Set ℝ) :=
          (hw_meas (measurableSet_singleton 0)).compl
        change (volume.restrict (Set.Ioo (0 : ℝ) 1)).restrict A {x | w x ≠ 0} = 0 at hdiff0
        rw [Measure.restrict_restrict hA, Measure.restrict_apply hnz_meas] at hdiff0
        exact (congrArg volume (show {x | w x ≠ 0} ∩ (A ∩ Set.Ioo (0 : ℝ) 1) =
          {x | w x ≠ 0} ∩ (A ∩ Set.Ioo (0 : ℝ) 1) from rfl)).trans hdiff0
      rw [Measure.restrict_apply hA]
      exact measure_mono_null hsplit (measure_union_null hZ0 h0_right)
    symm; rw [eq_top_iff]
    have hZ_sub : Z ⊆ Set.Ioo 0 1 := fun x hx ↦ hx.1.2
    have htop_Z : ∫⁻ x in Z, (w x) ^ (1 - γ) = ∞ := by
      have hcongr : ∫⁻ x in Z, (w x) ^ (1 - γ) = ∫⁻ _ in Z, (∞ : ℝ≥0∞) :=
        setLIntegral_congr_fun hZ_meas fun x hx ↦ by
          rw [hx.2, ENNReal.zero_rpow_of_neg (sub_lt_zero.mpr hγ)]
      rw [hcongr, lintegral_const, Measure.restrict_apply_univ, ENNReal.top_mul hμZ]
    exact htop_Z ▸ lintegral_mono_set hZ_sub

/-- The Rényi differential privacy link functional
$d_\gamma(f) = \left(\frac{1}{\gamma - 1}\log\int_0^1 |f'(x)|^{1 - \gamma}\,dx\right)^+$. -/
noncomputable def renyiDPLink (γ : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  (((γ - 1)⁻¹ : ℝ) *
    ENNReal.log (∫⁻ x in Set.Ioo (0 : ℝ) 1, (ENNReal.ofReal |deriv f x|) ^ (1 - γ))).toENNReal

/-- Definitional unfolding of `renyiDPLink`. -/
lemma renyiDPLink_def (γ : ℝ) (f : ℝ → ℝ) :
    renyiDPLink γ f =
      (((γ - 1)⁻¹ : ℝ) *
        ENNReal.log (∫⁻ x in Set.Ioo (0 : ℝ) 1,
          (ENNReal.ofReal |deriv f x|) ^ (1 - γ))).toENNReal := by rfl

/-- **Rényi Differential Privacy Link Theorem**: for all probability measures $P, Q$ on any
measurable space and all $\gamma > 1$,
$D_\gamma(P \Vert Q) = d_\gamma(T(P, Q)) =
\frac{1}{\gamma - 1}\log\int_0^1 |T(P, Q)'(x)|^{1 - \gamma}\,dx$. -/
theorem renyiDiv_eq_renyiDPLink_tradeOff {X : Type*} [MeasurableSpace X]
    {γ : ℝ} (hγ : 1 < γ) (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    InformationTheory.renyiDiv (ENNReal.ofReal γ) P Q = renyiDPLink γ (tradeOff P Q) := by
  have _ : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]⟩
  have hf := isTradeOffFun_tradeOff P Q
  rw [InformationTheory.renyiDiv_ofReal (zero_lt_one.trans hγ) hγ.ne', renyiDPLink_def,
    hellingerIntegral_eq_of_tradeOff_eq hγ
      (tradeOff_restrict_Ioo_canonicalAltMeasure hf).symm,
    hellingerIntegral_canonicalAltMeasure hf hγ]

/-! ### Logistic Bernoulli pair and Gaussian–Bernoulli Rényi separation -/

/-- The Bernoulli probability measure $P_\epsilon = \frac{e^\epsilon}{1 + e^\epsilon}\delta_1 +
\frac{1}{1 + e^\epsilon}\delta_0$ on $\mathbb{R}$. -/
noncomputable def bernoulliLogisticPos (ε : ℝ) : Measure ℝ :=
  ENNReal.ofReal (Real.exp ε / (1 + Real.exp ε)) • Measure.dirac (1 : ℝ) +
    ENNReal.ofReal (1 / (1 + Real.exp ε)) • Measure.dirac (0 : ℝ)

/-- Definitional unfolding of `bernoulliLogisticPos`. -/
lemma bernoulliLogisticPos_def (ε : ℝ) :
    bernoulliLogisticPos ε =
      ENNReal.ofReal (Real.exp ε / (1 + Real.exp ε)) • Measure.dirac (1 : ℝ) +
        ENNReal.ofReal (1 / (1 + Real.exp ε)) • Measure.dirac (0 : ℝ) := by rfl

/-- The complementary Bernoulli probability measure $Q_\epsilon = \frac{1}{1 + e^\epsilon}\delta_1 +
\frac{e^\epsilon}{1 + e^\epsilon}\delta_0$ on $\mathbb{R}$. -/
noncomputable def bernoulliLogisticNeg (ε : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / (1 + Real.exp ε)) • Measure.dirac (1 : ℝ) +
    ENNReal.ofReal (Real.exp ε / (1 + Real.exp ε)) • Measure.dirac (0 : ℝ)

/-- Definitional unfolding of `bernoulliLogisticNeg`. -/
lemma bernoulliLogisticNeg_def (ε : ℝ) :
    bernoulliLogisticNeg ε =
      ENNReal.ofReal (1 / (1 + Real.exp ε)) • Measure.dirac (1 : ℝ) +
        ENNReal.ofReal (Real.exp ε / (1 + Real.exp ε)) • Measure.dirac (0 : ℝ) := by rfl

instance instIsProbabilityMeasureBernoulliLogisticPos (ε : ℝ) :
    IsProbabilityMeasure (bernoulliLogisticPos ε) where
  measure_univ := by
    have hden : 0 < 1 + Real.exp ε := by linarith [Real.exp_pos ε]
    rw [bernoulliLogisticPos_def]; simp only [FunLike.coe_add, Pi.add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_add (div_nonneg (Real.exp_nonneg ε) hden.le)
      (div_nonneg zero_le_one hden.le)]
    have hsum : Real.exp ε / (1 + Real.exp ε) + 1 / (1 + Real.exp ε) = 1 := by
      field_simp [hden.ne']; ring
    rw [hsum, ENNReal.ofReal_one]

instance instIsProbabilityMeasureBernoulliLogisticNeg (ε : ℝ) :
    IsProbabilityMeasure (bernoulliLogisticNeg ε) where
  measure_univ := by
    have hden : 0 < 1 + Real.exp ε := by linarith [Real.exp_pos ε]
    rw [bernoulliLogisticNeg_def]; simp only [FunLike.coe_add, Pi.add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_add (div_nonneg zero_le_one hden.le)
      (div_nonneg (Real.exp_nonneg ε) hden.le)]
    have hsum : 1 / (1 + Real.exp ε) + Real.exp ε / (1 + Real.exp ε) = 1 := by
      field_simp [hden.ne']
    rw [hsum, ENNReal.ofReal_one]

private lemma cosh_mul_exp_neg_sq_div_two_antitoneOn :
    AntitoneOn (fun t : ℝ ↦ Real.cosh t * Real.exp (-(t ^ 2) / 2)) (Set.Ici 0) := by
  have hk_anti : AntitoneOn (fun t : ℝ ↦ Real.sinh t - t * Real.cosh t) (Set.Ici 0) := by
    have hk_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.sinh s - s * Real.cosh s)
        (-t * Real.sinh t) t := fun t ↦ by
      have h := (Real.hasDerivAt_sinh t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t))
      have h_eq : Real.cosh t - (1 * Real.cosh t + id t * Real.sinh t) =
          -t * Real.sinh t := by
        dsimp only [id_eq]; ring
      change HasDerivAt (fun s : ℝ ↦ Real.sinh s - s * Real.cosh s) (-t * Real.sinh t) t
      rw [← h_eq]
      exact h
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ ↦ (hk_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hk_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hk_deriv t).deriv]
    have hsinh : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.mpr ht.le
    nlinarith [ht.le, hsinh]
  have hk_nonpos : ∀ t ≥ (0 : ℝ), Real.sinh t - t * Real.cosh t ≤ 0 := fun t ht ↦ by
    have h := hk_anti (mem_Ici.mpr le_rfl) ht ht
    simpa using h
  have hh_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.cosh s * Real.exp (-(s ^ 2) / 2))
      ((Real.sinh t - t * Real.cosh t) * Real.exp (-(t ^ 2) / 2)) t := fun t ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s ^ 2) / 2))
        (Real.exp (-(t ^ 2) / 2) * (-t)) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ -(s ^ 2) / 2) (-t) t := by
        convert (((hasDerivAt_pow 2 t).neg).div_const 2) using 1; ring
      exact Real.hasDerivAt_exp _ |>.comp t hsq
    have h := (Real.hasDerivAt_cosh t).mul hexp
    convert h using 1; ring
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t _ ↦ (hh_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hh_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
  rw [interior_Ici] at ht; rw [(hh_deriv t).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (hk_nonpos t ht.le) (Real.exp_nonneg _)

/-- **All-Order Rényi Dominance of Shifted Gaussians Over Logistic Bernoullis**: for every
$\epsilon > 0$ and every $\gamma > 1$, $D_\gamma(P_\epsilon \Vert Q_\epsilon) \le
D_\gamma(\mathcal{N}(0, 1) \Vert \mathcal{N}(\epsilon, 1))$. -/
theorem renyiDiv_bernoulliLogistic_le_gaussianReal {ε γ : ℝ} (hε : 0 < ε) (hγ : 1 < γ) :
    InformationTheory.renyiDiv (ENNReal.ofReal γ)
      (bernoulliLogisticPos ε) (bernoulliLogisticNeg ε) ≤
    InformationTheory.renyiDiv (ENNReal.ofReal γ) (gaussianReal 0 1) (gaussianReal ε 1) := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hden : 0 < 1 + Real.exp ε := by linarith [Real.exp_pos ε]
  let g : ℝ → ℝ≥0∞ := Set.indicator {1} (fun _ ↦ ENNReal.ofReal (Real.exp ε)) +
    Set.indicator ({1}ᶜ) (fun _ ↦ ENNReal.ofReal (Real.exp (-ε)))
  have hg_meas : Measurable g :=
    (measurable_const.indicator (measurableSet_singleton 1)).add
      (measurable_const.indicator (measurableSet_singleton (1 : ℝ)).compl)
  have hg1 : g 1 = ENNReal.ofReal (Real.exp ε) := by simp [g]
  have hg0 : g 0 = ENNReal.ofReal (Real.exp (-ε)) := by simp [g]
  have hwd : (bernoulliLogisticNeg ε).withDensity g = bernoulliLogisticPos ε := by
    rw [bernoulliLogisticNeg_def, bernoulliLogisticPos_def, withDensity_add_measure,
      withDensity_smul_measure, withDensity_smul_measure,
      dirac_withDensity g 1, dirac_withDensity g 0,
      hg1, hg0, smul_smul, smul_smul]
    have he1 : ENNReal.ofReal (1 / (1 + Real.exp ε)) * ENNReal.ofReal (Real.exp ε) =
        ENNReal.ofReal (Real.exp ε / (1 + Real.exp ε)) := by
      rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div]
    have he0 : ENNReal.ofReal (Real.exp ε / (1 + Real.exp ε)) * ENNReal.ofReal (Real.exp (-ε)) =
        ENNReal.ofReal (1 / (1 + Real.exp ε)) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [div_mul_eq_mul_div, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [he1, he0]
  have hhell : InformationTheory.hellingerIntegral γ
      (bernoulliLogisticPos ε) (bernoulliLogisticNeg ε) =
      ENNReal.ofReal (Real.cosh ((γ - 1 / 2) * ε) / Real.cosh (ε / 2)) := by
    rw [← hwd, InformationTheory.hellingerIntegral_withDensity hg_meas.aemeasurable hγ0,
      bernoulliLogisticNeg_def, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac' _ (hg_meas.pow_const γ),
      lintegral_dirac' _ (hg_meas.pow_const γ), hg1, hg0,
      ENNReal.ofReal_rpow_of_pos (Real.exp_pos ε), ENNReal.ofReal_rpow_of_pos (Real.exp_pos (-ε)),
      ← Real.exp_mul, ← Real.exp_mul, smul_eq_mul, smul_eq_mul,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rw [Real.cosh_eq, Real.cosh_eq]
    have hc_ne : Real.exp (ε / 2) + Real.exp (-(ε / 2)) ≠ 0 := by
      linarith [Real.exp_pos (ε / 2), Real.exp_pos (-(ε / 2))]
    have hexp_split : 1 + Real.exp ε =
        Real.exp (ε / 2) * (Real.exp (ε / 2) + Real.exp (-(ε / 2))) := by
      rw [mul_add, ← Real.exp_add, ← Real.exp_add]
      have h1 : ε / 2 + ε / 2 = ε := by ring
      have h2 : ε / 2 + -(ε / 2) = 0 := by ring
      rw [h1, h2, Real.exp_zero]; ring
    have ha1 : Real.exp (ε * γ) = Real.exp (ε / 2) * Real.exp ((γ - 1 / 2) * ε) := by
      rw [← Real.exp_add]; congr 1; ring
    have ha2 : Real.exp (-ε * γ) * Real.exp ε =
        Real.exp (ε / 2) * Real.exp (-((γ - 1 / 2) * ε)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hnum : (Real.exp (ε * γ) + Real.exp (-ε * γ) * Real.exp ε) / (1 + Real.exp ε) =
        (Real.exp ((γ - 1 / 2) * ε) + Real.exp (-((γ - 1 / 2) * ε))) /
          (Real.exp (ε / 2) + Real.exp (-(ε / 2))) := by
      rw [ha1, ha2, hexp_split, ← mul_add, mul_div_mul_left _ _ (Real.exp_pos (ε / 2)).ne']
    have hsimp_lhs : 1 / (1 + Real.exp ε) * Real.exp (ε * γ) +
        Real.exp ε / (1 + Real.exp ε) * Real.exp (-ε * γ) =
        (Real.exp (ε * γ) + Real.exp (-ε * γ) * Real.exp ε) / (1 + Real.exp ε) := by
      ring
    have hsimp_rhs : ((Real.exp ((γ - 1 / 2) * ε) + Real.exp (-((γ - 1 / 2) * ε))) / 2) /
        ((Real.exp (ε / 2) + Real.exp (-(ε / 2))) / 2) =
        (Real.exp ((γ - 1 / 2) * ε) + Real.exp (-((γ - 1 / 2) * ε))) /
          (Real.exp (ε / 2) + Real.exp (-(ε / 2))) := by
      field_simp [hc_ne]
    rw [hsimp_lhs, hsimp_rhs, hnum]
  have hcosh_le : Real.cosh ((γ - 1 / 2) * ε) / Real.cosh (ε / 2) ≤
      Real.exp (γ * (γ - 1) * ε ^ 2 / 2) := by
    have hb0 : (0 : ℝ) ≤ ε / 2 := by positivity
    have hab : ε / 2 ≤ (γ - 1 / 2) * ε := by nlinarith
    have hanti := cosh_mul_exp_neg_sq_div_two_antitoneOn hb0 (hb0.trans hab) hab
    dsimp only at hanti
    rw [div_le_iff₀ (Real.cosh_pos (ε / 2))]
    have hmul := mul_le_mul_of_nonneg_right hanti (Real.exp_nonneg (((γ - 1 / 2) * ε) ^ 2 / 2))
    have hlhs : Real.cosh ((γ - 1 / 2) * ε) * Real.exp (-(((γ - 1 / 2) * ε) ^ 2) / 2) *
        Real.exp (((γ - 1 / 2) * ε) ^ 2 / 2) = Real.cosh ((γ - 1 / 2) * ε) := by
      rw [mul_assoc, ← Real.exp_add]; ring_nf; rw [Real.exp_zero, mul_one]
    have hrhs : Real.cosh (ε / 2) * Real.exp (-((ε / 2) ^ 2) / 2) *
        Real.exp (((γ - 1 / 2) * ε) ^ 2 / 2) =
        Real.exp (γ * (γ - 1) * ε ^ 2 / 2) * Real.cosh (ε / 2) := by
      rw [mul_assoc, ← Real.exp_add, mul_comm]; congr 1; congr 1; ring
    linarith
  rw [InformationTheory.renyiDiv_gaussianReal_same_var 0 ε one_ne_zero hγ0,
    InformationTheory.renyiDiv_ofReal hγ0 hγ.ne', hhell]
  simp only [NNReal.coe_one, zero_sub, neg_sq, mul_one]
  have hratio_pos : 0 < Real.cosh ((γ - 1 / 2) * ε) / Real.cosh (ε / 2) :=
    div_pos (Real.cosh_pos _) (Real.cosh_pos _)
  have hlog_eq : ENNReal.log (ENNReal.ofReal (Real.cosh ((γ - 1 / 2) * ε) / Real.cosh (ε / 2))) =
      (Real.log (Real.cosh ((γ - 1 / 2) * ε) / Real.cosh (ε / 2)) : EReal) := by
    rw [← EReal.expOrderIso.symm_apply_apply
      (Real.log (Real.cosh ((γ - 1 / 2) * ε) / Real.cosh (ε / 2)) : EReal),
      EReal.expOrderIso_symm, ENNReal.logOrderIso_apply]
    congr 1
    rw [EReal.expOrderIso_apply, EReal.exp_coe, Real.exp_log hratio_pos]
  have hcoe_gauss : ((ENNReal.ofReal (γ * ε ^ 2 / 2) : ℝ≥0∞) : EReal) =
      ((γ * ε ^ 2 / 2 : ℝ) : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]
  rw [hlog_eq, ← EReal.coe_mul, ereal_toENNReal_le_iff, hcoe_gauss, EReal.coe_le_coe_iff]
  have hlog_le := (Real.log_le_iff_le_exp hratio_pos).mpr hcosh_le
  have hm := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr (sub_pos.mpr hγ).le)
  have hr : (γ - 1)⁻¹ * (γ * (γ - 1) * ε ^ 2 / 2) = γ * ε ^ 2 / 2 := by
    field_simp [(sub_pos.mpr hγ).ne']
  linarith

/-- **Gaussian–Bernoulli Post-Processing Separation for Rényi Divergences**: there exists
$\epsilon > 0$ such that $D_\gamma(\mathcal{N}(0, 1) \Vert \mathcal{N}(\epsilon, 1)) \ge
D_\gamma(P_\epsilon \Vert Q_\epsilon)$ holds for **all** $\gamma > 1$, yet
$\mathrm{TV}(\mathcal{N}(0, 1), \mathcal{N}(\epsilon, 1)) < \mathrm{TV}(P_\epsilon, Q_\epsilon)$
(and hence $T(\mathcal{N}(0, 1), \mathcal{N}(\epsilon, 1)) \not\le T(P_\epsilon, Q_\epsilon)$). -/
theorem exists_pos_renyiDiv_ge_and_statTV_lt :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ γ : ℝ, 1 < γ →
        InformationTheory.renyiDiv (ENNReal.ofReal γ)
          (bernoulliLogisticPos ε) (bernoulliLogisticNeg ε) ≤
        InformationTheory.renyiDiv (ENNReal.ofReal γ)
          (gaussianReal 0 1) (gaussianReal ε 1)) ∧
      statTV (gaussianReal 0 1) (gaussianReal ε 1) <
        statTV (bernoulliLogisticPos ε) (bernoulliLogisticNeg ε) ∧
      MeasureTheory.tvDist (gaussianReal 0 1) (gaussianReal ε 1) <
        MeasureTheory.tvDist (bernoulliLogisticPos ε) (bernoulliLogisticNeg ε) ∧
      ¬ (tradeOff (gaussianReal 0 1) (gaussianReal ε 1) ≤
        tradeOff (bernoulliLogisticPos ε) (bernoulliLogisticNeg ε)) := by
  refine ⟨1, zero_lt_one, fun γ hγ ↦ renyiDiv_bernoulliLogistic_le_gaussianReal zero_lt_one hγ, ?_⟩
  have hden : 0 < 1 + Real.exp 1 := by linarith [Real.exp_pos 1]
  have hbern_lb : (Real.exp 1 - 1) / (1 + Real.exp 1) ≤
      statTV (bernoulliLogisticPos 1) (bernoulliLogisticNeg 1) := by
    have hle := measureReal_sub_le_statTV (bernoulliLogisticPos 1) (bernoulliLogisticNeg 1)
      (measurableSet_singleton (1 : ℝ))
    have hP1 : (bernoulliLogisticPos 1).real {1} = Real.exp 1 / (1 + Real.exp 1) := by
      rw [measureReal_def, bernoulliLogisticPos_def]
      simp [ENNReal.toReal_ofReal (div_nonneg (Real.exp_nonneg 1) hden.le)]
    have hQ1 : (bernoulliLogisticNeg 1).real {1} = 1 / (1 + Real.exp 1) := by
      rw [measureReal_def, bernoulliLogisticNeg_def]; simp [hden.le]
    rw [hP1, hQ1, ← sub_div] at hle; exact hle
  have hbern_gt : 9 / 20 < (Real.exp 1 - 1) / (1 + Real.exp 1) := by
    rw [div_lt_div_iff₀ (by norm_num) hden]
    linarith [Real.exp_one_gt_d9]
  let P0 := gaussianReal 0 1
  let P1 := gaussianReal 1 1
  have hgauss_ub : statTV P0 P1 ≤ 1 / Real.sqrt (2 * Real.pi) := by
    rw [statTV_eq_sSup_sub]
    have hne : ((fun A ↦ P0.real A - P1.real A) '' {A | MeasurableSet A}).Nonempty :=
      ⟨P0.real ∅ - P1.real ∅, ⟨∅, by simp, rfl⟩⟩
    refine csSup_le hne ?_
    rintro _ ⟨A, hA, rfl⟩
    have hint0 : IntegrableOn (gaussianPDFReal 0 1) A volume :=
      (integrable_gaussianPDFReal 0 1).integrableOn
    have hint1 : IntegrableOn (gaussianPDFReal 1 1) A volume :=
      (integrable_gaussianPDFReal 1 1).integrableOn
    have hA_eq : P0.real A - P1.real A =
        ∫ x in A, (gaussianPDFReal 0 1 x - gaussianPDFReal 1 1 x) := by
      dsimp only [P0, P1]
      rw [measureReal_def, measureReal_def,
        gaussianReal_apply_eq_integral 0 one_ne_zero A,
        gaussianReal_apply_eq_integral 1 one_ne_zero A,
        ENNReal.toReal_ofReal (setIntegral_nonneg hA fun x _ ↦ gaussianPDFReal_nonneg 0 1 x),
        ENNReal.toReal_ofReal (setIntegral_nonneg hA fun x _ ↦ gaussianPDFReal_nonneg 1 1 x),
        integral_sub hint0 hint1]
    have hle_Iic : ∫ x in A, (gaussianPDFReal 0 1 x - gaussianPDFReal 1 1 x) ≤
        ∫ x in Set.Iic (1 / 2 : ℝ), (gaussianPDFReal 0 1 x - gaussianPDFReal 1 1 x) := by
      rw [← integral_indicator hA, ← integral_indicator measurableSet_Iic]
      refine integral_mono
        (((integrable_gaussianPDFReal 0 1).sub (integrable_gaussianPDFReal 1 1)).indicator hA)
        (((integrable_gaussianPDFReal 0 1).sub (integrable_gaussianPDFReal 1 1)).indicator
          measurableSet_Iic) fun x ↦ ?_
      by_cases hx : x ≤ 1 / 2
      · have hge : gaussianPDFReal 1 1 x ≤ gaussianPDFReal 0 1 x := by
          rw [gaussianPDFReal_def, gaussianPDFReal_def]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          simp only [NNReal.coe_one, mul_one]; linarith
        rw [indicator_of_mem (mem_Iic.mpr hx)]
        by_cases hxA : x ∈ A
        · rw [indicator_of_mem hxA]
        · rw [indicator_of_notMem hxA]; linarith
      · push Not at hx
        have hle' : gaussianPDFReal 0 1 x ≤ gaussianPDFReal 1 1 x := by
          rw [gaussianPDFReal_def, gaussianPDFReal_def]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          simp only [NNReal.coe_one, mul_one]; linarith
        rw [indicator_of_notMem (show x ∉ Set.Iic (1 / 2 : ℝ) from not_le.mpr hx)]
        by_cases hxA : x ∈ A
        · rw [indicator_of_mem hxA]; linarith
        · rw [indicator_of_notMem hxA]
    have hIic_diff : ∫ x in Set.Iic (1 / 2 : ℝ), (gaussianPDFReal 0 1 x - gaussianPDFReal 1 1 x) =
        P0.real (Set.Ioc (-1 / 2) (1 / 2)) := by
      have hi0 : IntegrableOn (gaussianPDFReal 0 1) (Set.Iic (1 / 2)) volume :=
        (integrable_gaussianPDFReal 0 1).integrableOn
      have hi1 : IntegrableOn (gaussianPDFReal 1 1) (Set.Iic (1 / 2)) volume :=
        (integrable_gaussianPDFReal 1 1).integrableOn
      have hp0_eq : ∫ x in Set.Iic (1 / 2 : ℝ), gaussianPDFReal 0 1 x =
          P0.real (Set.Iic (1 / 2)) := by
        dsimp only [P0]; rw [measureReal_def,
          gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Iic (1 / 2)),
          ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun x _ ↦
            gaussianPDFReal_nonneg 0 1 x)]
      have hp1_eq : ∫ x in Set.Iic (1 / 2 : ℝ), gaussianPDFReal 1 1 x =
          P1.real (Set.Iic (1 / 2)) := by
        dsimp only [P1]; rw [measureReal_def,
          gaussianReal_apply_eq_integral 1 one_ne_zero (Set.Iic (1 / 2)),
          ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun x _ ↦
            gaussianPDFReal_nonneg 1 1 x)]
      have hshift : P1.real (Set.Iic (1 / 2)) = P0.real (Set.Iic (-1 / 2)) := by
        have hmap : P1 = P0.map (fun x : ℝ ↦ x + 1) := by
          dsimp [P0, P1]; rw [gaussianReal_map_add_const, zero_add]
        rw [hmap, measureReal_def,
          Measure.map_apply (measurable_add_const (1 : ℝ)) measurableSet_Iic, measureReal_def]
        congr 2; ext x; simp only [mem_preimage, mem_Iic]; constructor <;> intro h <;> linarith
      have hunion : Set.Iic (1 / 2 : ℝ) = Set.Iic (-1 / 2) ∪ Set.Ioc (-1 / 2) (1 / 2) :=
        (Iic_union_Ioc_eq_Iic (by norm_num)).symm
      rw [integral_sub hi0 hi1, hp0_eq, hp1_eq, hshift, hunion,
        measureReal_union (disjoint_left.mpr fun x (hx1 : x ≤ -1 / 2)
          (hx2 : -1 / 2 < x ∧ x ≤ 1 / 2) ↦ hx2.1.not_ge hx1) measurableSet_Ioc]
      ring
    have hIoc_ub : P0.real (Set.Ioc (-1 / 2) (1 / 2)) ≤ 1 / Real.sqrt (2 * Real.pi) := by
      have hi : IntegrableOn (gaussianPDFReal 0 1) (Set.Ioc (-1 / 2) (1 / 2)) volume :=
        (integrable_gaussianPDFReal 0 1).integrableOn
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹)
          (Set.Ioc (-1 / 2) (1 / 2)) volume := integrableOn_const (hs := by simp)
      have hp0_eq : P0.real (Set.Ioc (-1 / 2) (1 / 2)) =
          ∫ x in Set.Ioc (-1 / 2) (1 / 2), gaussianPDFReal 0 1 x := by
        dsimp only [P0]; rw [measureReal_def,
          gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Ioc (-1 / 2) (1 / 2)),
          ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun x _ ↦
            gaussianPDFReal_nonneg 0 1 x)]
      rw [hp0_eq]
      refine (integral_mono hi hconst_int fun x ↦ ?_).trans_eq ?_
      · rw [gaussianPDFReal_def]
        simp only [NNReal.coe_one, mul_one]
        refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
        nlinarith [sq_nonneg x]
      · rw [setIntegral_const, measureReal_def, Real.volume_Ioc]
        norm_num [ENNReal.toReal_ofReal]
    exact (hA_eq.trans_le (hle_Iic.trans_eq hIic_diff)).trans hIoc_ub
  have hgauss_lt : 1 / Real.sqrt (2 * Real.pi) < 9 / 20 := by
    have hsq : (20 / 9 : ℝ) ^ 2 < 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hsqrt_gt : 20 / 9 < Real.sqrt (2 * Real.pi) :=
      (Real.lt_sqrt (by norm_num)).mpr hsq
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hstat_lt : statTV P0 P1 < statTV (bernoulliLogisticPos 1) (bernoulliLogisticNeg 1) :=
    ((hgauss_ub.trans_lt hgauss_lt).trans hbern_gt).trans_le hbern_lb
  have htv_lt : MeasureTheory.tvDist P0 P1 <
      MeasureTheory.tvDist (bernoulliLogisticPos 1) (bernoulliLogisticNeg 1) := by
    rw [tvDist_eq_two_mul_statTV, tvDist_eq_two_mul_statTV]; linarith
  refine ⟨hstat_lt, htv_lt, fun hle ↦ hstat_lt.not_ge (statTV_le_of_tradeOff_le hle)⟩

end RenyiDifferentialPrivacy

end Papers.arxiv_2409_09558
