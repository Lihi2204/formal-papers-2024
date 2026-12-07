module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Clerico, "Optimal e-value testing
   for properly constrained hypotheses", arXiv:2412.21125, https://arxiv.org/abs/2412.21125.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2412_21125.BoundedMean

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Papers.arxiv_2412_21125.LooselyConstrained

/-!
# Mean Estimation for Heavy-Tailed Distributions

This module formalizes Subsection 10.2 (`sec:heavy`, `main.tex:594–608`) from Eugenio Clerico,
*Optimal e-value testing for properly constrained hypotheses* (`arXiv:2412.21125v3`), under
standard Lean axioms:

- 1D second-moment heavy-tailed mean hypotheses `secondMomentHyp μ` on `ℝ¹`, automatic
  first-moment integrability (`secondMomentHyp_subset_probL1`), `|μ| ≤ 1` necessity
  (`abs_le_one_of_mem_secondMomentHyp`), and boundary Dirac singletons `secondMomentHyp_one` /
  `secondMomentHyp_neg_one`.
- Proper loose constraint structure (`heavyTight1D`, `heavySlack1D`,
  `isProperLooseConstraintPair_heavyTail1D`, `isProperlyLooselyConstrained_heavyTail1D`),
  the convex elliptical parameter set `heavyTailEllipse μ` (`convex_heavyTailEllipse`), and the
  explicit 1D optimal e-class (`optimalEClass_heavyTail1D`).
- Anytime-valid 1D heavy-tailed confidence sequences (`heavyTailBoundarySet`,
  `heavyTailConfSet`, `heavyTailConfSeq_valid`, `heavyTailConfSeq_optimal_valid`) covering all
  means `μ⋆ ∈ [-1, 1]`.
- Multi-dimensional `(1 + ε)`-moment extensions on `ℝⁿ` (`main.tex:606`), both non-centered
  (`nonCenteredMomentHyp`, `nonCenteredMomentHyp_subset_probL1`,
  `norm_rpow_le_of_mem_nonCenteredMomentHyp`, `heavyTightND`, `nonCenteredSlackND`,
  `isProperLooseConstraintPair_nonCenteredMoment`, `optimalEClass_nonCenteredMoment`) and
  centered (`centeredMomentHyp`, `centeredMomentHyp_subset_probL1`, `centeredSlackND`,
  `isProperLooseConstraintPair_centeredMoment`, `optimalEClass_centeredMoment`).

## Main declarations

- `Papers.«arxiv-2412.21125».secondMomentHyp`,
  `Papers.«arxiv-2412.21125».secondMomentHyp_subset_probL1`,
  `Papers.«arxiv-2412.21125».abs_le_one_of_mem_secondMomentHyp`
- `Papers.«arxiv-2412.21125».secondMomentHyp_one`,
  `Papers.«arxiv-2412.21125».secondMomentHyp_neg_one`
- `Papers.«arxiv-2412.21125».heavyTight1D`, `Papers.«arxiv-2412.21125».heavySlack1D`,
  `Papers.«arxiv-2412.21125».isProperLooseConstraintPair_heavyTail1D`,
  `Papers.«arxiv-2412.21125».isProperlyLooselyConstrained_heavyTail1D`
- `Papers.«arxiv-2412.21125».heavyTailEllipse`,
  `Papers.«arxiv-2412.21125».convex_heavyTailEllipse`,
  `Papers.«arxiv-2412.21125».optimalEClass_heavyTail1D`
- `Papers.«arxiv-2412.21125».heavyTailBoundarySet`,
  `Papers.«arxiv-2412.21125».heavyTailConfSet`,
  `Papers.«arxiv-2412.21125».heavyTailConfSeq_valid`,
  `Papers.«arxiv-2412.21125».heavyTailConfSeq_optimal_valid`
- `Papers.«arxiv-2412.21125».nonCenteredMomentHyp`,
  `Papers.«arxiv-2412.21125».nonCenteredMomentHyp_subset_probL1`,
  `Papers.«arxiv-2412.21125».norm_rpow_le_of_mem_nonCenteredMomentHyp`,
  `Papers.«arxiv-2412.21125».heavyTightND`, `Papers.«arxiv-2412.21125».nonCenteredSlackND`,
  `Papers.«arxiv-2412.21125».isProperLooseConstraintPair_nonCenteredMoment`,
  `Papers.«arxiv-2412.21125».optimalEClass_nonCenteredMoment`
- `Papers.«arxiv-2412.21125».centeredMomentHyp`,
  `Papers.«arxiv-2412.21125».centeredMomentHyp_subset_probL1`,
  `Papers.«arxiv-2412.21125».centeredSlackND`,
  `Papers.«arxiv-2412.21125».isProperLooseConstraintPair_centeredMoment`,
  `Papers.«arxiv-2412.21125».optimalEClass_centeredMoment`

## Source correspondence

- Subsection 10.2 (`sec:heavy`, `main.tex:594–608`): all declarations formalize the 1D
  second-moment hypothesis, boundary singletons, ellipse optimal e-class, anytime-valid
  confidence sequence, and `(1 + ε)`-moment `ℝⁿ` extensions.
-/

public section

namespace Papers.arxiv_2412_21125

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Univ (n : ℕ) := (Set.univ : Set (Euc n))

/-! ### Private integration, Dirac, and moment-to-loose helpers -/

private lemma mem_probSpace_univ {n : ℕ} (P : ProbabilityMeasure (Euc n)) :
    P ∈ probSpace (Univ n) :=
  mem_probSpace_iff.mpr (subset_univ _)

private lemma isProb_subMeasure_univ {n : ℕ} (P : ProbabilityMeasure (Euc n)) :
    IsProbabilityMeasure (subMeasure (Univ n) P) :=
  isProbabilityMeasure_subMeasure isClosed_univ (mem_probSpace_univ P)

private noncomputable def coordCLM {m : ℕ} (i : Fin m) : Euc m →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.single i (1 : ℝ))

private lemma coordCLM_apply {m : ℕ} (i : Fin m) (v : Euc m) : coordCLM i v = v i := by
  simp [coordCLM, EuclideanSpace.inner_single_left]

private lemma expectReal_le_of_expectENN_le {n : ℕ} (P : ProbabilityMeasure (Euc n))
    {f : ↥(Univ n) → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x) {B : ℝ} (hB : 0 ≤ B)
    (hle : expectENN (Univ n) P f ≤ ENNReal.ofReal B) :
    Integrable f (subMeasure (Univ n) P) ∧ expectReal (Univ n) P f ≤ B := by
  have henorm : ∀ x, ‖f x‖ₑ = ENNReal.ofReal (f x) := fun x ↦ by
    rw [eNorm_eq_nnNorm, Real.nnNorm_of_nonneg (hf_nn x), ENNReal.ofReal_eq_coe_nnreal (hf_nn x)]
  have hfin : HasFiniteIntegral f (subMeasure (Univ n) P) := by
    rw [HasFiniteIntegral]
    simpa [expectENN_apply, henorm] using hle.trans_lt ENNReal.ofReal_lt_top
  have hint : Integrable f (subMeasure (Univ n) P) := ⟨hf_cont.aestronglyMeasurable, hfin⟩
  rw [expectENN_apply, ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hf_nn),
    ← expectReal_apply] at hle
  exact ⟨hint, (ENNReal.ofReal_le_ofReal_iff hB).mp hle⟩

private lemma expectENN_diracProb_univ {n : ℕ} (p : Euc n) (f : ↥(Univ n) → ℝ) :
    expectENN (Univ n) (diracProb p) f = ENNReal.ofReal (f ⟨p, trivial⟩) := by
  rw [expectENN_apply, subMeasure_diracProb isClosed_univ ⟨p, trivial⟩, lintegral_dirac]

private lemma expectReal_diracProb_univ {n : ℕ} (p : Euc n) (f : ↥(Univ n) → ℝ) :
    expectReal (Univ n) (diracProb p) f = f ⟨p, trivial⟩ := by
  rw [expectReal_apply, subMeasure_diracProb isClosed_univ ⟨p, trivial⟩, integral_dirac]

private lemma expectVec_diracProb_univ {n m : ℕ} (p : Euc n) (Φ : ↥(Univ n) → Euc m) :
    expectVec (Univ n) (diracProb p) Φ = Φ ⟨p, trivial⟩ := by
  rw [expectVec_apply, subMeasure_diracProb isClosed_univ ⟨p, trivial⟩, integral_dirac]

private lemma expectVec_apply_coord_univ {n m : ℕ} (P : ProbabilityMeasure (Euc n))
    {Φ : ↥(Univ n) → Euc m} (hint : Integrable Φ (subMeasure (Univ n) P)) (i : Fin m) :
    expectVec (Univ n) P Φ i = expectReal (Univ n) P (fun x ↦ Φ x i) := by
  rw [expectVec_apply, expectReal_apply, ← coordCLM_apply i]
  simpa [coordCLM_apply] using ((coordCLM i).integral_comp_comm hint).symm

private lemma integrable_toLp_fin1 {n : ℕ} {μ : Measure ↥(Univ n)}
    {f : ↥(Univ n) → ℝ} (hf : Integrable f μ) :
    Integrable (fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ f x) μ := by
  have heq : (fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ f x) =
      fun x ↦ f x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext x i; fin_cases i; simp
  rw [heq]
  exact hf.smul_const _

private lemma diracProb_eq_of_measure_singleton_eq_one {n : ℕ} {P : ProbabilityMeasure (Euc n)}
    {p : Euc n} (hp : (P : Measure (Euc n)) {p} = 1) : P = diracProb p := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_diracProb]
  ext s hs
  by_cases hps : p ∈ s
  · have hle : (1 : ℝ≥0∞) ≤ (P : Measure (Euc n)) s :=
      hp ▸ measure_mono (singleton_subset_iff.mpr hps)
    rw [le_antisymm prob_le_one hle, Measure.dirac_apply' _ hs, indicator_of_mem hps,
      Pi.one_apply]
  · have hpart := measure_add_measure_compl
      (μ := (P : Measure (Euc n))) (measurableSet_singleton p)
    rw [hp, measure_univ, add_comm] at hpart
    have hcompl : (P : Measure (Euc n)) {p}ᶜ = 0 :=
      (ENNReal.add_left_inj ENNReal.one_ne_top).mp (hpart.trans (zero_add 1).symm)
    rw [measure_mono_null (subset_compl_singleton_iff.mpr hps) hcompl,
      Measure.dirac_apply' _ hs, indicator_of_notMem hps]

private lemma mem_probL1_of_expectENN_bound {n : ℕ} {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    {P : ProbabilityMeasure (Euc n)} {ψ : ↥(Univ n) → ℝ} (hψ_m : Measurable ψ)
    (hψ_nn : ∀ x, 0 ≤ ψ x) (hle : ∀ x, l1Norm x.1 ≤ C + D * ψ x)
    (hlt : expectENN (Univ n) P ψ < ⊤) : P ∈ probL1 (Univ n) := by
  have _ := isProb_subMeasure_univ P
  rw [mem_probL1_iff, mem_probPhi_iff]
  refine ⟨mem_probSpace_univ P, ?_⟩
  have hpt : ∀ x : ↥(Univ n),
      ENNReal.ofReal (l1Norm x.1) ≤ ENNReal.ofReal C + ENNReal.ofReal D * ENNReal.ofReal (ψ x) :=
    fun x ↦ by
      calc
        ENNReal.ofReal (l1Norm x.1) ≤ ENNReal.ofReal (C + D * ψ x) :=
          ENNReal.ofReal_le_ofReal (hle x)
        _ = ENNReal.ofReal C + ENNReal.ofReal D * ENNReal.ofReal (ψ x) := by
          rw [ENNReal.ofReal_add hC (mul_nonneg hD (hψ_nn x)), ENNReal.ofReal_mul hD]
  have hmeas2 : Measurable fun x : ↥(Univ n) ↦ ENNReal.ofReal (ψ x) :=
    ENNReal.measurable_ofReal.comp hψ_m
  have hbound : expectENN (Univ n) P (fun x ↦ l1Norm x.1) ≤
      ENNReal.ofReal C + ENNReal.ofReal D * expectENN (Univ n) P ψ := by
    rw [expectENN_apply]
    calc
      ∫⁻ x, ENNReal.ofReal (l1Norm x.1) ∂(subMeasure (Univ n) P)
        ≤ ∫⁻ x, ENNReal.ofReal C + ENNReal.ofReal D * ENNReal.ofReal (ψ x)
            ∂(subMeasure (Univ n) P) := lintegral_mono hpt
      _ = ∫⁻ _, ENNReal.ofReal C ∂(subMeasure (Univ n) P) +
            ∫⁻ x, ENNReal.ofReal D * ENNReal.ofReal (ψ x) ∂(subMeasure (Univ n) P) :=
          lintegral_add_left measurable_const _
      _ = ENNReal.ofReal C + ENNReal.ofReal D * expectENN (Univ n) P ψ := by
          rw [lintegral_const, measure_univ, mul_one, lintegral_const_mul _ hmeas2,
            expectENN_apply]
  exact hbound.trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt⟩)

/-! ### 1D Second-Moment Heavy-Tailed Mean (`sec:heavy`, `main.tex:594–604`) -/

/-- The 1D heavy-tailed fixed-mean hypothesis
`ℋ_μ = {P ∈ 𝒫_ℝ | ⟨P, X²⟩ ≤ 1, ⟨P, X⟩ = μ}`. -/
def secondMomentHyp (μ : ℝ) : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :=
  {P | expectENN (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) P (fun x ↦ (x.1 0) ^ 2) ≤ 1 ∧
    expectReal (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) P (fun x ↦ x.1 0) = μ}

/-- Unfolding identity for `secondMomentHyp`. -/
theorem secondMomentHyp_def (μ : ℝ) :
    secondMomentHyp μ =
      {P | expectENN (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) P (fun x ↦ (x.1 0) ^ 2) ≤ 1 ∧
        expectReal (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) P (fun x ↦ x.1 0) = μ} := by rfl

/-- Membership characterization for `secondMomentHyp`. -/
@[simp, grind =]
theorem mem_secondMomentHyp_iff {μ : ℝ}
    {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))} :
    P ∈ secondMomentHyp μ ↔
      expectENN (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) P (fun x ↦ (x.1 0) ^ 2) ≤ 1 ∧
        expectReal (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) P (fun x ↦ x.1 0) = μ := by rfl

/-- Finite second moment `⟨P, X²⟩ ≤ 1` automatically implies finite first moment (`P ∈ 𝒫_1`,
`main.tex:596`). -/
theorem secondMomentHyp_subset_probL1
    {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))}
    (hP : expectENN (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) P (fun x ↦ (x.1 0) ^ 2) ≤ 1) :
    P ∈ probL1 (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) := by
  refine mem_probL1_of_expectENN_bound zero_le_one zero_le_one
    (by fun_prop) (fun _ ↦ sq_nonneg _) (fun x ↦ ?_) (hP.trans_lt ENNReal.one_lt_top)
  have hl1 : l1Norm x.1 = |x.1 0| := by simp [l1Norm_apply]
  rw [hl1, one_mul]
  by_cases h1 : |x.1 0| ≤ 1
  · linarith [sq_nonneg (x.1 0)]
  · have hlt1 : 1 < |x.1 0| := lt_of_not_ge h1
    nlinarith [sq_abs (x.1 0)]

private lemma diracProb_mem_secondMomentHyp {μ : ℝ} (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) :
    diracProb (EuclideanSpace.single (0 : Fin 1) μ) ∈ secondMomentHyp μ := by
  rw [mem_secondMomentHyp_iff, expectENN_diracProb_univ, expectReal_diracProb_univ]
  have hsq : μ ^ 2 ≤ 1 := by nlinarith [hμ.1, hμ.2]
  exact ⟨by simpa using ENNReal.ofReal_le_ofReal hsq, by simp⟩

private lemma secondMoment_sq_sub_integral {μ c : ℝ} {P : ProbabilityMeasure (Euc 1)}
    (hP : P ∈ secondMomentHyp μ) :
    Integrable (fun x : ↥(Univ 1) ↦ (x.1 0 - c) ^ 2) (subMeasure (Univ 1) P) ∧
      ∫ x, (x.1 0 - c) ^ 2 ∂(subMeasure (Univ 1) P) ≤ 1 - 2 * c * μ + c ^ 2 := by
  have _ := isProb_subMeasure_univ P
  obtain ⟨h2, h1⟩ := mem_secondMomentHyp_iff.mp hP
  have h2_cont : Continuous fun x : ↥(Univ 1) ↦ (x.1 0) ^ 2 := by fun_prop
  obtain ⟨hint2, hexp2⟩ := expectReal_le_of_expectENN_le P h2_cont (fun _ ↦ sq_nonneg _)
    zero_le_one (h2.trans_eq ENNReal.ofReal_one.symm)
  have hint_coe : Integrable (fun x : ↥(Univ 1) ↦ x.1) (subMeasure (Univ 1) P) :=
    (mem_probL1_iff_integrable.mp (secondMomentHyp_subset_probL1 h2)).2
  have hint1 : Integrable (fun x : ↥(Univ 1) ↦ x.1 0) (subMeasure (Univ 1) P) := by
    simpa [coordCLM_apply] using (coordCLM 0).integrable_comp hint_coe
  have hint_mul : Integrable (fun x : ↥(Univ 1) ↦ 2 * c * x.1 0) (subMeasure (Univ 1) P) :=
    hint1.const_mul (2 * c)
  have hint_sub : Integrable (fun x : ↥(Univ 1) ↦ (x.1 0) ^ 2 - 2 * c * x.1 0)
      (subMeasure (Univ 1) P) := hint2.sub hint_mul
  have hint_c2 : Integrable (fun _ : ↥(Univ 1) ↦ c ^ 2) (subMeasure (Univ 1) P) :=
    integrable_const _
  have hg_eq : (fun x : ↥(Univ 1) ↦ (x.1 0 - c) ^ 2) =
      fun x ↦ (x.1 0) ^ 2 - 2 * c * x.1 0 + c ^ 2 := by ext x; ring
  have hint_g : Integrable (fun x : ↥(Univ 1) ↦ (x.1 0 - c) ^ 2) (subMeasure (Univ 1) P) := by
    rw [hg_eq]; exact hint_sub.add hint_c2
  refine ⟨hint_g, ?_⟩
  rw [hg_eq, integral_add hint_sub hint_c2, integral_sub hint2 hint_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul, ← expectReal_apply, ← expectReal_apply, h1]
  linarith [hexp2]

/-- Any distribution `P ∈ secondMomentHyp μ` has mean `μ ∈ [-1, 1]` (`main.tex:595`). -/
theorem abs_le_one_of_mem_secondMomentHyp {μ : ℝ}
    {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))} (hP : P ∈ secondMomentHyp μ) :
    μ ∈ Set.Icc (-1 : ℝ) 1 := by
  have _ := isProb_subMeasure_univ P
  obtain ⟨_, hle⟩ := secondMoment_sq_sub_integral (c := μ) hP
  have hnn : 0 ≤ ∫ x, (x.1 0 - μ) ^ 2 ∂(subMeasure (Univ 1) P) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hsq : μ ^ 2 ≤ 1 := by linarith
  exact ⟨by nlinarith, by nlinarith⟩

private lemma secondMomentHyp_boundary {c : ℝ} (hc : c ^ 2 = 1) :
    secondMomentHyp c = {diracProb (EuclideanSpace.single (0 : Fin 1) c)} := by
  have hc_Icc : c ∈ Set.Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  ext P
  rw [mem_singleton_iff]
  refine ⟨fun hP ↦ ?_, fun hP ↦ hP ▸ diracProb_mem_secondMomentHyp hc_Icc⟩
  have _ := isProb_subMeasure_univ P
  obtain ⟨hint_g, hle⟩ := secondMoment_sq_sub_integral (c := c) hP
  have hg_zero : ∫ x, (x.1 0 - c) ^ 2 ∂(subMeasure (Univ 1) P) = 0 :=
    le_antisymm (by linarith [hc, hle]) (integral_nonneg fun _ ↦ sq_nonneg _)
  let x₀ : ↥(Univ 1) := ⟨EuclideanSpace.single (0 : Fin 1) c, trivial⟩
  have hae : ∀ᵐ x ∂(subMeasure (Univ 1) P), x = x₀ := by
    have hae0 := (integral_eq_zero_iff_of_nonneg
      (fun x : ↥(Univ 1) ↦ sq_nonneg (x.1 0 - c)) hint_g).mp hg_zero
    filter_upwards [hae0] with x hx
    ext i; fin_cases i
    simp [x₀, sub_eq_zero.mp (sq_eq_zero_iff.mp hx)]
  have hcompl : (subMeasure (Univ 1) P) {x₀}ᶜ = 0 := ae_iff.mp hae
  have hpart := measure_add_measure_compl
    (μ := subMeasure (Univ 1) P) (measurableSet_singleton x₀)
  rw [hcompl, add_zero, measure_univ, subMeasure_singleton isClosed_univ P x₀] at hpart
  exact diracProb_eq_of_measure_singleton_eq_one hpart

/-- At `μ = 1`, `secondMomentHyp 1` consists solely of the Dirac mass at `1` (`main.tex:596`). -/
theorem secondMomentHyp_one :
    secondMomentHyp 1 = {diracProb (EuclideanSpace.single (0 : Fin 1) 1)} :=
  secondMomentHyp_boundary (by norm_num)

/-- At `μ = -1`, `secondMomentHyp (-1)` consists solely of the Dirac mass at `-1`
(`main.tex:596`). -/
theorem secondMomentHyp_neg_one :
    secondMomentHyp (-1) = {diracProb (EuclideanSpace.single (0 : Fin 1) (-1))} :=
  secondMomentHyp_boundary (by norm_num)

/-- The 1D tight mean constraint `Φ'_μ(x) = μ - x` (`main.tex:596`). -/
def heavyTight1D (μ : ℝ) :
    ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1))) → EuclideanSpace ℝ (Fin 1) :=
  fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ μ - x.1 0

/-- Unfolding identity for `heavyTight1D`. -/
theorem heavyTight1D_def (μ : ℝ) :
    heavyTight1D μ = fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ μ - x.1 0 := by rfl

/-- Pointwise evaluation of `heavyTight1D`. -/
@[simp, grind =]
theorem heavyTight1D_apply (μ : ℝ)
    (x : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1)))) :
    heavyTight1D μ x = WithLp.toLp 2 fun _ : Fin 1 ↦ μ - x.1 0 := by rfl

/-- The 1D slack second-moment constraint `Φ''(x) = 1 - x²` (`main.tex:596`). -/
def heavySlack1D :
    ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1))) → EuclideanSpace ℝ (Fin 1) :=
  fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ 1 - (x.1 0) ^ 2

/-- Unfolding identity for `heavySlack1D`. -/
theorem heavySlack1D_def :
    heavySlack1D = fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ 1 - (x.1 0) ^ 2 := by rfl

/-- Pointwise evaluation of `heavySlack1D`. -/
@[simp, grind =]
theorem heavySlack1D_apply (x : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1)))) :
    heavySlack1D x = WithLp.toLp 2 fun _ : Fin 1 ↦ 1 - (x.1 0) ^ 2 := by rfl

private lemma continuous_heavyTight1D (μ : ℝ) : Continuous (heavyTight1D μ) := by
  rw [heavyTight1D_def]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
    continuous_const.sub ((PiLp.continuous_apply 2 _ (0 : Fin 1)).comp continuous_subtype_val))

private lemma continuous_heavySlack1D : Continuous heavySlack1D := by
  rw [heavySlack1D_def]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_const.sub
    (((PiLp.continuous_apply 2 _ (0 : Fin 1)).comp continuous_subtype_val).pow 2))

private lemma momentHyp_eq_loose {n : ℕ} {B : ℝ} (hB : 0 ≤ B) (μ : Euc n)
    {ψ : ↥(Univ n) → ℝ} (hψ_cont : Continuous ψ) (hψ_nn : ∀ x, 0 ≤ ψ x)
    (hsub : ∀ P : ProbabilityMeasure (Euc n),
      expectENN (Univ n) P ψ ≤ ENNReal.ofReal B → P ∈ probL1 (Univ n)) :
    {P : ProbabilityMeasure (Euc n) |
        expectENN (Univ n) P ψ ≤ ENNReal.ofReal B ∧
          expectVec (Univ n) P (fun x ↦ x.1) = μ} =
      {P ∈ probPhi (Univ n) (fun x : ↥(Univ n) ↦ μ - x.1) ∩
          probPhi (Univ n) (fun x : ↥(Univ n) ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ B - ψ x) |
        expectVec (Univ n) P (fun x : ↥(Univ n) ↦ μ - x.1) = 0 ∧
          ∀ j : Fin 1, 0 ≤ expectVec (Univ n) P
            (fun x : ↥(Univ n) ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ B - ψ x) j} := by
  let tight : ↥(Univ n) → Euc n := fun x ↦ μ - x.1
  let slack : ↥(Univ n) → Euc 1 := fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ B - ψ x
  have htc : Continuous tight := continuous_const.sub continuous_subtype_val
  have hsc : Continuous slack :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_const.sub hψ_cont)
  ext P
  have _ := isProb_subMeasure_univ P
  rw [mem_ofPred_eq, mem_ofPred_eq, mem_inter_iff,
    mem_probPhi_iff_integrable htc.measurable, mem_probPhi_iff_integrable hsc.measurable]
  refine ⟨fun ⟨h2, h1⟩ ↦ ?_, fun ⟨⟨⟨_, hint_t⟩, ⟨_, hint_s⟩⟩, ht0, hs0⟩ ↦ ?_⟩
  · obtain ⟨hint2, hexp2⟩ := expectReal_le_of_expectENN_le P hψ_cont hψ_nn hB h2
    have hint_coe : Integrable (fun x : ↥(Univ n) ↦ x.1) (subMeasure (Univ n) P) :=
      (mem_probL1_iff_integrable.mp (hsub P h2)).2
    have hint_t' : Integrable tight (subMeasure (Univ n) P) := (integrable_const μ).sub hint_coe
    have hint_s' : Integrable slack (subMeasure (Univ n) P) :=
      integrable_toLp_fin1 ((integrable_const B).sub hint2)
    refine ⟨⟨⟨mem_probSpace_univ P, hint_t'⟩, ⟨mem_probSpace_univ P, hint_s'⟩⟩, ?_, ?_⟩
    · rw [expectVec_apply, integral_sub (integrable_const μ) hint_coe, integral_const,
        probReal_univ, one_smul, ← expectVec_apply, h1, sub_self]
    · intro j; fin_cases j
      rw [expectVec_apply_coord_univ P hint_s', expectReal_apply]
      have hsimp : (fun x : ↥(Univ n) ↦ slack x 0) = fun x ↦ B - ψ x := rfl
      rw [hsimp, integral_sub (integrable_const B) hint2, integral_const, probReal_univ, one_smul,
        ← expectReal_apply]
      linarith
  · have hint_coe : Integrable (fun x : ↥(Univ n) ↦ x.1) (subMeasure (Univ n) P) := by
      have heq : (fun x : ↥(Univ n) ↦ x.1) = fun x ↦ μ - tight x := by ext x; simp [tight]
      rw [heq]; exact (integrable_const μ).sub hint_t
    have hint_sub2 : Integrable (fun x : ↥(Univ n) ↦ B - ψ x) (subMeasure (Univ n) P) := by
      simpa [coordCLM_apply, slack] using (coordCLM 0).integrable_comp hint_s
    have hint2 : Integrable ψ (subMeasure (Univ n) P) := by
      have heq : ψ = fun x ↦ B - (B - ψ x) := by ext x; ring
      rw [heq]; exact (integrable_const B).sub hint_sub2
    have h1 : expectVec (Univ n) P (fun x ↦ x.1) = μ := by
      rw [expectVec_apply] at ht0 ⊢
      rw [integral_sub (integrable_const μ) hint_coe, integral_const, probReal_univ,
        one_smul] at ht0
      exact (sub_eq_zero.mp ht0).symm
    have h2_real : expectReal (Univ n) P ψ ≤ B := by
      have hs0' := hs0 0
      rw [expectVec_apply_coord_univ P hint_s, expectReal_apply] at hs0'
      have hsimp : (fun x : ↥(Univ n) ↦ slack x 0) = fun x ↦ B - ψ x := rfl
      rw [hsimp, integral_sub (integrable_const B) hint2, integral_const, probReal_univ, one_smul,
        ← expectReal_apply] at hs0'
      linarith
    have h2 : expectENN (Univ n) P ψ ≤ ENNReal.ofReal B := by
      rw [expectENN_apply,
        ← ofReal_integral_eq_lintegral_ofReal hint2 (Eventually.of_forall hψ_nn),
        ← expectReal_apply]
      exact ENNReal.ofReal_le_ofReal h2_real
    exact ⟨h2, h1⟩

private lemma secondMomentHyp_eq_loose (μ : ℝ) :
    secondMomentHyp μ =
      {P ∈ probPhi (Univ 1) (heavyTight1D μ) ∩ probPhi (Univ 1) heavySlack1D |
        expectVec (Univ 1) P (heavyTight1D μ) = 0 ∧
          ∀ j : Fin 1, 0 ≤ expectVec (Univ 1) P heavySlack1D j} := by
  let μ₁ : Euc 1 := EuclideanSpace.single (0 : Fin 1) μ
  have ht_eq : heavyTight1D μ = fun x : ↥(Univ 1) ↦ μ₁ - x.1 := by
    ext x i; fin_cases i; simp [heavyTight1D_apply, μ₁]
  have hs_eq : heavySlack1D = fun x : ↥(Univ 1) ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ 1 - (x.1 0) ^ 2 :=
    rfl
  have hset : secondMomentHyp μ =
      {P : ProbabilityMeasure (Euc 1) |
        expectENN (Univ 1) P (fun x ↦ (x.1 0) ^ 2) ≤ ENNReal.ofReal 1 ∧
          expectVec (Univ 1) P (fun x ↦ x.1) = μ₁} := by
    ext P
    have _ := isProb_subMeasure_univ P
    rw [mem_secondMomentHyp_iff, mem_ofPred_eq, ENNReal.ofReal_one]
    refine and_congr_right fun h2 ↦ ?_
    have hint : Integrable (fun x : ↥(Univ 1) ↦ x.1) (subMeasure (Univ 1) P) :=
      (mem_probL1_iff_integrable.mp (secondMomentHyp_subset_probL1 h2)).2
    refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
    · ext i; fin_cases i; rw [expectVec_apply_coord_univ P hint]; simpa [μ₁] using h1
    · have h0 := congr_arg (fun v : Euc 1 ↦ v 0) h1
      rw [expectVec_apply_coord_univ P hint] at h0
      simpa [μ₁] using h0
  rw [hset, ht_eq, hs_eq]
  exact momentHyp_eq_loose zero_le_one μ₁ (by fun_prop) (fun _ ↦ sq_nonneg _)
    (fun P hP ↦ secondMomentHyp_subset_probL1 (by simpa using hP))

/-- For every `μ ∈ (-1, 1)`, `(heavyTight1D μ, heavySlack1D)` is a proper loose constraint pair
for `secondMomentHyp μ` on `ℝ¹` (`main.tex:596–597`). -/
theorem isProperLooseConstraintPair_heavyTail1D {μ : ℝ} (hμ : μ ∈ Set.Ioo (-1 : ℝ) 1) :
    IsProperLooseConstraintPair (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
      (secondMomentHyp μ) (heavyTight1D μ) heavySlack1D := by
  have hhyp : IsHypothesis (Univ 1) (secondMomentHyp μ) :=
    isHypothesis_iff.mpr ⟨⟨diracProb (EuclideanSpace.single (0 : Fin 1) μ),
      diracProb_mem_secondMomentHyp (Set.Ioo_subset_Icc_self hμ)⟩, fun P _ ↦ mem_probSpace_univ P⟩
  have h0_int : (0 : Euc (1 + 1)) ∈ intrinsicInterior ℝ
      (convexHull ℝ (Set.range (pairConstraint (heavyTight1D μ) heavySlack1D))) := by
    apply interior_subset_intrinsicInterior
    rw [mem_interior_iff_mem_nhds]
    have hD_pos : 0 < 4 - μ ^ 2 := by nlinarith [hμ.1, hμ.2]
    have h1μ_pos : 0 < 1 - μ ^ 2 := by nlinarith [hμ.1, hμ.2]
    let r : ℝ := (1 - μ ^ 2) / 10
    refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 (by positivity : 0 < r)) fun u hu ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hu
    let u₀ : ℝ := u (Fin.castAdd 1 0)
    let u₁ : ℝ := u (Fin.natAdd 1 0)
    have hu₀ : |u₀| < r :=
      (PiLp.norm_apply_le u (Fin.castAdd 1 0)).trans_lt (by simpa [Real.norm_eq_abs] using hu)
    have hu₁ : |u₁| < r :=
      (PiLp.norm_apply_le u (Fin.natAdd 1 0)).trans_lt (by simpa [Real.norm_eq_abs] using hu)
    rw [abs_lt] at hu₀ hu₁
    let D : ℝ := 4 - μ ^ 2
    let p : Fin 3 → ↥(Univ 1) :=
      ![⟨EuclideanSpace.single 0 μ, trivial⟩,
        ⟨EuclideanSpace.single 0 (-2), trivial⟩,
        ⟨EuclideanSpace.single 0 2, trivial⟩]
    let w : Fin 3 → ℝ :=
      ![(3 + u₁) / D,
        ((2 - μ) * (1 - μ ^ 2 - u₁) + D * u₀) / (4 * D),
        ((2 + μ) * (1 - μ ^ 2 - u₁) - D * u₀) / (4 * D)]
    have hw_nn : ∀ i : Fin 3, 0 ≤ w i := fun i ↦ by
      have h1 : 1 - μ ^ 2 - u₁ > 9 * r := by dsimp [r] at hu₁ ⊢; linarith
      have h4 : D ≤ 4 := by dsimp [D]; linarith [sq_nonneg μ]
      fin_cases i
      · refine div_nonneg ?_ hD_pos.le; dsimp [r] at hu₁; nlinarith [h1μ_pos]
      · refine div_nonneg ?_ (by positivity)
        nlinarith [show 2 - μ > 1 by linarith [hμ.2], hD_pos, hu₀.1]
      · refine div_nonneg ?_ (by positivity)
        nlinarith [show 2 + μ > 1 by linarith [hμ.1], hD_pos, hu₀.2]
    have hw_sum : ∑ i : Fin 3, w i = 1 := by
      rw [Fin.sum_univ_three]; dsimp [w, D]; field_simp [hD_pos.ne']; ring
    have hcm : (Finset.univ : Finset (Fin 3)).centerMass w
        (fun i ↦ pairConstraint (heavyTight1D μ) heavySlack1D (p i)) = u := by
      rw [Finset.centerMass, hw_sum, inv_one, one_smul, Fin.sum_univ_three]
      ext k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · fin_cases i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pairConstraint_castAdd,
          heavyTight1D_apply, PiLp.toLp_apply, p, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, PiLp.single_apply, ↓reduceIte, sub_self, mul_zero, zero_add]
        dsimp [w, D, u₀]; field_simp [hD_pos.ne']; ring
      · fin_cases j
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pairConstraint_natAdd,
          heavySlack1D_apply, PiLp.toLp_apply, p, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, PiLp.single_apply, ↓reduceIte]
        dsimp [w, D, u₁]; field_simp [hD_pos.ne']; ring
    rw [← hcm]
    exact (convex_convexHull ℝ _).centerMass_mem (fun i _ ↦ hw_nn i) (hw_sum.symm ▸ zero_lt_one)
      fun i _ ↦ subset_convexHull ℝ _ (mem_range_self (p i))
  exact isProperLooseConstraintPair_iff.mpr
    ⟨hhyp, continuous_heavyTight1D μ, continuous_heavySlack1D, h0_int, secondMomentHyp_eq_loose μ⟩

/-- For every `μ ∈ (-1, 1)`, `secondMomentHyp μ` is properly loosely constrained on `ℝ¹`. -/
theorem isProperlyLooselyConstrained_heavyTail1D {μ : ℝ} (hμ : μ ∈ Set.Ioo (-1 : ℝ) 1) :
    IsProperlyLooselyConstrained (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
      (secondMomentHyp μ) :=
  isProperlyLooselyConstrained_iff.mpr
    ⟨1, 1, heavyTight1D μ, heavySlack1D, isProperLooseConstraintPair_heavyTail1D hμ⟩

/-- The elliptical dual parameter region
`{(α, β) ∈ ℝ² | α² + 4 μ α β + 4 β² - 4 β ≤ 0}` (`main.tex:603–604`). -/
def heavyTailEllipse (μ : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + 4 * μ * p.1 * p.2 + 4 * p.2 ^ 2 - 4 * p.2 ≤ 0}

/-- Unfolding identity for `heavyTailEllipse`. -/
theorem heavyTailEllipse_def (μ : ℝ) :
    heavyTailEllipse μ =
      {p | p.1 ^ 2 + 4 * μ * p.1 * p.2 + 4 * p.2 ^ 2 - 4 * p.2 ≤ 0} := by rfl

/-- Membership characterization for `heavyTailEllipse`. -/
@[simp, grind =]
theorem mem_heavyTailEllipse_iff {μ : ℝ} {p : ℝ × ℝ} :
    p ∈ heavyTailEllipse μ ↔
      p.1 ^ 2 + 4 * μ * p.1 * p.2 + 4 * p.2 ^ 2 - 4 * p.2 ≤ 0 := by rfl

/-- Every point `(α, β) ∈ heavyTailEllipse μ` (`μ ∈ (-1, 1)`) lies in the upper half-plane
`β ≥ 0` (`main.tex:604`). -/
theorem heavyTailEllipse_snd_nonneg {μ : ℝ} (hμ : μ ∈ Set.Ioo (-1 : ℝ) 1)
    {p : ℝ × ℝ} (hp : p ∈ heavyTailEllipse μ) : 0 ≤ p.2 := by
  rw [mem_heavyTailEllipse_iff] at hp
  have h1 : 0 ≤ (1 - μ ^ 2) * p.2 ^ 2 := mul_nonneg (by nlinarith [hμ.1, hμ.2]) (sq_nonneg p.2)
  nlinarith [sq_nonneg (p.1 + 2 * μ * p.2), h1]

/-- For `μ ∈ (-1, 1)`, `heavyTailEllipse μ` is a convex subset of `ℝ²` (`main.tex:604`). -/
theorem convex_heavyTailEllipse {μ : ℝ} (hμ : μ ∈ Set.Ioo (-1 : ℝ) 1) :
    Convex ℝ (heavyTailEllipse μ) := by
  intro u hu v hv a b ha hb hab
  rw [mem_heavyTailEllipse_iff] at hu hv ⊢
  let f : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 + 4 * μ * p.1 * p.2 + 4 * p.2 ^ 2 - 4 * p.2
  have hb_eq : b = 1 - a := by linarith
  have hfst : ∀ (c : ℝ) (p : ℝ × ℝ), (c • p).1 = c * p.1 := fun _ _ ↦ rfl
  have hsnd : ∀ (c : ℝ) (p : ℝ × ℝ), (c • p).2 = c * p.2 := fun _ _ ↦ rfl
  have hid : a * f u + b * f v - f (a • u + b • v) =
      a * b * (((u.1 - v.1) + 2 * μ * (u.2 - v.2)) ^ 2 + 4 * (1 - μ ^ 2) * (u.2 - v.2) ^ 2) := by
    subst hb_eq
    simp only [f, Prod.fst_add, Prod.snd_add, hfst, hsnd]
    ring
  have hquad : 0 ≤ a * b * (((u.1 - v.1) + 2 * μ * (u.2 - v.2)) ^ 2 +
      4 * (1 - μ ^ 2) * (u.2 - v.2) ^ 2) :=
    mul_nonneg (mul_nonneg ha hb)
      (add_nonneg (sq_nonneg _) (mul_nonneg (by nlinarith [hμ.1, hμ.2]) (sq_nonneg _)))
  have hcomb : a * f u + b * f v ≤ 0 := by nlinarith [hu, hv]
  change f (a • u + b • v) ≤ 0
  linarith

/-- Optimal e-class characterization for 1D heavy-tailed mean estimation (`main.tex:600–604`):
for every `μ ∈ (-1, 1)`, `looseDualEClass (heavyTight1D μ) heavySlack1D` is the optimal e-class
for `secondMomentHyp μ` and equals `{x ↦ 1 + α(x - μ) + β(x² - 1) | (α, β) ∈ heavyTailEllipse μ}`.
-/
theorem optimalEClass_heavyTail1D {μ : ℝ} (hμ : μ ∈ Set.Ioo (-1 : ℝ) 1) :
    IsOptimalEClass (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) (secondMomentHyp μ)
        (looseDualEClass (heavyTight1D μ) heavySlack1D) ∧
      looseDualEClass (heavyTight1D μ) heavySlack1D =
        {E : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1))) → ℝ |
          ∃ α β : ℝ, (α, β) ∈ heavyTailEllipse μ ∧
            E = fun x ↦ 1 + α * (x.1 0 - μ) + β * ((x.1 0) ^ 2 - 1)} := by
  refine ⟨prop_loosely isClosed_univ (isProperLooseConstraintPair_heavyTail1D hμ), ?_⟩
  ext E
  rw [mem_looseDualEClass_iff, mem_ofPred_eq]
  have hvar : ∀ (p₁ p₂ : Euc 1) (x : ↥(Univ 1)),
      looseDualEVar (heavyTight1D μ) heavySlack1D (p₁, p₂) x =
        1 + p₁ 0 * (x.1 0 - μ) + p₂ 0 * ((x.1 0) ^ 2 - 1) := fun p₁ p₂ x ↦ by
    rw [looseDualEVar_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_one,
      Fin.sum_univ_one]
    simp [heavyTight1D_apply, heavySlack1D_apply]; ring
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨p₁, p₂⟩, hp, rfl⟩
    obtain ⟨hp₂, hnn⟩ := mem_looseLambda_iff.mp hp
    let α : ℝ := p₁ 0
    let β : ℝ := p₂ 0
    have hall : ∀ t : ℝ, 0 ≤ 1 + α * (t - μ) + β * (t ^ 2 - 1) := fun t ↦ by
      have hx := hnn ⟨EuclideanSpace.single 0 t, trivial⟩
      rw [hvar] at hx
      simpa [α, β] using hx
    refine ⟨α, β, mem_heavyTailEllipse_iff.mpr ?_, funext (hvar p₁ p₂)⟩
    by_cases hβ0 : β = 0
    · have hα0 : α = 0 := by
        by_contra hα_ne
        have ht := hall (μ - 2 / α)
        have hcalc : 1 + α * ((μ - 2 / α) - μ) + β * ((μ - 2 / α) ^ 2 - 1) = -1 := by
          rw [hβ0]; field_simp [hα_ne]; ring
        linarith
      simp [hα0, hβ0]
    · have hβ_pos : 0 < β := lt_of_le_of_ne (hp₂ 0) (Ne.symm hβ0)
      have hmul := mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * β) (hall (-α / (2 * β)))
      have hcalc : 4 * β * (1 + α * ((-α / (2 * β)) - μ) + β * ((-α / (2 * β)) ^ 2 - 1)) =
          -(α ^ 2 + 4 * μ * α * β + 4 * β ^ 2 - 4 * β) := by
        field_simp [hβ_pos.ne']; ring
      linarith
  · rintro ⟨α, β, hmem, rfl⟩
    have hβ_nn : 0 ≤ β := heavyTailEllipse_snd_nonneg hμ hmem
    rw [mem_heavyTailEllipse_iff] at hmem
    let p₁ : Euc 1 := WithLp.toLp 2 fun _ : Fin 1 ↦ α
    let p₂ : Euc 1 := WithLp.toLp 2 fun _ : Fin 1 ↦ β
    refine ⟨(p₁, p₂), mem_looseLambda_iff.mpr ⟨fun _ ↦ hβ_nn, fun x ↦ ?_⟩, funext ?_⟩
    · rw [hvar]
      by_cases hβ0 : β = 0
      · have hα0 : α = 0 :=
          sq_eq_zero_iff.mp (le_antisymm (by simpa [hβ0] using hmem) (sq_nonneg α))
        simp [p₁, p₂, hα0, hβ0]
      · have hβ_pos : 0 < β := lt_of_le_of_ne hβ_nn (Ne.symm hβ0)
        have hquad : 0 ≤ 4 * β * (1 + α * (x.1 0 - μ) + β * ((x.1 0) ^ 2 - 1)) := by
          have hcalc : 4 * β * (1 + α * (x.1 0 - μ) + β * ((x.1 0) ^ 2 - 1)) =
              (2 * β * x.1 0 + α) ^ 2 - (α ^ 2 + 4 * μ * α * β + 4 * β ^ 2 - 4 * β) := by ring
          rw [hcalc]; linarith [sq_nonneg (2 * β * x.1 0 + α), hmem]
        simpa [p₁, p₂] using nonneg_of_mul_nonneg_right hquad (by positivity)
    · intro x
      rw [hvar p₁ p₂ x]

/-! ### Anytime-valid 1D confidence sequence (`main.tex:597–598`) -/

/-- The boundary set `U_t ⊆ {-1, 1}` at round `t`: `{1}` if all observations `X_s = 1` for
`1 ≤ s ≤ t`, else `{-1}` if all `X_s = -1` for `1 ≤ s ≤ t`, else `∅` (`main.tex:598`). -/
noncomputable def heavyTailBoundarySet
    (seq : ℕ → ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1)))) (t : ℕ) : Set ℝ :=
  @ite (Set ℝ) (∀ s : ℕ, 1 ≤ s → s ≤ t → (seq s).1 0 = 1) (Classical.propDecidable _) {1}
    (@ite (Set ℝ) (∀ s : ℕ, 1 ≤ s → s ≤ t → (seq s).1 0 = -1) (Classical.propDecidable _) {-1} ∅)

/-- Unfolding identity for `heavyTailBoundarySet`. -/
theorem heavyTailBoundarySet_def
    (seq : ℕ → ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1)))) (t : ℕ) :
    heavyTailBoundarySet seq t =
      @ite (Set ℝ) (∀ s : ℕ, 1 ≤ s → s ≤ t → (seq s).1 0 = 1) (Classical.propDecidable _) {1}
        (@ite (Set ℝ) (∀ s : ℕ, 1 ≤ s → s ≤ t → (seq s).1 0 = -1) (Classical.propDecidable _)
          {-1} ∅) := by rfl

/-- Membership characterization for `heavyTailBoundarySet` for general `t : ℕ`. -/
@[simp, grind =]
theorem mem_heavyTailBoundarySet_iff
    {seq : ℕ → ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1)))} {t : ℕ} {μ : ℝ} :
    μ ∈ heavyTailBoundarySet seq t ↔
      (μ = 1 ∧ ∀ s : ℕ, 1 ≤ s → s ≤ t → (seq s).1 0 = 1) ∨
        (μ = -1 ∧ (¬ ∀ s : ℕ, 1 ≤ s → s ≤ t → (seq s).1 0 = 1) ∧
          ∀ s : ℕ, 1 ≤ s → s ≤ t → (seq s).1 0 = -1) := by
  rw [heavyTailBoundarySet_def]
  split_ifs with h1 hneg
  · simp only [mem_singleton_iff]
    exact ⟨fun h ↦ Or.inl ⟨h, h1⟩,
      fun h ↦ h.elim (fun ⟨h, _⟩ ↦ h) (fun ⟨_, hne, _⟩ ↦ absurd h1 hne)⟩
  · simp only [mem_singleton_iff]
    exact ⟨fun h ↦ Or.inr ⟨h, h1, hneg⟩,
      fun h ↦ h.elim (fun ⟨_, h⟩ ↦ absurd h h1) (fun ⟨h, _⟩ ↦ h)⟩
  · simp only [mem_empty_iff_false, false_iff, not_or]
    exact ⟨fun ⟨_, h⟩ ↦ h1 h, fun ⟨_, _, h⟩ ↦ hneg h⟩

/-- Simplified membership characterization for `heavyTailBoundarySet` when `1 ≤ t`. -/
theorem mem_heavyTailBoundarySet_iff_of_pos
    {seq : ℕ → ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1)))} {t : ℕ} (ht : 1 ≤ t) {μ : ℝ} :
    μ ∈ heavyTailBoundarySet seq t ↔
      (μ = 1 ∧ ∀ s : ℕ, 1 ≤ s → s ≤ t → (seq s).1 0 = 1) ∨
        (μ = -1 ∧ ∀ s : ℕ, 1 ≤ s → s ≤ t → (seq s).1 0 = -1) := by
  rw [mem_heavyTailBoundarySet_iff]
  refine or_congr_right (and_congr_right fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨fun h1 ↦ ?_, h⟩⟩)
  linarith [h1 1 le_rfl ht, h 1 le_rfl ht]

/-- The round-`t` 1D heavy-tailed confidence set
`S_t = {μ ∈ (-1, 1) | R_t(μ) ≤ log (1 / δ)} ∪ U_t` (`main.tex:597`). -/
noncomputable def heavyTailConfSet (δ : ℝ)
    {Ee : ℝ → Set (↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1))) → ℝ)}
    (strat : ∀ μ, μ ∈ Set.Ioo (-1 : ℝ) 1 →
      TestingStrategy (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) (Ee μ))
    (seq : ℕ → ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1)))) (t : ℕ) : Set ℝ :=
  {μ | ∃ hμ : μ ∈ Set.Ioo (-1 : ℝ) 1,
    cumulativeReward (strat μ hμ) seq t ≤ (Real.log (1 / δ) : EReal)} ∪
    heavyTailBoundarySet seq t

/-- Unfolding identity for `heavyTailConfSet`. -/
theorem heavyTailConfSet_def (δ : ℝ)
    {Ee : ℝ → Set (↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1))) → ℝ)}
    (strat : ∀ μ, μ ∈ Set.Ioo (-1 : ℝ) 1 →
      TestingStrategy (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) (Ee μ))
    (seq : ℕ → ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1)))) (t : ℕ) :
    heavyTailConfSet δ strat seq t =
      {μ | ∃ hμ : μ ∈ Set.Ioo (-1 : ℝ) 1,
        cumulativeReward (strat μ hμ) seq t ≤ (Real.log (1 / δ) : EReal)} ∪
        heavyTailBoundarySet seq t := by rfl

/-- Membership characterization for `heavyTailConfSet`. -/
@[simp, grind =]
theorem mem_heavyTailConfSet_iff {δ : ℝ}
    {Ee : ℝ → Set (↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1))) → ℝ)}
    {strat : ∀ μ, μ ∈ Set.Ioo (-1 : ℝ) 1 →
      TestingStrategy (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) (Ee μ)}
    {seq : ℕ → ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1)))} {t : ℕ} {μ : ℝ} :
    μ ∈ heavyTailConfSet δ strat seq t ↔
      (∃ hμ : μ ∈ Set.Ioo (-1 : ℝ) 1,
        cumulativeReward (strat μ hμ) seq t ≤ (Real.log (1 / δ) : EReal)) ∨
        μ ∈ heavyTailBoundarySet seq t := by rfl

private lemma heavyTailConfSeq_valid_boundary {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {Pstar : ProbabilityMeasure (Euc 1)}
    (X_obs : ℕ → Ω → ↥(Univ 1))
    (hlaw : ∀ t : ℕ, 1 ≤ t → ProbabilityTheory.HasLaw (X_obs t) (subMeasure (Univ 1) Pstar) ℙ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {Ee : ℝ → Set (↥(Univ 1) → ℝ)}
    (strat : ∀ μ, μ ∈ Set.Ioo (-1 : ℝ) 1 → TestingStrategy (Univ 1) (Ee μ))
    {c : ℝ} (hc : c = 1 ∨ c = -1) (hPstar_eq : Pstar = diracProb (EuclideanSpace.single 0 c)) :
    1 - δ ≤ ℙ.real {ω | ∀ t : ℕ, 1 ≤ t →
      c ∈ heavyTailConfSet δ strat (fun s ↦ X_obs s ω) t} := by
  let xc : ↥(Univ 1) := ⟨EuclideanSpace.single (0 : Fin 1) c, trivial⟩
  have hsub : subMeasure (Univ 1) Pstar = Measure.dirac xc := by
    rw [hPstar_eq, subMeasure_diracProb isClosed_univ xc]
  have hae_s : ∀ s : ℕ, ∀ᵐ ω ∂ℙ, 1 ≤ s → X_obs s ω = xc := fun s ↦ by
    by_cases hs : 1 ≤ s
    · have hl := hlaw s hs
      have hmap : (ℙ.map (X_obs s)) {xc}ᶜ = 0 := by rw [hl.map_eq, hsub]; simp
      rw [Measure.map_apply_of_aemeasurable hl.aemeasurable (measurableSet_singleton xc).compl]
        at hmap
      have hae0 : ∀ᵐ ω ∂ℙ, X_obs s ω = xc := by rw [ae_iff]; simpa [Set.preimage] using hmap
      filter_upwards [hae0] with ω hω _ using hω
    · exact Eventually.of_forall fun _ h1 ↦ absurd h1 hs
  let G : Set Ω := {ω | ∀ s : ℕ, 1 ≤ s → X_obs s ω = xc}
  have hG_compl : ℙ Gᶜ = 0 := ae_iff.mp (ae_all_iff.mpr hae_s)
  have hG_ge : (1 : ℝ≥0∞) ≤ ℙ G := by
    calc (1 : ℝ≥0∞) = ℙ Set.univ := measure_univ.symm
    _ = ℙ (G ∪ Gᶜ) := by rw [union_compl_self]
    _ ≤ ℙ G + ℙ Gᶜ := measure_union_le _ _
    _ = ℙ G := by rw [hG_compl, add_zero]
  have hG_one : ℙ G = 1 := le_antisymm prob_le_one hG_ge
  have hG_sub : G ⊆ {ω | ∀ t : ℕ, 1 ≤ t → c ∈ heavyTailConfSet δ strat (fun s ↦ X_obs s ω) t} :=
    fun ω hω t ht ↦ by
      rw [mem_heavyTailConfSet_iff]
      refine Or.inr ((mem_heavyTailBoundarySet_iff_of_pos ht).mpr ?_)
      have hcoord : ∀ s : ℕ, 1 ≤ s → s ≤ t → (X_obs s ω).1 0 = c := fun s hs _ ↦ by
        rw [hω s hs]; simp [xc]
      rcases hc with rfl | rfl <;> [exact Or.inl ⟨rfl, hcoord⟩; exact Or.inr ⟨rfl, hcoord⟩]
  have hreal_one : 1 ≤ ℙ.real {ω | ∀ t : ℕ, 1 ≤ t →
      c ∈ heavyTailConfSet δ strat (fun s ↦ X_obs s ω) t} := by
    rw [Measure.real]
    have h1 := ENNReal.toReal_mono (measure_ne_top ℙ _) (hG_one ▸ measure_mono hG_sub)
    rwa [ENNReal.toReal_one] at h1
  linarith [hδ.1]

/-- Anytime validity of the 1D heavy-tailed confidence sequence `(S_t)_{t ≥ 1}`
(`main.tex:597–598`), covering ALL true means `μ⋆` of distributions `P⋆` with `⟨P⋆, X²⟩ ≤ 1`
(both interior `μ⋆ ∈ (-1, 1)` via `prop_game` and boundary `μ⋆ = ±1` via `secondMomentHyp_one`
/ `secondMomentHyp_neg_one`). -/
theorem heavyTailConfSeq_valid {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ]
    {Pstar : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))}
    (hPstar : expectENN (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) Pstar
      (fun x ↦ (x.1 0) ^ 2) ≤ 1)
    (X_obs : ℕ → Ω → ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1))))
    (hindep : ProbabilityTheory.iIndepFun (fun k : ℕ ↦ X_obs (k + 1)) ℙ)
    (hlaw : ∀ t : ℕ, 1 ≤ t →
      ProbabilityTheory.HasLaw (X_obs t)
        (subMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) Pstar) ℙ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {Ee : ℝ → Set (↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1))) → ℝ)}
    (hEe : ∀ μ ∈ Set.Ioo (-1 : ℝ) 1,
      IsEClass (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) (secondMomentHyp μ) (Ee μ))
    (strat : ∀ μ, μ ∈ Set.Ioo (-1 : ℝ) 1 →
      TestingStrategy (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) (Ee μ)) :
    1 - δ ≤ ℙ.real {ω | ∀ t : ℕ, 1 ≤ t →
      expectReal (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) Pstar (fun x ↦ x.1 0) ∈
        heavyTailConfSet δ strat (fun s ↦ X_obs s ω) t} := by
  let μstar := expectReal (Univ 1) Pstar (fun x ↦ x.1 0)
  have hPstar_mem : Pstar ∈ secondMomentHyp μstar := mem_secondMomentHyp_iff.mpr ⟨hPstar, rfl⟩
  have hIcc : μstar ∈ Set.Icc (-1 : ℝ) 1 := abs_le_one_of_mem_secondMomentHyp hPstar_mem
  rcases lt_or_eq_of_le hIcc.1 with hgt | hneg1
  · rcases lt_or_eq_of_le hIcc.2 with hlt | hpos1
    · have hμ_Ioo : μstar ∈ Set.Ioo (-1 : ℝ) 1 := ⟨hgt, hlt⟩
      have hHyp : IsHypothesis (Univ 1) (secondMomentHyp μstar) :=
        (isProperLooseConstraintPair_iff.mp (isProperLooseConstraintPair_heavyTail1D hμ_Ioo)).1
      have hgame := prop_game ℙ isClosed_univ hHyp hPstar_mem X_obs hindep hlaw hδ
        (hEe μstar hμ_Ioo) (strat μstar hμ_Ioo)
      have hsub :
          {ω | ∀ T : ℕ, 1 ≤ T →
            cumulativeReward (strat μstar hμ_Ioo) (fun t ↦ X_obs t ω) T ≤
              (Real.log (1 / δ) : EReal)} ⊆
          {ω | ∀ t : ℕ, 1 ≤ t → μstar ∈ heavyTailConfSet δ strat (fun s ↦ X_obs s ω) t} :=
        fun _ hω t ht ↦ mem_heavyTailConfSet_iff.mpr (Or.inl ⟨hμ_Ioo, hω t ht⟩)
      exact hgame.trans (ENNReal.toReal_mono (measure_ne_top ℙ _) (measure_mono hsub))
    · have hP1 : Pstar ∈ secondMomentHyp 1 := hpos1 ▸ hPstar_mem
      rw [secondMomentHyp_one, mem_singleton_iff] at hP1
      change 1 - δ ≤ ℙ.real {ω | ∀ t : ℕ, 1 ≤ t →
        μstar ∈ heavyTailConfSet δ strat (fun s ↦ X_obs s ω) t}
      rw [hpos1]
      exact heavyTailConfSeq_valid_boundary ℙ X_obs hlaw hδ strat (Or.inl rfl) hP1
  · have hPneg : Pstar ∈ secondMomentHyp (-1) := hneg1 ▸ hPstar_mem
    rw [secondMomentHyp_neg_one, mem_singleton_iff] at hPneg
    change 1 - δ ≤ ℙ.real {ω | ∀ t : ℕ, 1 ≤ t →
      μstar ∈ heavyTailConfSet δ strat (fun s ↦ X_obs s ω) t}
    rw [← hneg1]
    exact heavyTailConfSeq_valid_boundary ℙ X_obs hlaw hδ strat (Or.inr rfl) hPneg

/-- Specialization of `heavyTailConfSeq_valid` to strategies restricted to the optimal elliptical
dual e-class `looseDualEClass (heavyTight1D μ) heavySlack1D` for `μ ∈ (-1, 1)`. -/
theorem heavyTailConfSeq_optimal_valid {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ]
    {Pstar : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))}
    (hPstar : expectENN (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) Pstar
      (fun x ↦ (x.1 0) ^ 2) ≤ 1)
    (X_obs : ℕ → Ω → ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1))))
    (hindep : ProbabilityTheory.iIndepFun (fun k : ℕ ↦ X_obs (k + 1)) ℙ)
    (hlaw : ∀ t : ℕ, 1 ≤ t →
      ProbabilityTheory.HasLaw (X_obs t)
        (subMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) Pstar) ℙ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (strat : ∀ μ, μ ∈ Set.Ioo (-1 : ℝ) 1 →
      TestingStrategy (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
        (looseDualEClass (heavyTight1D μ) heavySlack1D)) :
    1 - δ ≤ ℙ.real {ω | ∀ t : ℕ, 1 ≤ t →
      expectReal (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) Pstar (fun x ↦ x.1 0) ∈
        heavyTailConfSet δ strat (fun s ↦ X_obs s ω) t} :=
  heavyTailConfSeq_valid ℙ hPstar X_obs hindep hlaw hδ
    (fun _ hμ ↦ isEClass_iff.mpr
      ((isMajorisingEClass_iff.mp (isOptimalEClass_iff.mp
        (optimalEClass_heavyTail1D hμ).1).1).1))
    strat

/-! ### Multi-dimensional `(1 + ε)`-moment extensions (`main.tex:606`) -/

/-- Non-centered `(1 + ε)`-moment hypothesis on `ℝⁿ`:
`{P ∈ 𝒫_{ℝⁿ} | ⟨P, ‖X‖^{1+ε}⟩ ≤ B, ⟨P, X⟩ = μ}`. -/
def nonCenteredMomentHyp (n : ℕ) (ε B : ℝ) (μ : EuclideanSpace ℝ (Fin n)) :
    Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :=
  {P | expectENN (Set.univ : Set (EuclideanSpace ℝ (Fin n))) P (fun x ↦ ‖x.1‖ ^ (1 + ε)) ≤
      ENNReal.ofReal B ∧
    expectVec (Set.univ : Set (EuclideanSpace ℝ (Fin n))) P (fun x ↦ x.1) = μ}

/-- Unfolding identity for `nonCenteredMomentHyp`. -/
theorem nonCenteredMomentHyp_def (n : ℕ) (ε B : ℝ) (μ : EuclideanSpace ℝ (Fin n)) :
    nonCenteredMomentHyp n ε B μ =
      {P | expectENN (Set.univ : Set (EuclideanSpace ℝ (Fin n))) P (fun x ↦ ‖x.1‖ ^ (1 + ε)) ≤
          ENNReal.ofReal B ∧
        expectVec (Set.univ : Set (EuclideanSpace ℝ (Fin n))) P (fun x ↦ x.1) = μ} := by rfl

/-- Membership characterization for `nonCenteredMomentHyp`. -/
@[simp, grind =]
theorem mem_nonCenteredMomentHyp_iff {n : ℕ} {ε B : ℝ} {μ : EuclideanSpace ℝ (Fin n)}
    {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} :
    P ∈ nonCenteredMomentHyp n ε B μ ↔
      expectENN (Set.univ : Set (EuclideanSpace ℝ (Fin n))) P (fun x ↦ ‖x.1‖ ^ (1 + ε)) ≤
          ENNReal.ofReal B ∧
        expectVec (Set.univ : Set (EuclideanSpace ℝ (Fin n))) P (fun x ↦ x.1) = μ := by rfl

private lemma norm_le_one_add_rpow {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) :
    r ≤ 1 + r ^ (1 + ε) := by
  by_cases h1 : r ≤ 1
  · linarith [Real.rpow_nonneg hr (1 + ε)]
  · have hr1 : 1 ≤ r := (not_le.mp h1).le
    have hpow : r ≤ r ^ (1 + ε) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hr1 (by linarith : (1 : ℝ) ≤ 1 + ε)
    linarith

private lemma nonCentered_expectENN_subset_probL1 {n : ℕ} {ε B : ℝ} (hε : 0 < ε)
    {P : ProbabilityMeasure (Euc n)}
    (hP : expectENN (Univ n) P (fun x ↦ ‖x.1‖ ^ (1 + ε)) ≤ ENNReal.ofReal B) :
    P ∈ probL1 (Univ n) := by
  refine mem_probL1_of_expectENN_bound (Nat.cast_nonneg n) (Nat.cast_nonneg n)
    ((continuous_subtype_val.norm).rpow_const fun _ ↦ Or.inr (by linarith)).measurable
    (fun x ↦ Real.rpow_nonneg (norm_nonneg x.1) _) (fun x ↦ ?_)
    (hP.trans_lt ENNReal.ofReal_lt_top)
  calc l1Norm x.1 ≤ (n : ℝ) * (1 + ‖x.1‖ ^ (1 + ε)) :=
        (l1Norm_le_card_mul_norm x.1).trans
          (mul_le_mul_of_nonneg_left (norm_le_one_add_rpow (norm_nonneg x.1) hε)
            (Nat.cast_nonneg n))
    _ = (n : ℝ) + (n : ℝ) * ‖x.1‖ ^ (1 + ε) := by ring

/-- Every measure in `nonCenteredMomentHyp n ε B μ` (`ε > 0`, `B ≥ 0`) has finite first moment. -/
theorem nonCenteredMomentHyp_subset_probL1 {n : ℕ} {ε B : ℝ} (hε : 0 < ε) (_hB : 0 ≤ B)
    (μ : EuclideanSpace ℝ (Fin n)) :
    nonCenteredMomentHyp n ε B μ ⊆ probL1 (Set.univ : Set (EuclideanSpace ℝ (Fin n))) :=
  fun _ hP ↦ nonCentered_expectENN_subset_probL1 hε (mem_nonCenteredMomentHyp_iff.mp hP).1

/-- By Jensen's inequality, every `P ∈ nonCenteredMomentHyp n ε B μ` (`ε > 0`, `B ≥ 0`) satisfies
`‖μ‖ ^ (1 + ε) ≤ B`. -/
theorem norm_rpow_le_of_mem_nonCenteredMomentHyp {n : ℕ} {ε B : ℝ} (hε : 0 < ε) (hB : 0 ≤ B)
    {μ : EuclideanSpace ℝ (Fin n)} {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    (hP : P ∈ nonCenteredMomentHyp n ε B μ) :
    ‖μ‖ ^ (1 + ε) ≤ B := by
  have _ := isProb_subMeasure_univ P
  obtain ⟨h2, h1⟩ := mem_nonCenteredMomentHyp_iff.mp hP
  have hcont : Continuous fun x : ↥(Univ n) ↦ ‖x.1‖ ^ (1 + ε) :=
    (continuous_subtype_val.norm).rpow_const fun _ ↦ Or.inr (by linarith)
  obtain ⟨hint_rpow, hexp_rpow⟩ := expectReal_le_of_expectENN_le P hcont
    (fun x ↦ Real.rpow_nonneg (norm_nonneg x.1) _) hB h2
  have hint_coe : Integrable (fun x : ↥(Univ n) ↦ x.1) (subMeasure (Univ n) P) :=
    (mem_probL1_iff_integrable.mp (nonCenteredMomentHyp_subset_probL1 hε hB μ hP)).2
  have hcont_g : ContinuousOn (fun r : ℝ ↦ r ^ (1 + ε)) (Set.Ici 0) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn
  have hjensen := (convexOn_rpow (by linarith : (1 : ℝ) ≤ 1 + ε)).map_integral_le
    hcont_g isClosed_Ici (Eventually.of_forall fun x : ↥(Univ n) ↦ mem_Ici.mpr (norm_nonneg x.1))
    hint_coe.norm (by simpa only [Function.comp_def] using hint_rpow)
  have hnorm_le : ‖μ‖ ≤ ∫ x, ‖x.1‖ ∂(subMeasure (Univ n) P) := by
    rw [← h1, expectVec_apply]; exact norm_integral_le_integral_norm _
  have hpow_le : ‖μ‖ ^ (1 + ε) ≤ (∫ x, ‖x.1‖ ∂(subMeasure (Univ n) P)) ^ (1 + ε) :=
    Real.rpow_le_rpow (norm_nonneg μ) hnorm_le (by linarith)
  exact hpow_le.trans (hjensen.trans (by simpa [expectReal_apply] using hexp_rpow))

/-- Multi-dimensional tight mean constraint `Φ'_μ(x) = μ - x` on `ℝⁿ`. -/
def heavyTightND {n : ℕ} (μ : EuclideanSpace ℝ (Fin n)) :
    ↥(Set.univ : Set (EuclideanSpace ℝ (Fin n))) → EuclideanSpace ℝ (Fin n) :=
  fun x ↦ μ - x.1

/-- Unfolding identity for `heavyTightND`. -/
theorem heavyTightND_def {n : ℕ} (μ : EuclideanSpace ℝ (Fin n)) :
    heavyTightND μ = fun x ↦ μ - x.1 := by rfl

/-- Pointwise evaluation of `heavyTightND`. -/
@[simp, grind =]
theorem heavyTightND_apply {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (x : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin n)))) :
    heavyTightND μ x = μ - x.1 := by rfl

/-- Multi-dimensional non-centered slack constraint `Φ''(x) = B - ‖x‖^{1+ε}` (`main.tex:606`). -/
noncomputable def nonCenteredSlackND (n : ℕ) (ε B : ℝ) :
    ↥(Set.univ : Set (EuclideanSpace ℝ (Fin n))) → EuclideanSpace ℝ (Fin 1) :=
  fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ B - ‖x.1‖ ^ (1 + ε)

/-- Unfolding identity for `nonCenteredSlackND`. -/
theorem nonCenteredSlackND_def (n : ℕ) (ε B : ℝ) :
    nonCenteredSlackND n ε B =
      fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ B - ‖x.1‖ ^ (1 + ε) := by rfl

/-- Pointwise evaluation of `nonCenteredSlackND`. -/
@[simp, grind =]
theorem nonCenteredSlackND_apply (n : ℕ) (ε B : ℝ)
    (x : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin n)))) :
    nonCenteredSlackND n ε B x =
      WithLp.toLp 2 fun _ : Fin 1 ↦ B - ‖x.1‖ ^ (1 + ε) := by rfl

private lemma continuous_heavyTightND {n : ℕ} (μ : Euc n) : Continuous (heavyTightND μ) := by
  rw [heavyTightND_def]; exact continuous_const.sub continuous_subtype_val

private lemma continuous_nonCenteredSlackND {n : ℕ} {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    Continuous (nonCenteredSlackND n ε B) := by
  rw [nonCenteredSlackND_def]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
    continuous_const.sub ((continuous_subtype_val.norm).rpow_const fun _ ↦ Or.inr (by linarith)))

private lemma nonCenteredMomentHyp_eq_loose {n : ℕ} {ε B : ℝ} (hε : 0 < ε) (hB : 0 ≤ B)
    (μ : Euc n) :
    nonCenteredMomentHyp n ε B μ =
      {P ∈ probPhi (Univ n) (heavyTightND μ) ∩ probPhi (Univ n) (nonCenteredSlackND n ε B) |
        expectVec (Univ n) P (heavyTightND μ) = 0 ∧
          ∀ j : Fin 1, 0 ≤ expectVec (Univ n) P (nonCenteredSlackND n ε B) j} :=
  momentHyp_eq_loose hB μ
    ((continuous_subtype_val.norm).rpow_const fun _ ↦ Or.inr (by linarith))
    (fun x ↦ Real.rpow_nonneg (norm_nonneg x.1) _)
    (fun _ hP ↦ nonCentered_expectENN_subset_probL1 hε hP)

/-- For `n ≥ 1`, `ε > 0`, `B > 0`, and `‖μ‖^{1+ε} < B`,
`(heavyTightND μ, nonCenteredSlackND n ε B)` is a proper loose constraint pair for
`nonCenteredMomentHyp n ε B μ` on `ℝⁿ` (`main.tex:606`). -/
theorem isProperLooseConstraintPair_nonCenteredMoment {n : ℕ} (hn : 1 ≤ n) {ε B : ℝ}
    (hε : 0 < ε) (hB : 0 < B) {μ : EuclideanSpace ℝ (Fin n)} (hμ : ‖μ‖ ^ (1 + ε) < B) :
    IsProperLooseConstraintPair (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
      (nonCenteredMomentHyp n ε B μ) (heavyTightND μ) (nonCenteredSlackND n ε B) := by
  have hPμ_mem : diracProb μ ∈ nonCenteredMomentHyp n ε B μ := by
    rw [mem_nonCenteredMomentHyp_iff, expectENN_diracProb_univ, expectVec_diracProb_univ]
    exact ⟨ENNReal.ofReal_le_ofReal hμ.le, rfl⟩
  have hhyp : IsHypothesis (Univ n) (nonCenteredMomentHyp n ε B μ) :=
    isHypothesis_iff.mpr ⟨⟨diracProb μ, hPμ_mem⟩, fun P _ ↦ mem_probSpace_univ P⟩
  have h0_int : (0 : Euc (n + 1)) ∈ intrinsicInterior ℝ
      (convexHull ℝ
        (Set.range (pairConstraint (heavyTightND μ) (nonCenteredSlackND n ε B)))) := by
    apply interior_subset_intrinsicInterior
    rw [mem_interior_iff_mem_nhds]
    let cPos : ℝ := B - ‖μ‖ ^ (1 + ε)
    let R₁ : ℝ := max (2 * (n : ℝ) * (‖μ‖ + 1)) ((B + 1) ^ (1 / (1 + ε)))
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hR₁_ge1 : 2 * (n : ℝ) * (‖μ‖ + 1) ≤ R₁ := le_max_left _ _
    have hR₁_ge2 : (B + 1) ^ (1 / (1 + ε)) ≤ R₁ := le_max_right _ _
    have hR₁_pos : 0 < R₁ := lt_of_lt_of_le (by positivity) hR₁_ge1
    have hR₁_pow : B + 1 ≤ R₁ ^ (1 + ε) := by
      have hp : 0 < 1 + ε := by linarith
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hR₁_ge2 hp.le
      rwa [← Real.rpow_mul (by linarith), one_div_mul_cancel hp.ne', Real.rpow_one] at hpow
    let cNeg : ℝ := B - R₁ ^ (1 + ε)
    let D : ℝ := cPos - cNeg
    have hcPos_pos : 0 < cPos := sub_pos.mpr hμ
    have hD_pos : 0 < D := by dsimp [D, cNeg]; linarith
    let r : ℝ := cPos / (2 * D)
    have hr_pos : 0 < r := by positivity
    have hr_half : r < 1 / 2 := by
      rw [show r = cPos / (2 * D) from rfl, div_lt_iff₀ (by positivity)]
      dsimp [D, cNeg]; linarith
    have hr_cPos : r < cPos / 2 := by
      rw [show r = cPos / (2 * D) from rfl, div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hD_gt1 : 1 < D := by dsimp [D, cNeg]; linarith
      nlinarith
    refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 hr_pos) fun u hu ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hu
    let u' : Fin n → ℝ := fun i ↦ u (Fin.castAdd 1 i)
    let u'' : ℝ := u (Fin.natAdd n 0)
    have hu'_bnd : ∀ i : Fin n, |u' i| < r := fun i ↦
      (PiLp.norm_apply_le u (Fin.castAdd 1 i)).trans_lt (by simpa [Real.norm_eq_abs] using hu)
    have hu''_bnd : |u''| < r :=
      (PiLp.norm_apply_le u (Fin.natAdd n 0)).trans_lt (by simpa [Real.norm_eq_abs] using hu)
    let S : ℝ := (cPos - u'') / D
    let w₀ : ℝ := (u'' - cNeg) / D
    have hS_ge : r ≤ S := by
      have hu''_lt : u'' < cPos / 2 := (abs_lt.mp hu''_bnd).2.trans hr_cPos
      calc r = (cPos / 2) / D := by dsimp [r]; rw [div_div]
        _ ≤ S := div_le_div_of_nonneg_right (by linarith) hD_pos.le
    have hw₀_nn : 0 ≤ w₀ := by
      have hu''_gt : -(1 / 2 : ℝ) < u'' := (neg_lt_neg hr_half).trans (abs_lt.mp hu''_bnd).1
      dsimp [w₀, cNeg]
      exact div_nonneg (by linarith) hD_pos.le
    let a : Fin n → ℝ := fun i ↦ (S / (n : ℝ) + (S * μ i - u' i) / R₁) / 2
    let b : Fin n → ℝ := fun i ↦ (S / (n : ℝ) - (S * μ i - u' i) / R₁) / 2
    have hdiff_le : ∀ i : Fin n, |(S * μ i - u' i) / R₁| ≤ S / (n : ℝ) := fun i ↦ by
      rw [abs_div, abs_of_pos hR₁_pos, div_le_div_iff₀ hR₁_pos hn_pos]
      have hS_nn : 0 ≤ S := hr_pos.le.trans hS_ge
      have hμi : |μ i| ≤ ‖μ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le μ i
      have hSμ : |S * μ i| ≤ S * ‖μ‖ := by
        rw [abs_mul, abs_of_nonneg hS_nn]
        exact mul_le_mul_of_nonneg_left hμi hS_nn
      have h1 : |S * μ i - u' i| ≤ S * ‖μ‖ + r :=
        (abs_sub _ _).trans (add_le_add hSμ (hu'_bnd i).le)
      have h2_in : S * ‖μ‖ + r ≤ 2 * S * (‖μ‖ + 1) := by
        have hμ_nn := norm_nonneg μ
        nlinarith [hS_ge, hr_pos.le]
      have h2 : (S * ‖μ‖ + r) * (n : ℝ) ≤ S * (2 * (n : ℝ) * (‖μ‖ + 1)) := by
        calc (S * ‖μ‖ + r) * (n : ℝ) ≤ (2 * S * (‖μ‖ + 1)) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right h2_in hn_pos.le
          _ = S * (2 * (n : ℝ) * (‖μ‖ + 1)) := by ring
      exact (mul_le_mul_of_nonneg_right h1 hn_pos.le).trans
        (h2.trans (mul_le_mul_of_nonneg_left hR₁_ge1 hS_nn))
    have ha_nn : ∀ i : Fin n, 0 ≤ a i := fun i ↦ by
      have h := abs_le.mp (hdiff_le i); dsimp [a]; linarith
    have hb_nn : ∀ i : Fin n, 0 ≤ b i := fun i ↦ by
      have h := abs_le.mp (hdiff_le i); dsimp [b]; linarith
    let idx := Unit ⊕ (Fin n × Bool)
    let pt : idx → ↥(Univ n)
      | Sum.inl () => ⟨μ, trivial⟩
      | Sum.inr (i, true) => ⟨R₁ • EuclideanSpace.single i (1 : ℝ), trivial⟩
      | Sum.inr (i, false) => ⟨(-R₁) • EuclideanSpace.single i (1 : ℝ), trivial⟩
    let w : idx → ℝ
      | Sum.inl () => w₀
      | Sum.inr (i, true) => a i
      | Sum.inr (i, false) => b i
    have hw_nn : ∀ k : idx, 0 ≤ w k := by
      rintro (⟨⟩ | ⟨i, b0⟩)
      · exact hw₀_nn
      · cases b0
        · exact hb_nn i
        · exact ha_nn i
    have hab_sum : (∑ i : Fin n, (a i + b i)) = S := by
      have hpt : ∀ i : Fin n, a i + b i = S / (n : ℝ) := fun i ↦ by dsimp [a, b]; ring
      simp_rw [hpt, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    have hw_sum : ∑ k : idx, w k = 1 := by
      rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type]
      have hbool : ∀ i : Fin n, (∑ b0 : Bool, w (Sum.inr (i, b0))) = a i + b i := fun i ↦ by
        rw [Fintype.sum_bool]
      simp_rw [hbool, hab_sum]
      change w₀ + S = 1
      dsimp [w₀, S]
      rw [← add_div]
      have hnum : u'' - cNeg + (cPos - u'') = D := by dsimp [D]; ring
      rw [hnum, div_self hD_pos.ne']
    have hnorm_pos : ∀ i : Fin n, ‖R₁ • EuclideanSpace.single i (1 : ℝ)‖ = R₁ := fun i ↦ by
      rw [norm_smul, Real.norm_of_nonneg hR₁_pos.le, PiLp.norm_single, norm_one, mul_one]
    have hnorm_neg : ∀ i : Fin n, ‖(-R₁) • EuclideanSpace.single i (1 : ℝ)‖ = R₁ := fun i ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hR₁_pos.le,
        PiLp.norm_single, norm_one, mul_one]
    let Φ := pairConstraint (heavyTightND μ) (nonCenteredSlackND n ε B)
    have hcm : (Finset.univ : Finset idx).centerMass w (fun k ↦ Φ (pt k)) = u := by
      rw [Finset.centerMass, hw_sum, inv_one, one_smul]
      ext k
      have hcoord : ∀ (s : Finset idx) (f : idx → Euc (n + 1)) (r0 : Fin (n + 1)),
          (∑ x ∈ s, f x) r0 = ∑ x ∈ s, f x r0 := fun s f r0 ↦
        map_sum ((LinearMap.proj r0).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) ↦ ℝ)).toLinearMap) f s
      rw [hcoord]
      simp_rw [PiLp.smul_apply, smul_eq_mul]
      rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type]
      refine Fin.addCases (fun r0 ↦ ?_) (fun j0 ↦ ?_) k
      · have h0 : Φ (pt (Sum.inl ())) (Fin.castAdd 1 r0) = 0 := by
          simp [Φ, pt, heavyTightND_apply]
        have hbool : ∀ i : Fin n,
            (∑ b0 : Bool, w (Sum.inr (i, b0)) * Φ (pt (Sum.inr (i, b0))) (Fin.castAdd 1 r0)) =
              (a i + b i) * μ r0 -
                (a i - b i) * R₁ * (EuclideanSpace.single i (1 : ℝ) r0) := fun i ↦ by
          rw [Fintype.sum_bool]
          simp only [w, pt, Φ, pairConstraint_castAdd, heavyTightND_apply,
            PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        simp_rw [h0, mul_zero, zero_add, hbool, Finset.sum_sub_distrib, ← Finset.sum_mul, hab_sum]
        have hterm : ∀ i : Fin n, (a i - b i) * R₁ * (EuclideanSpace.single i (1 : ℝ) r0) =
            if i = r0 then S * μ r0 - u' r0 else 0 := fun i ↦ by
          by_cases hir : i = r0
          · subst hir; simp only [PiLp.single_apply, ↓reduceIte, mul_one]
            dsimp [a, b]; field_simp [hR₁_pos.ne']; ring
          · simp [hir, Ne.symm hir]
        rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        dsimp [u']; ring
      · obtain rfl : j0 = 0 := Subsingleton.elim j0 0
        have h0 : Φ (pt (Sum.inl ())) (Fin.natAdd n 0) = cPos := by
          simp [Φ, pt, nonCenteredSlackND_apply, cPos]
        have hbool : ∀ i : Fin n,
            (∑ b0 : Bool, w (Sum.inr (i, b0)) * Φ (pt (Sum.inr (i, b0))) (Fin.natAdd n 0)) =
              (a i + b i) * cNeg := fun i ↦ by
          rw [Fintype.sum_bool]
          simp only [w, pt, Φ, pairConstraint_natAdd, nonCenteredSlackND_apply, PiLp.toLp_apply,
            hnorm_pos i, hnorm_neg i]; dsimp [cNeg]; ring
        simp_rw [h0, hbool, ← Finset.sum_mul, hab_sum]
        change w₀ * cPos + S * cNeg = u''
        dsimp [w₀, S]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
        have hnum : (u'' - cNeg) * cPos + (cPos - u'') * cNeg = u'' * D := by dsimp [D]; ring
        rw [hnum, mul_div_cancel_right₀ _ hD_pos.ne']
    rw [← hcm]
    exact (convex_convexHull ℝ _).centerMass_mem (fun k _ ↦ hw_nn k) (hw_sum.symm ▸ zero_lt_one)
      fun k _ ↦ subset_convexHull ℝ _ (mem_range_self (pt k))
  exact isProperLooseConstraintPair_iff.mpr
    ⟨hhyp, continuous_heavyTightND μ, continuous_nonCenteredSlackND hε B, h0_int,
      nonCenteredMomentHyp_eq_loose hε hB.le μ⟩

/-- For `n ≥ 1`, `ε > 0`, `B > 0`, and `‖μ‖^{1+ε} < B`, `nonCenteredMomentHyp n ε B μ` is
properly loosely constrained on `ℝⁿ`. -/
theorem isProperlyLooselyConstrained_nonCenteredMoment {n : ℕ} (hn : 1 ≤ n) {ε B : ℝ}
    (hε : 0 < ε) (hB : 0 < B) {μ : EuclideanSpace ℝ (Fin n)} (hμ : ‖μ‖ ^ (1 + ε) < B) :
    IsProperlyLooselyConstrained (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
      (nonCenteredMomentHyp n ε B μ) :=
  isProperlyLooselyConstrained_iff.mpr
    ⟨n, 1, heavyTightND μ, nonCenteredSlackND n ε B,
      isProperLooseConstraintPair_nonCenteredMoment hn hε hB hμ⟩

/-- Optimal e-class characterization for multi-dimensional non-centered `(1 + ε)`-moment
hypotheses (`main.tex:606`). -/
theorem optimalEClass_nonCenteredMoment {n : ℕ} (hn : 1 ≤ n) {ε B : ℝ}
    (hε : 0 < ε) (hB : 0 < B) {μ : EuclideanSpace ℝ (Fin n)} (hμ : ‖μ‖ ^ (1 + ε) < B) :
    IsOptimalEClass (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
      (nonCenteredMomentHyp n ε B μ)
      (looseDualEClass (heavyTightND μ) (nonCenteredSlackND n ε B)) :=
  prop_loosely isClosed_univ (isProperLooseConstraintPair_nonCenteredMoment hn hε hB hμ)

/-- Centered `(1 + ε)`-moment hypothesis on `ℝⁿ`:
`{P ∈ 𝒫_{ℝⁿ} | ⟨P, ‖X - μ‖^{1+ε}⟩ ≤ B, ⟨P, X⟩ = μ}` (`main.tex:606`). -/
def centeredMomentHyp (n : ℕ) (ε B : ℝ) (μ : EuclideanSpace ℝ (Fin n)) :
    Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :=
  {P | expectENN (Set.univ : Set (EuclideanSpace ℝ (Fin n))) P (fun x ↦ ‖x.1 - μ‖ ^ (1 + ε)) ≤
      ENNReal.ofReal B ∧
    expectVec (Set.univ : Set (EuclideanSpace ℝ (Fin n))) P (fun x ↦ x.1) = μ}

/-- Unfolding identity for `centeredMomentHyp`. -/
theorem centeredMomentHyp_def (n : ℕ) (ε B : ℝ) (μ : EuclideanSpace ℝ (Fin n)) :
    centeredMomentHyp n ε B μ =
      {P | expectENN (Set.univ : Set (EuclideanSpace ℝ (Fin n))) P
          (fun x ↦ ‖x.1 - μ‖ ^ (1 + ε)) ≤ ENNReal.ofReal B ∧
        expectVec (Set.univ : Set (EuclideanSpace ℝ (Fin n))) P (fun x ↦ x.1) = μ} := by rfl

/-- Membership characterization for `centeredMomentHyp`. -/
@[simp, grind =]
theorem mem_centeredMomentHyp_iff {n : ℕ} {ε B : ℝ} {μ : EuclideanSpace ℝ (Fin n)}
    {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} :
    P ∈ centeredMomentHyp n ε B μ ↔
      expectENN (Set.univ : Set (EuclideanSpace ℝ (Fin n))) P (fun x ↦ ‖x.1 - μ‖ ^ (1 + ε)) ≤
          ENNReal.ofReal B ∧
        expectVec (Set.univ : Set (EuclideanSpace ℝ (Fin n))) P (fun x ↦ x.1) = μ := by rfl

private lemma centered_expectENN_subset_probL1 {n : ℕ} {ε B : ℝ} (hε : 0 < ε)
    (μ : Euc n) {P : ProbabilityMeasure (Euc n)}
    (hP : expectENN (Univ n) P (fun x ↦ ‖x.1 - μ‖ ^ (1 + ε)) ≤ ENNReal.ofReal B) :
    P ∈ probL1 (Univ n) := by
  refine mem_probL1_of_expectENN_bound (C := (n : ℝ) * (1 + ‖μ‖)) (D := (n : ℝ))
    (by positivity) (Nat.cast_nonneg n)
    (((continuous_subtype_val.sub continuous_const).norm).rpow_const fun _ ↦
      Or.inr (by linarith)).measurable
    (fun x ↦ Real.rpow_nonneg (norm_nonneg (x.1 - μ)) _) (fun x ↦ ?_)
    (hP.trans_lt ENNReal.ofReal_lt_top)
  have hnorm : ‖x.1‖ ≤ (1 + ‖μ‖) + ‖x.1 - μ‖ ^ (1 + ε) := by
    have htri : ‖x.1‖ ≤ ‖x.1 - μ‖ + ‖μ‖ := by simpa [sub_add_cancel] using norm_add_le (x.1 - μ) μ
    linarith [norm_le_one_add_rpow (norm_nonneg (x.1 - μ)) hε]
  calc l1Norm x.1 ≤ (n : ℝ) * ((1 + ‖μ‖) + ‖x.1 - μ‖ ^ (1 + ε)) :=
        (l1Norm_le_card_mul_norm x.1).trans (mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg n))
    _ = (n : ℝ) * (1 + ‖μ‖) + (n : ℝ) * ‖x.1 - μ‖ ^ (1 + ε) := by ring

/-- Every measure in `centeredMomentHyp n ε B μ` (`ε > 0`) has finite first moment. -/
theorem centeredMomentHyp_subset_probL1 {n : ℕ} {ε B : ℝ} (hε : 0 < ε)
    (μ : EuclideanSpace ℝ (Fin n)) :
    centeredMomentHyp n ε B μ ⊆ probL1 (Set.univ : Set (EuclideanSpace ℝ (Fin n))) :=
  fun _ hP ↦ centered_expectENN_subset_probL1 hε μ (mem_centeredMomentHyp_iff.mp hP).1

/-- Multi-dimensional centered slack constraint `Φ''_μ(x) = B - ‖x - μ‖^{1+ε}` (`main.tex:606`).
-/
noncomputable def centeredSlackND {n : ℕ} (ε B : ℝ) (μ : EuclideanSpace ℝ (Fin n)) :
    ↥(Set.univ : Set (EuclideanSpace ℝ (Fin n))) → EuclideanSpace ℝ (Fin 1) :=
  fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ B - ‖x.1 - μ‖ ^ (1 + ε)

/-- Unfolding identity for `centeredSlackND`. -/
theorem centeredSlackND_def {n : ℕ} (ε B : ℝ) (μ : EuclideanSpace ℝ (Fin n)) :
    centeredSlackND ε B μ =
      fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ B - ‖x.1 - μ‖ ^ (1 + ε) := by rfl

/-- Pointwise evaluation of `centeredSlackND`. -/
@[simp, grind =]
theorem centeredSlackND_apply {n : ℕ} (ε B : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    (x : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin n)))) :
    centeredSlackND ε B μ x =
      WithLp.toLp 2 fun _ : Fin 1 ↦ B - ‖x.1 - μ‖ ^ (1 + ε) := by rfl

private lemma continuous_centeredSlackND {n : ℕ} {ε : ℝ} (hε : 0 < ε) (B : ℝ)
    (μ : Euc n) : Continuous (centeredSlackND ε B μ) := by
  rw [centeredSlackND_def]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_const.sub
    (((continuous_subtype_val.sub continuous_const).norm).rpow_const
      fun _ ↦ Or.inr (by linarith)))

private lemma centeredMomentHyp_eq_loose {n : ℕ} {ε B : ℝ} (hε : 0 < ε) (hB : 0 ≤ B)
    (μ : Euc n) :
    centeredMomentHyp n ε B μ =
      {P ∈ probPhi (Univ n) (heavyTightND μ) ∩ probPhi (Univ n) (centeredSlackND ε B μ) |
        expectVec (Univ n) P (heavyTightND μ) = 0 ∧
          ∀ j : Fin 1, 0 ≤ expectVec (Univ n) P (centeredSlackND ε B μ) j} :=
  momentHyp_eq_loose hB μ
    (((continuous_subtype_val.sub continuous_const).norm).rpow_const fun _ ↦ Or.inr (by linarith))
    (fun x ↦ Real.rpow_nonneg (norm_nonneg (x.1 - μ)) _)
    (fun _ hP ↦ centered_expectENN_subset_probL1 hε μ hP)

/-- For `n ≥ 1`, `ε > 0`, `B > 0`, and any `μ ∈ ℝⁿ`, `(heavyTightND μ, centeredSlackND ε B μ)` is
a proper loose constraint pair for `centeredMomentHyp n ε B μ` on `ℝⁿ` (`main.tex:606`). -/
theorem isProperLooseConstraintPair_centeredMoment {n : ℕ} (hn : 1 ≤ n) {ε B : ℝ}
    (hε : 0 < ε) (hB : 0 < B) (μ : EuclideanSpace ℝ (Fin n)) :
    IsProperLooseConstraintPair (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
      (centeredMomentHyp n ε B μ) (heavyTightND μ) (centeredSlackND ε B μ) := by
  have hPμ_mem : diracProb μ ∈ centeredMomentHyp n ε B μ := by
    rw [mem_centeredMomentHyp_iff, expectENN_diracProb_univ, expectVec_diracProb_univ]
    have h0pow : (‖μ - μ‖ : ℝ) ^ (1 + ε) = 0 := by
      rw [sub_self, norm_zero, Real.zero_rpow (by linarith)]
    exact ⟨by rw [h0pow]; exact ENNReal.ofReal_le_ofReal hB.le, rfl⟩
  have hhyp : IsHypothesis (Univ n) (centeredMomentHyp n ε B μ) :=
    isHypothesis_iff.mpr ⟨⟨diracProb μ, hPμ_mem⟩, fun P _ ↦ mem_probSpace_univ P⟩
  have h0_pow : ‖(0 : Euc n)‖ ^ (1 + ε) < B := by rwa [norm_zero, Real.zero_rpow (by linarith)]
  have h0_nc := (isProperLooseConstraintPair_iff.mp
    (isProperLooseConstraintPair_nonCenteredMoment hn hε hB h0_pow)).2.2.2.1
  have hrange_eq :
      Set.range (pairConstraint (heavyTightND μ) (centeredSlackND ε B μ)) =
        Set.range (pairConstraint (heavyTightND (0 : Euc n)) (nonCenteredSlackND n ε B)) := by
    ext y; simp only [mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      refine ⟨⟨x.1 - μ, trivial⟩, ?_⟩
      ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;>
        simp [heavyTightND_apply, centeredSlackND_apply, nonCenteredSlackND_apply]
    · rintro ⟨z, rfl⟩
      refine ⟨⟨z.1 + μ, trivial⟩, ?_⟩
      ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;>
        simp [heavyTightND_apply, centeredSlackND_apply, nonCenteredSlackND_apply]
  rw [← hrange_eq] at h0_nc
  exact isProperLooseConstraintPair_iff.mpr
    ⟨hhyp, continuous_heavyTightND μ, continuous_centeredSlackND hε B μ, h0_nc,
      centeredMomentHyp_eq_loose hε hB.le μ⟩

/-- For `n ≥ 1`, `ε > 0`, `B > 0`, and any `μ ∈ ℝⁿ`, `centeredMomentHyp n ε B μ` is properly
loosely constrained on `ℝⁿ`. -/
theorem isProperlyLooselyConstrained_centeredMoment {n : ℕ} (hn : 1 ≤ n) {ε B : ℝ}
    (hε : 0 < ε) (hB : 0 < B) (μ : EuclideanSpace ℝ (Fin n)) :
    IsProperlyLooselyConstrained (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
      (centeredMomentHyp n ε B μ) :=
  isProperlyLooselyConstrained_iff.mpr
    ⟨n, 1, heavyTightND μ, centeredSlackND ε B μ,
      isProperLooseConstraintPair_centeredMoment hn hε hB μ⟩

/-- Optimal e-class characterization for multi-dimensional centered `(1 + ε)`-moment hypotheses
(`main.tex:606`). -/
theorem optimalEClass_centeredMoment {n : ℕ} (hn : 1 ≤ n) {ε B : ℝ}
    (hε : 0 < ε) (hB : 0 < B) (μ : EuclideanSpace ℝ (Fin n)) :
    IsOptimalEClass (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
      (centeredMomentHyp n ε B μ)
      (looseDualEClass (heavyTightND μ) (centeredSlackND ε B μ)) :=
  prop_loosely isClosed_univ (isProperLooseConstraintPair_centeredMoment hn hε hB μ)

end Papers.arxiv_2412_21125
