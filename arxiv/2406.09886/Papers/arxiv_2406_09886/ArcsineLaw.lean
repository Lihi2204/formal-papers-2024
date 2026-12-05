module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Aurzada, Leif Döring, Helmut H.
   Pitters, "Occupation times and areas derived from random sampling", arXiv:2406.09886,
   https://arxiv.org/abs/2406.09886, DOI: https://doi.org/10.1214/25-aihp1561. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.FunctionalLimit.Donsker
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2406_09886.Sampling
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Arcsine.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Data.NNRat.Encodable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Dirichlet.Factorization
import TauCeti.Probability.Distributions.Dirichlet.Spacing
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Elementary Proof of Lévy's Second Arcsine Law

This module formalizes Section 1.1 (`thm:levysfirstarcsinelaw`, lines 280–318 of
`occupation_time.tex`) of Aurzada–Döring–Pitters
(`arXiv:2406.09886`):

- `Papers.«arxiv-2406.09886».brownianMod`: jointly measurable continuous modification of any
  `IsBrownianReal` process starting identically at `0`.
- `Papers.«arxiv-2406.09886».hasLaw_mul_orderStatistic_eq_partialSums_exp`: Devroye's theorem
  identifying `(T * orderStatistic k U)_{k < m}` in law with `(∑_{j ≤ k} E_j)_{k < m}`.
- `Papers.«arxiv-2406.09886».laplaceStepLaw` and
  `Papers.«arxiv-2406.09886».hasLaw_laplaceWalk_increments`: Brownian increments at exponential
  partial-sum times are i.i.d. symmetric and atomless.
- `Papers.«arxiv-2406.09886».persistence_prob_of_symm_noAtoms`: persistence convolution recursion
  `∑_{j=0}^n p_j p_{n-j} = 1` via the unique argmax index `τ`.
- `Papers.«arxiv-2406.09886».sum_range_centralBinom_mul`,
  `Papers.«arxiv-2406.09886».persistence_prob_eq_centralBinom`, and
  `Papers.«arxiv-2406.09886».integral_pow_arcsineMeasure_eq_centralBinom`: central-binomial
  convolution, persistence probabilities `C(2m, m) / 4^m`, and matching arcsine moments.
- `Papers.«arxiv-2406.09886».levy_second_arcsine_law` and
  `Papers.«arxiv-2406.09886».levy_second_arcsine_law_gluedWienerProcess`: Theorem 1
  (`thm:levysfirstarcsinelaw`) and its non-vacuity witness on `gluedWienerProcess`.

## Source correspondence

- `occupation_time.tex`: Section 1.1 (`sec:arcsine`), Theorem 1
  (`thm:levysfirstarcsinelaw`), equations (`eqn:samplingideabm1`)–(`eqn:samplingideabm2`), lines
  280–318.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset TopologicalSpace
open TauCeti (orderStatistic orderStatistic_def measurable_orderStatistic tupleSpacings
  sum_Iic_tupleSpacings measurable_tupleSpacings)
open TauCeti.Probability (arcsineMeasure integral_pow_arcsineMeasure uniformMeasure
  uniformMeasure_eq_smul dirichletMeasure dirichletNormalize dirichletNormalize_apply
  hasLaw_dirichletNormalize_sum_prod_gammaMeasure_of_iIndepFun
  hasLaw_tupleSpacings_orderStatistics_iid_uniformMeasure ae_pos_gammaMeasure
  ae_pos_sum_pi_gammaMeasure iIndepFun_eval_infinitePi)
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_09886

private lemma sum_filter_lt_eq_range {M : Type*} [AddCommMonoid M] {n k : ℕ} (hkn : k ≤ n)
    (f : ℕ → M) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), f i.val = ∑ r ∈ Finset.range k, f r :=
  Finset.sum_nbij (fun i : Fin n ↦ i.val) (fun _ hi ↦ Finset.mem_range.mpr (by simpa using hi))
    (fun _ _ _ _ hab ↦ Fin.ext hab)
    (fun r hr ↦ ⟨⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) hkn⟩,
      by simp [Finset.mem_range.mp hr], rfl⟩)
    (fun _ _ ↦ rfl)

section BrownianModification

/-- Existence of a measurable null set outside which a Brownian motion has continuous paths,
vanishes at `0`, and agrees with fixed measurable representatives at all nonnegative rationals. -/
theorem exists_brownian_good_null {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsBrownianReal B P) :
    ∃ N : Set Ω, MeasurableSet N ∧ P N = 0 ∧
      ∀ ω, ω ∉ N → Continuous (fun t ↦ B t ω) ∧ B 0 ω = 0 ∧
        ∀ q : ℚ≥0, B (q : ℝ≥0) ω = (hB.aemeasurable (q : ℝ≥0)).mk (B q) ω := by
  have hgood : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω) ∧ B 0 ω = 0 ∧
      ∀ q : ℚ≥0, B (q : ℝ≥0) ω = (hB.aemeasurable (q : ℝ≥0)).mk (B q) ω := by
    filter_upwards [hB.cont, hB.eval_zero_ae_eq_zero,
      ae_all_iff.mpr fun q : ℚ≥0 ↦ (hB.aemeasurable (q : ℝ≥0)).ae_eq_mk] with ω hc h0 hr
    exact ⟨hc, h0, hr⟩
  obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  exact ⟨N, hNm, hN0, fun ω hω ↦ by by_contra hbad; exact hω (hsub hbad)⟩

/-- A jointly measurable, everywhere-continuous modification of a Brownian motion `B` under `P`,
equal to `0` on the exceptional null set (and identically `0` if `¬ IsBrownianReal B P`). -/
noncomputable def brownianMod {Ω : Type*} [MeasurableSpace Ω]
    (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (t : ℝ≥0) (ω : Ω) : ℝ := by
  classical
  exact if hB : IsBrownianReal B P then
    if ω ∈ (exists_brownian_good_null hB).choose then 0 else B t ω
  else 0

/-- The continuous Brownian modification vanishes identically at time `0`. -/
theorem brownianMod_zero {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsBrownianReal B P) (ω : Ω) : brownianMod B P 0 ω = 0 := by
  classical
  simp only [brownianMod, dite_eq_left hB]
  split_ifs with hω
  · rfl
  · exact ((exists_brownian_good_null hB).choose_spec.2.2 ω hω).2.1

/-- Every sample path of `brownianMod B P` is continuous on `ℝ≥0`. -/
theorem continuous_brownianMod {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsBrownianReal B P) (ω : Ω) :
    Continuous (fun t ↦ brownianMod B P t ω) := by
  classical
  simp only [brownianMod, dite_eq_left hB]
  by_cases hω : ω ∈ (exists_brownian_good_null hB).choose
  · simpa [hω] using (continuous_const : Continuous fun _ : ℝ≥0 ↦ (0 : ℝ))
  · simpa [hω] using ((exists_brownian_good_null hB).choose_spec.2.2 ω hω).1

/-- `brownianMod B P` is indistinguishable from `B` under `P`. -/
theorem brownianMod_ae_eq_all {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ t, brownianMod B P t ω = B t ω := by
  classical
  have hcompl : ∀ᵐ ω ∂P, ω ∉ (exists_brownian_good_null hB).choose :=
    ae_iff.mpr (by simpa using (exists_brownian_good_null hB).choose_spec.2.1)
  filter_upwards [hcompl] with ω hω t; simp [brownianMod, hB, hω]

/-- At each time `t : ℝ≥0`, `brownianMod B P t` agrees `P`-almost everywhere with `B t`. -/
theorem brownianMod_ae_eq {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsBrownianReal B P) (t : ℝ≥0) : brownianMod B P t =ᵐ[P] B t :=
  (brownianMod_ae_eq_all hB).mono fun _ hω ↦ hω t

/-- `brownianMod B P` is itself a standard Brownian motion under `P`. -/
theorem isBrownianReal_brownianMod {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsBrownianReal B P) : IsBrownianReal (brownianMod B P) P where
  toIsPreBrownianReal := hB.toIsPreBrownianReal.congr fun t ↦ (brownianMod_ae_eq hB t).symm
  cont := Filter.Eventually.of_forall (continuous_brownianMod hB)

private lemma tendsto_dyadic_floor (t : ℝ≥0) :
    Filter.Tendsto (fun n : ℕ ↦ (((⌊(2 : ℝ) ^ n * (t : ℝ)⌋₊ : ℚ≥0) / 2 ^ n : ℚ≥0) : ℝ≥0))
      Filter.atTop (𝓝 t) := by
  rw [← NNReal.tendsto_coe, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [show ((((⌊(2 : ℝ) ^ n * (t : ℝ)⌋₊ : ℚ≥0) / 2 ^ n : ℚ≥0) : ℝ≥0) : ℝ) =
      (⌊(2 : ℝ) ^ n * (t : ℝ)⌋₊ : ℝ) / (2 : ℝ) ^ n by push_cast; rfl,
    Real.dist_eq, abs_sub_comm, abs_of_nonneg]
  · have hlt := Nat.lt_floor_add_one ((2 : ℝ) ^ n * (t : ℝ))
    have hdiv : (t : ℝ) - (⌊(2 : ℝ) ^ n * (t : ℝ)⌋₊ : ℝ) / (2 : ℝ) ^ n < (1 / 2 : ℝ) ^ n := by
      rw [div_pow, one_pow, sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ h2pos]; linarith
    exact hdiv.trans_le ((pow_le_pow_of_le_one (by positivity) (by norm_num) hn).trans hN.le)
  · rw [sub_nonneg, div_le_iff₀ h2pos]
    simpa [mul_comm] using Nat.floor_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n * (t : ℝ))

/-- Every one-dimensional marginal `brownianMod B P t` is measurable. -/
theorem measurable_brownianMod_eval {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsBrownianReal B P) (t : ℝ≥0) : Measurable (brownianMod B P t) := by
  classical
  have hrat (q : ℚ≥0) : Measurable (brownianMod B P (q : ℝ≥0)) := by
    rw [show brownianMod B P (q : ℝ≥0) = (exists_brownian_good_null hB).chooseᶜ.indicator
        ((hB.aemeasurable (q : ℝ≥0)).mk (B q)) by
      ext ω; simp only [brownianMod, dite_eq_left hB]
      by_cases hω : ω ∈ (exists_brownian_good_null hB).choose
      · simp [hω]
      · simpa [hω] using ((exists_brownian_good_null hB).choose_spec.2.2 ω hω).2.2 q]
    exact (hB.aemeasurable (q : ℝ≥0)).measurable_mk.indicator
      (exists_brownian_good_null hB).choose_spec.1.compl
  exact measurable_of_tendsto_metrizable
    (f := fun n ↦ brownianMod B P ((((⌊(2 : ℝ) ^ n * (t : ℝ)⌋₊ : ℚ≥0) / 2 ^ n : ℚ≥0) : ℝ≥0)))
    (fun n ↦ hrat _) (tendsto_pi_nhds.mpr fun ω ↦
      ((continuous_brownianMod hB ω).tendsto t).comp (tendsto_dyadic_floor t))

/-- `brownianMod B P` is jointly measurable on `Ω × ℝ≥0`. -/
theorem measurable_uncurry_brownianMod {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsBrownianReal B P) :
    Measurable (fun p : Ω × ℝ≥0 ↦ brownianMod B P p.2 p.1) :=
  measurable_uncurry_of_continuous (measurable_brownianMod_eval hB) (continuous_brownianMod hB)

end BrownianModification

section DevroyeSpacing

/-- **Devroye's exponential/order-statistic spacing theorem**: for i.i.d. `uniformMeasure 0 1`
`(U_0, ..., U_{m-1})`, independent `gammaMeasure (m + 1) 1` `T`, and i.i.d. `expMeasure 1`
`(E_0, ..., E_m)`, `(T * orderStatistic k U)_{k < m}` has the same joint law as
`(∑_{j ≤ k} E_j)_{k < m}` (for both `m = 0` and `m ≥ 1`). -/
theorem hasLaw_mul_orderStatistic_eq_partialSums_exp
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    {m : ℕ} {U : Fin m → Ω → ℝ} {T : Ω → ℝ} {E : Fin (m + 1) → Ω' → ℝ}
    (hU_ind : iIndepFun U P) (hU_law : ∀ i, HasLaw (U i) (uniformMeasure 0 1) P)
    (hT_law : HasLaw T (gammaMeasure ((m : ℝ) + 1) 1) P) (hUT : IndepFun (fun ω i ↦ U i ω) T P)
    (hE_ind : iIndepFun E P') (hE_law : ∀ i, HasLaw (E i) (expMeasure 1) P') :
    HasLaw (fun ω (k : Fin m) ↦ T ω * orderStatistic k (fun i ↦ U i ω))
      (P'.map (fun ω (k : Fin m) ↦ ∑ j ∈ Finset.Iic k.castSucc, E j ω)) P := by
  let sp : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (m + 1)) := fun x ↦
    (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (tupleSpacings 0 1 (fun i ↦ orderStatistic i x))
  have hsp : Measurable sp := (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.continuous.measurable.comp
    ((measurable_tupleSpacings 0 1).comp (Measurable.of_eval measurable_orderStatistic))
  have hST := (indepFun_iff_hasLaw_prodMk_prod
    (hasLaw_tupleSpacings_orderStatistics_iid_uniformMeasure hU_ind hU_law) hT_law).mp
    (hUT.comp hsp measurable_id)
  have hE_dir : HasLaw (fun ω ↦ (dirichletNormalize (fun i ↦ E i ω), ∑ i : Fin (m + 1), E i ω))
      ((dirichletMeasure (fun _ : Fin (m + 1) ↦ 1)).prod (gammaMeasure ((m : ℝ) + 1) 1)) P' := by
    simpa only [show ∑ _ : Fin (m + 1), (1 : ℝ) = (m : ℝ) + 1 by simp] using
      hasLaw_dirichletNormalize_sum_prod_gammaMeasure_of_iIndepFun
        (a := fun _ : Fin (m + 1) ↦ (1 : ℝ)) (r := 1) (fun _ ↦ zero_lt_one) zero_lt_one
        hE_ind hE_law
  let Φ : EuclideanSpace ℝ (Fin (m + 1)) × ℝ → (Fin m → ℝ) :=
    fun q k ↦ q.2 * ∑ j ∈ Finset.Iic k.castSucc, q.1 j
  have hΦ : Measurable Φ := Measurable.of_eval fun k ↦ measurable_snd.mul
    (Finset.measurable_sum _ fun j _ ↦ ((EuclideanSpace.proj j).continuous.measurable).comp
      measurable_fst)
  have hLHS : (fun ω (k : Fin m) ↦ T ω * orderStatistic k (fun i ↦ U i ω)) =
      Φ ∘ (fun ω ↦ (sp (fun i ↦ U i ω), T ω)) := by
    ext ω k
    have hsum := sum_Iic_tupleSpacings (0 : ℝ) 1 (fun i ↦ orderStatistic i (fun j ↦ U j ω))
      k.castSucc
    simp only [Fin.snoc_castSucc, sub_zero] at hsum; simp [Φ, sp, hsum]
  have hE_pi : HasLaw (fun ω i ↦ E i ω) (Measure.pi fun _ : Fin (m + 1) ↦ gammaMeasure 1 1) P' :=
    hE_ind.hasLaw_pi hE_law
  have hE_pos : ∀ᵐ ω ∂P', 0 < ∑ i : Fin (m + 1), E i ω := by
    have hpos := ae_pos_sum_pi_gammaMeasure (ι := Fin (m + 1)) (fun _ ↦ 1) (fun _ ↦ 1)
    rw [← hE_pi.map_eq] at hpos
    exact (ae_map_iff hE_pi.aemeasurable (measurableSet_lt measurable_const
      (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i))).mp hpos
  have hRHS : (fun ω (k : Fin m) ↦ ∑ j ∈ Finset.Iic k.castSucc, E j ω) =ᵐ[P']
      Φ ∘ (fun ω ↦ (dirichletNormalize (fun i ↦ E i ω), ∑ i : Fin (m + 1), E i ω)) := by
    filter_upwards [hE_pos] with ω hpos; ext k
    simp only [Function.comp_apply, Φ, dirichletNormalize_apply, ← Finset.sum_div,
      mul_div_cancel₀ _ hpos.ne']
  rw [hLHS, (((hasLaw_map hΦ.aemeasurable).comp hE_dir).congr hRHS).map_eq]
  exact (hasLaw_map hΦ.aemeasurable).comp hST

end DevroyeSpacing

section LaplaceWalk

/-- The step law of the Laplace random walk `B_{E_1}`:
`(expMeasure 1).bind (fun e ↦ gaussianReal 0 e.toNNReal)`. -/
noncomputable def laplaceStepLaw : Measure ℝ :=
  (expMeasure 1).bind (fun e ↦ gaussianReal 0 e.toNNReal)

private lemma measurable_gaussianReal_toNNReal :
    Measurable (fun e : ℝ ↦ gaussianReal 0 e.toNNReal) :=
  measurable_gaussianReal.comp (measurable_const.prodMk measurable_real_toNNReal)

/-- `laplaceStepLaw` is a probability measure. -/
instance isProbabilityMeasure_laplaceStepLaw : IsProbabilityMeasure laplaceStepLaw := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  exact ⟨by rw [laplaceStepLaw, Measure.bind_apply MeasurableSet.univ
    measurable_gaussianReal_toNNReal.aemeasurable]; simp⟩

/-- `laplaceStepLaw` is symmetric under negation. -/
theorem laplaceStepLaw_map_neg : laplaceStepLaw.map Neg.neg = laplaceStepLaw := by
  rw [laplaceStepLaw, Measure.map_bind measurable_gaussianReal_toNNReal.aemeasurable
    measurable_neg.aemeasurable]
  congr 1; funext e; simpa using (gaussianReal_map_neg (μ := (0 : ℝ)) (v := e.toNNReal))

/-- `laplaceStepLaw` has no atoms (`NullSingletonClass`). -/
instance nullSingletonClass_laplaceStepLaw : NullSingletonClass laplaceStepLaw :=
  ⟨fun x ↦ by
    rw [laplaceStepLaw, Measure.bind_apply (measurableSet_singleton x)
      measurable_gaussianReal_toNNReal.aemeasurable, ← lintegral_zero (μ := expMeasure 1)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_pos_gammaMeasure 1 1] with e he
    have : NullSingletonClass (gaussianReal 0 e.toNNReal) :=
      nullSingletonClass_gaussianReal (Real.toNNReal_pos.mpr he).ne'
    simp⟩

private lemma lintegral_fin_prod_eq_prod {n : ℕ} {μ : Fin n → Measure ℝ}
    [∀ i, SigmaFinite (μ i)] {f : Fin n → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → ℝ, ∏ i : Fin n, f i (x i) ∂Measure.pi μ = ∏ i : Fin n, ∫⁻ y : ℝ, f i y ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (measurePreserving_piFinSuccAbove μ 0).symm.lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _), Fin.prod_univ_succ]
    have hrew : (fun p : ℝ × (Fin n → ℝ) ↦
        ∏ i : Fin (n + 1), f i (((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm p) i)) =
        fun p : ℝ × (Fin n → ℝ) ↦ f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j) := by
      ext ⟨a, y⟩; rw [Fin.prod_univ_succ]; simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hmul : ∫⁻ p : ℝ × (Fin n → ℝ), f 0 p.1 * (∏ j : Fin n, f j.succ (p.2 j))
        ∂((μ 0).prod (Measure.pi fun j : Fin n ↦ μ j.succ)) =
        (∫⁻ a, f 0 a ∂μ 0) * ∫⁻ y : Fin n → ℝ, (∏ j : Fin n, f j.succ (y j))
          ∂(Measure.pi fun j : Fin n ↦ μ j.succ) :=
      lintegral_prod_mul (hf 0).aemeasurable (Finset.measurable_prod _ fun (j : Fin n) _ ↦
        (hf j.succ).comp (measurable_pi_apply j)).aemeasurable
    rw [hrew]; simpa only [Fin.zero_succAbove] using hmul.trans (by rw [ih fun j ↦ hf j.succ])

/-- **Laplace random walk increments**: if `B` is a continuous-path Brownian motion with measurable
marginals and `E : Fin m → Ω → ℝ` are i.i.d. `expMeasure 1` independent of `B`, then the sampled
increments `(B (T_{j+1}) - B (T_j))_{j < m}` at `T_k = ∑_{i < k} E_i⁺` have the product law
`Measure.pi fun _ : Fin m ↦ laplaceStepLaw`. -/
theorem hasLaw_laplaceWalk_increments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hB_meas : ∀ t, Measurable (B t))
    (hB_cont : ∀ ω, Continuous (fun t ↦ B t ω))
    {m : ℕ} {E : Fin m → Ω → ℝ}
    (hE_ind : iIndepFun E P) (hE_law : ∀ i, HasLaw (E i) (expMeasure 1) P)
    (hEB : IndepFun (fun ω i ↦ E i ω) (fun ω t ↦ B t ω) P) :
    HasLaw (fun ω (j : Fin m) ↦
      B (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.castSucc < j.succ), (E i ω).toNNReal) ω -
      B (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.castSucc < j.castSucc), (E i ω).toNNReal) ω)
      (Measure.pi fun _ : Fin m ↦ laplaceStepLaw) P := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let 𝓦 := {f : ℝ≥0 → ℝ // Continuous f}
  let Z : Ω → 𝓦 := fun ω ↦ ⟨fun t ↦ B t ω, hB_cont ω⟩
  have hZ : Measurable Z := (measurable_pi_iff.mpr hB_meas).subtype_mk
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  have heval : Measurable (fun p : 𝓦 × ℝ≥0 ↦ p.1.1 p.2) :=
    measurable_uncurry_of_continuous (fun t ↦ (measurable_pi_apply t).comp measurable_subtype_coe)
      (fun f ↦ f.2)
  have hEZ : IndepFun (fun ω i ↦ E i ω) Z P := by
    rw [IndepFun_iff_Indep] at hEB ⊢
    simpa [Subtype.instMeasurableSpace, MeasurableSpace.comap_comp, Function.comp_def] using hEB
  let T : (Fin m → ℝ) → Fin (m + 1) → ℝ≥0 := fun e k ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.castSucc < k), (e i).toNNReal
  have hT_meas (k : Fin (m + 1)) : Measurable (fun e : Fin m → ℝ ↦ T e k) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_real_toNNReal.comp (measurable_pi_apply i)
  have hT_mono (e : Fin m → ℝ) : Monotone (T e) := fun _ _ hk ↦
    Finset.sum_le_sum_of_subset fun _ hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact lt_of_lt_of_le hi hk
  have hT_succ (e : Fin m → ℝ) (j : Fin m) : T e j.succ = T e j.castSucc + (e j).toNNReal := by
    have hfilt : Finset.univ.filter (fun i : Fin m ↦ i.castSucc < j.succ) =
        insert j (Finset.univ.filter (fun i : Fin m ↦ i.castSucc < j.castSucc)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]; omega
    have hnot : j ∉ Finset.univ.filter (fun i : Fin m ↦ i.castSucc < j.castSucc) := by simp
    simp only [T, hfilt, Finset.sum_insert hnot, add_comm]
  let G : 𝓦 × (Fin m → ℝ) → (Fin m → ℝ) := fun p j ↦
    p.1.1 (T p.2 j.succ) - p.1.1 (T p.2 j.castSucc)
  have hG : Measurable G := Measurable.of_eval fun j ↦
    (heval.comp (measurable_fst.prodMk ((hT_meas j.succ).comp measurable_snd))).sub
      (heval.comp (measurable_fst.prodMk ((hT_meas j.castSucc).comp measurable_snd)))
  have hG_law : HasLaw G (Measure.pi fun _ : Fin m ↦ laplaceStepLaw)
      ((P.map Z).prod (Measure.pi fun _ : Fin m ↦ expMeasure 1)) := by
    refine ⟨hG.aemeasurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    have hpi_s : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
    rw [Measure.map_apply hG hpi_s, Measure.prod_apply_symm (hG hpi_s)]
    have hfiber (e : Fin m → ℝ) : (P.map Z) ((Prod.mk · e) ⁻¹' (G ⁻¹' Set.univ.pi s)) =
        ∏ j : Fin m, gaussianReal 0 (e j).toNNReal (s j) := by
      have hfm : Measurable (fun w : 𝓦 ↦ fun j : Fin m ↦
          w.1 (T e j.succ) - w.1 (T e j.castSucc)) := Measurable.of_eval fun j ↦
        (heval.comp (measurable_id.prodMk measurable_const)).sub
          (heval.comp (measurable_id.prodMk measurable_const))
      rw [show (Prod.mk · e) ⁻¹' (G ⁻¹' Set.univ.pi s) =
          (fun w : 𝓦 ↦ fun j : Fin m ↦ w.1 (T e j.succ) - w.1 (T e j.castSucc)) ⁻¹'
            Set.univ.pi s from rfl, Measure.map_apply hZ (hfm hpi_s)]
      have hinc_law (j : Fin m) : HasLaw (fun ω ↦ B (T e j.succ) ω - B (T e j.castSucc) ω)
          (gaussianReal 0 (e j).toNNReal) P := by
        rw [show (e j).toNNReal = nndist (T e j.succ).1 (T e j.castSucc).1 from NNReal.eq <| by
          change ((e j).toNNReal : ℝ) = dist ((T e j.succ : ℝ≥0) : ℝ) ((T e j.castSucc : ℝ≥0) : ℝ)
          rw [hT_succ e j, NNReal.coe_add, Real.dist_eq, add_sub_cancel_left,
            abs_of_nonneg (NNReal.coe_nonneg _)]]
        exact hB.hasLaw_sub (T e j.succ) (T e j.castSucc)
      have hinc_pi := (hB.hasIndepIncrements m (T e) (hT_mono e)).hasLaw_pi hinc_law
      rw [← Measure.pi_pi, ← hinc_pi.map_eq,
        Measure.map_apply_of_aemeasurable hinc_pi.aemeasurable hpi_s]; rfl
    simp_rw [hfiber]
    rw [lintegral_fin_prod_eq_prod (f := fun j y ↦ gaussianReal 0 y.toNNReal (s j)) fun j ↦
      (Measure.measurable_coe (hs j)).comp measurable_gaussianReal_toNNReal]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [laplaceStepLaw, Measure.bind_apply (hs j) measurable_gaussianReal_toNNReal.aemeasurable]
  exact hG_law.comp ((indepFun_iff_hasLaw_prodMk_prod (hasLaw_map hZ.aemeasurable)
    (hE_ind.hasLaw_pi hE_law)).mp hEZ.symm)

end LaplaceWalk

section PersistenceRecursion

private def finPartialSum {m : ℕ} (x : Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < k), x i

private lemma measurable_finPartialSum (m k : ℕ) :
    Measurable (fun x : Fin m → ℝ ↦ finPartialSum x k) :=
  Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i

private lemma measure_pi_partialSum_eq_zero {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {k l : ℕ} (hkl : k < l) (hln : l ≤ n) :
    (Measure.pi fun _ : Fin n ↦ μ) {x : Fin n → ℝ | finPartialSum x k = finPartialSum x l} = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    let i₀ : Fin (n + 1) := ⟨k, lt_of_lt_of_le hkl hln⟩
    let s : Set (Fin (n + 1) → ℝ) := {x | finPartialSum x k = finPartialSum x l}
    have hs : MeasurableSet s :=
      measurableSet_eq_fun (measurable_finPartialSum _ k) (measurable_finPartialSum _ l)
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i₀).symm
    rw [← (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) i₀).symm.map_eq,
      Measure.map_apply e.measurable hs, Measure.prod_apply_symm (e.measurable hs)]
    have hzero (y : Fin n → ℝ) : μ ((Prod.mk · y) ⁻¹' (e ⁻¹' s)) = 0 := by
      let c : ℝ := finPartialSum (e (0, y)) k -
        ∑ i ∈ (Finset.univ.filter (fun i : Fin (n + 1) ↦ i.val < l)).erase i₀, e (0, y) i
      refine measure_mono_null (fun a ha ↦ ?_) (measure_singleton c)
      simp only [Set.mem_preimage, Set.mem_singleton_iff, s, Set.mem_ofPred_eq] at ha ⊢
      have he_ne {i : Fin (n + 1)} (hne : i ≠ i₀) : e (a, y) i = e (0, y) i := by
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      have hSk : finPartialSum (e (a, y)) k = finPartialSum (e (0, y)) k :=
        Finset.sum_congr rfl fun i hi ↦ he_ne fun h ↦ by
          have := (Finset.mem_filter.mp hi).2; subst h; simp [i₀] at this
      have hSl : finPartialSum (e (a, y)) l = a +
          ∑ i ∈ (Finset.univ.filter (fun i : Fin (n + 1) ↦ i.val < l)).erase i₀, e (0, y) i := by
        dsimp only [finPartialSum]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hkl⟩)]
        refine congrArg₂ (· + ·) (by simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply])
          (Finset.sum_congr rfl fun i hi ↦ he_ne (Finset.mem_erase.mp hi).1)
      rw [hSk, hSl] at ha; linarith
    simp [hzero]

/-- **Persistence recursion for symmetric atomless random walks**: if `ξ : ℕ → Ω → ℝ` are i.i.d.
symmetric and `NullSingletonClass (P.map (ξ 0))`, then the persistence probabilities
`p n = P.real {ω | ∀ k ∈ Finset.Icc 1 n, 0 < ∑ i ∈ Finset.range k, ξ i ω}` satisfy
`∑ j ∈ Finset.range (n + 1), p j * p (n - j) = 1` for every `n : ℕ`. -/
theorem persistence_prob_of_symm_noAtoms {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    (hξ_ind : iIndepFun ξ P) (hξ_id : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hξ_symm : (P.map (ξ 0)).map Neg.neg = P.map (ξ 0))
    (hξ_noAtoms : NullSingletonClass (P.map (ξ 0))) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
      P.real {ω | ∀ k ∈ Finset.Icc 1 j, 0 < ∑ i ∈ Finset.range k, ξ i ω} *
      P.real {ω | ∀ k ∈ Finset.Icc 1 (n - j), 0 < ∑ i ∈ Finset.range k, ξ i ω} = 1 := by
  let μ : Measure ℝ := P.map (ξ 0)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hξ_id 0).aemeasurable_fst).mpr inferInstance
  have : NullSingletonClass μ := hξ_noAtoms
  let μPi (m : ℕ) : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ μ
  let Pset (m : ℕ) : Set (Fin m → ℝ) := {x | ∀ k ∈ Finset.Icc 1 m, 0 < finPartialSum x k}
  have hPset_meas (m : ℕ) : MeasurableSet (Pset m) := by
    rw [show Pset m = ⋂ k ∈ Finset.Icc 1 m, {x : Fin m → ℝ | 0 < finPartialSum x k} by
      ext; simp [Pset]]
    exact MeasurableSet.biInter (Set.to_countable _) fun k _ ↦
      measurableSet_lt measurable_const (measurable_finPartialSum m k)
  have hprob_eq (m : ℕ) :
      P.real {ω | ∀ k ∈ Finset.Icc 1 m, 0 < ∑ i ∈ Finset.range k, ξ i ω} =
        (μPi m).real (Pset m) := by
    have hlaw := (hξ_ind.precomp Fin.val_injective).hasLaw_pi fun i : Fin m ↦
      ⟨(hξ_id i).aemeasurable_fst, (hξ_id i).map_eq⟩
    rw [← hlaw.measureReal_eq (hPset_meas m)]
    congr 1; ext ω; simp only [Set.mem_ofPred_eq]
    exact forall₂_congr fun k hk ↦ by
      rw [finPartialSum, sum_filter_lt_eq_range (Finset.mem_Icc.mp hk).2 (fun i ↦ ξ i ω)]
  simp_rw [hprob_eq]
  let E (j : ℕ) : Set (Fin n → ℝ) :=
    {x | ∀ k ∈ Finset.range (n + 1), k ≠ j → finPartialSum x k < finPartialSum x j}
  have hE_meas (j : ℕ) : MeasurableSet (E j) := by
    rw [show E j = ⋂ k ∈ (Finset.range (n + 1)).erase j,
        {x | finPartialSum x k < finPartialSum x j} by
      ext x; simp only [E, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_erase, Finset.mem_range]
      exact ⟨fun h k hk ↦ h k hk.2 hk.1, fun h k hk hne ↦ h k ⟨hne, hk⟩⟩]
    exact MeasurableSet.biInter (Set.to_countable _) fun k _ ↦
      measurableSet_lt (measurable_finPartialSum n k) (measurable_finPartialSum n j)
  have hE_disj : Set.PairwiseDisjoint (↑(Finset.range (n + 1)) : Set ℕ) E :=
    fun j₁ _ j₂ hj₂ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
      linarith [hx₁ j₂ (Finset.mem_coe.mp hj₂) hne.symm, hx₂ j₁ (Finset.mem_coe.mp ‹_›) hne]
  have hno_ties : (μPi n) (⋃ j ∈ Finset.range (n + 1), E j)ᶜ = 0 := by
    have hsub : (⋃ j ∈ Finset.range (n + 1), E j)ᶜ ⊆ ⋃ k ∈ Finset.range (n + 1),
        ⋃ l ∈ Finset.range (n + 1), if k < l then {x | finPartialSum x k = finPartialSum x l}
        else ∅ := by
      intro x hx; by_contra hnot
      obtain ⟨j, hj, hmax⟩ := (Finset.range (n + 1)).exists_max_image (finPartialSum x)
        ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
      refine hx (Set.mem_biUnion hj fun k hk hne ↦ lt_of_le_of_ne (hmax k hk) fun heq ↦ hnot ?_)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Set.mem_biUnion hk (Set.mem_biUnion hj (by simpa [hlt] using heq))
      · exact Set.mem_biUnion hj (Set.mem_biUnion hk (by simpa [hgt] using heq.symm))
    refine measure_mono_null hsub <|
      (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun _ _ ↦
        (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun l hl ↦ ?_
    split_ifs with hkl
    · exact measure_pi_partialSum_eq_zero hkl (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
    · simp
  have hsum_E : ∑ j ∈ Finset.range (n + 1), (μPi n).real (E j) = 1 := by
    rw [← measureReal_biUnion_finset hE_disj (fun j _ ↦ hE_meas j)]
    have hfull := measure_add_measure_compl
      (Finset.measurableSet_biUnion (Finset.range (n + 1)) fun j _ ↦ hE_meas j) (μ := μPi n)
    rw [hno_ties, add_zero, measure_univ] at hfull
    rw [Measure.real, hfull, ENNReal.toReal_one]
  have hfactor (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
      (μPi n).real (E j) = (μPi j).real (Pset j) * (μPi (n - j)).real (Pset (n - j)) := by
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    let eFin : Fin j ⊕ Fin (n - j) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hjn))
    let φ : (Fin j → ℝ) × (Fin (n - j) → ℝ) ≃ᵐ (Fin n → ℝ) :=
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin j ⊕ Fin (n - j) ↦ ℝ)).symm.trans
        (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) eFin)
    have hmp_φ : MeasurePreserving φ ((μPi j).prod (μPi (n - j))) (μPi n) :=
      (measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) eFin).comp
        (measurePreserving_sumPiEquivProdPi_symm (μ := fun _ : Fin j ⊕ Fin (n - j) ↦ μ))
    have hφ_left (a : Fin j → ℝ) (b : Fin (n - j) → ℝ) (r : Fin j) :
        φ (a, b) ⟨r.val, lt_of_lt_of_le r.isLt hjn⟩ = a r := by
      rw [show (⟨r.val, lt_of_lt_of_le r.isLt hjn⟩ : Fin n) = eFin (Sum.inl r) by ext; simp [eFin]]
      change (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eFin) _ (eFin (Sum.inl r)) = a r
      rw [MeasurableEquiv.piCongrLeft_apply_apply]; rfl
    have hφ_right (a : Fin j → ℝ) (b : Fin (n - j) → ℝ) (r : Fin (n - j)) :
        φ (a, b) ⟨j + r.val, by omega⟩ = b r := by
      rw [show (⟨j + r.val, by omega⟩ : Fin n) = eFin (Sum.inr r) by ext; simp [eFin]]
      change (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eFin) _ (eFin (Sum.inr r)) = b r
      rw [MeasurableEquiv.piCongrLeft_apply_apply]; rfl
    have hpre : φ ⁻¹' E j = ((fun a : Fin j → ℝ ↦ a ∘ Fin.rev) ⁻¹' Pset j) ×ˢ
        ((fun b : Fin (n - j) → ℝ ↦ fun i ↦ -b i) ⁻¹' Pset (n - j)) := by
      ext ⟨a, b⟩
      simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, Set.mem_prod, Pset]
      have hdiff_left (k : ℕ) (hk : k < j) :
          finPartialSum (φ (a, b)) j - finPartialSum (φ (a, b)) k =
            finPartialSum (a ∘ Fin.rev) (j - k) := by
        rw [finPartialSum, finPartialSum, finPartialSum,
          show (Finset.univ.filter fun i : Fin n ↦ i.val < j) =
              (Finset.univ.filter fun i : Fin n ↦ i.val < k) ∪
              (Finset.univ.filter fun i : Fin n ↦ k ≤ i.val ∧ i.val < j) by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega,
          Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega),
          add_sub_cancel_left]
        refine Finset.sum_nbij (fun i : Fin n ↦ (⟨j - 1 - i.val, by omega⟩ : Fin j))
          (fun i hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega)
          (fun i₁ h₁ i₂ h₂ heq ↦ by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
            exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
          (fun r hr ↦ ⟨⟨j - 1 - r.val, by omega⟩, by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; omega,
            Fin.ext (by dsimp; omega)⟩)
          (fun i hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            have hlt : j - 1 - i.val < j := by omega
            have hidx : i = ⟨(Fin.rev ⟨j - 1 - i.val, hlt⟩).val,
                lt_of_lt_of_le (Fin.rev ⟨j - 1 - i.val, hlt⟩).isLt hjn⟩ := by
              ext; simp [Fin.val_rev]; omega
            conv_lhs => rw [hidx]
            exact hφ_left a b _)
      have hdiff_right (k : ℕ) (hjk : j < k) (hkn : k ≤ n) :
          finPartialSum (φ (a, b)) j - finPartialSum (φ (a, b)) k =
            finPartialSum (fun i ↦ -b i) (k - j) := by
        rw [finPartialSum, finPartialSum, finPartialSum,
          show (Finset.univ.filter fun i : Fin n ↦ i.val < k) =
              (Finset.univ.filter fun i : Fin n ↦ i.val < j) ∪
              (Finset.univ.filter fun i : Fin n ↦ j ≤ i.val ∧ i.val < k) by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega,
          Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega),
          sub_add_cancel_left, ← Finset.sum_neg_distrib]
        refine Finset.sum_nbij (fun i : Fin n ↦ (⟨i.val - j, by omega⟩ : Fin (n - j)))
          (fun i hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega)
          (fun i₁ h₁ i₂ h₂ heq ↦ by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
            exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
          (fun r hr ↦ ⟨⟨j + r.val, by omega⟩, by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; omega,
            Fin.ext (by dsimp; omega)⟩)
          (fun i hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            have hidx : i = ⟨j + (⟨i.val - j, by omega⟩ : Fin (n - j)).val, by omega⟩ := by
              ext; dsimp; omega
            conv_lhs => rw [hidx]
            exact congrArg Neg.neg (hφ_right a b _))
      refine ⟨fun h ↦ ⟨fun m hm ↦ ?_, fun r hr ↦ ?_⟩, fun ⟨hA, hB⟩ k hk hne ↦ ?_⟩
      · have ⟨hm1, hmj⟩ := Finset.mem_Icc.mp hm
        have hd := hdiff_left (j - m) (by omega); rw [Nat.sub_sub_self hmj] at hd
        linarith [h (j - m) (Finset.mem_range.mpr (by omega)) (by omega)]
      · have ⟨hr1, hrn⟩ := Finset.mem_Icc.mp hr
        have hd := hdiff_right (j + r) (by omega) (by omega); rw [Nat.add_sub_cancel_left] at hd
        linarith [h (j + r) (Finset.mem_range.mpr (by omega)) (by omega)]
      · have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rcases lt_or_gt_of_ne hne with hkj | hjk
        · linarith [hA (j - k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), hdiff_left k hkj]
        · linarith [hB (k - j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), hdiff_right k hjk hkn]
    have hrev_mp : MeasurePreserving (fun a : Fin j → ℝ ↦ a ∘ Fin.rev) (μPi j) (μPi j) := by
      rw [show (fun a : Fin j → ℝ ↦ a ∘ Fin.rev) =
          MeasurableEquiv.piCongrLeft (fun _ : Fin j ↦ ℝ) Fin.revPerm by
        ext a x; conv_rhs => rw [show x = Fin.revPerm x.rev by simp]
        rw [MeasurableEquiv.piCongrLeft_apply_apply]; rfl]
      exact measurePreserving_piCongrLeft (fun _ : Fin j ↦ μ) Fin.revPerm
    have hneg_mp : MeasurePreserving (fun b : Fin (n - j) → ℝ ↦ fun i ↦ -b i)
        (μPi (n - j)) (μPi (n - j)) :=
      ⟨Measurable.of_eval fun i ↦ (measurable_pi_apply i).neg, by
        rw [Measure.pi_map_pi (fun _ ↦ measurable_neg.aemeasurable)]; simp only [μ, hξ_symm]; rfl⟩
    rw [← hmp_φ.measureReal_preimage (hE_meas j).nullMeasurableSet, hpre,
      Measure.real, Measure.prod_prod, ENNReal.toReal_mul,
      hrev_mp.measure_preimage (hPset_meas j).nullMeasurableSet,
      hneg_mp.measure_preimage (hPset_meas (n - j)).nullMeasurableSet]; rfl
  rw [← hsum_E]; exact Finset.sum_congr rfl fun j hj ↦ (hfactor j hj).symm

end PersistenceRecursion

section CentralBinomialAndMoments

/-- **Central binomial convolution identity**:
`∑ j ∈ Finset.range (n + 1), j.centralBinom * (n - j).centralBinom = 4 ^ n`. -/
theorem sum_range_centralBinom_mul (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), j.centralBinom * (n - j).centralBinom = 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∑ k ∈ Finset.range (n + 2), k * k.centralBinom * (n + 1 - k).centralBinom =
        ∑ j ∈ Finset.range (n + 1), 2 * (2 * j + 1) * j.centralBinom * (n - j).centralBinom := by
      rw [Finset.sum_range_succ']; simp only [zero_mul, add_zero, Nat.add_sub_add_right]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.succ_mul_centralBinom_succ]
    have h2 : ∑ k ∈ Finset.range (n + 2),
        (n + 1 - k) * k.centralBinom * (n + 1 - k).centralBinom =
        ∑ j ∈ Finset.range (n + 1),
          2 * (2 * (n - j) + 1) * j.centralBinom * (n - j).centralBinom := by
      rw [Finset.sum_range_succ]; simp only [Nat.sub_self, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show n + 1 - j = (n - j) + 1 by omega, mul_right_comm, Nat.succ_mul_centralBinom_succ]
      ring
    have hadd : (n + 1) * ∑ k ∈ Finset.range (n + 2), k.centralBinom * (n + 1 - k).centralBinom =
        (n + 1) * (4 * ∑ j ∈ Finset.range (n + 1), j.centralBinom * (n - j).centralBinom) := by
      calc (n + 1) * ∑ k ∈ Finset.range (n + 2), k.centralBinom * (n + 1 - k).centralBinom
          = ∑ k ∈ Finset.range (n + 2), (k * k.centralBinom * (n + 1 - k).centralBinom +
              (n + 1 - k) * k.centralBinom * (n + 1 - k).centralBinom) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hkn : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [← add_mul, ← add_mul, Nat.add_sub_of_le hkn, mul_assoc]
        _ = ∑ j ∈ Finset.range (n + 1),
              (2 * (2 * j + 1) * j.centralBinom * (n - j).centralBinom +
               2 * (2 * (n - j) + 1) * j.centralBinom * (n - j).centralBinom) := by
            rw [Finset.sum_add_distrib, h1, h2, ← Finset.sum_add_distrib]
        _ = (n + 1) * (4 * ∑ j ∈ Finset.range (n + 1), j.centralBinom * (n - j).centralBinom) := by
            rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            calc _ = 4 * (j + (n - j) + 1) * (j.centralBinom * (n - j).centralBinom) := by ring
              _ = _ := by rw [Nat.add_sub_of_le hjn]; ring
    rw [Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) hadd, ih, pow_succ']

/-- Normalized real form of the central binomial convolution identity. -/
theorem sum_range_centralBinom_div_four_pow (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
      ((j.centralBinom : ℝ) / 4 ^ j) * (((n - j).centralBinom : ℝ) / 4 ^ (n - j)) = 1 := by
  have hcast : (∑ j ∈ Finset.range (n + 1),
      (j.centralBinom : ℝ) * ((n - j).centralBinom : ℝ)) = (4 : ℝ) ^ n := by
    exact_mod_cast sum_range_centralBinom_mul n
  rw [Finset.sum_congr rfl fun j hj ↦ by
      rw [div_mul_div_comm, ← pow_add,
        Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))],
    ← Finset.sum_div, hcast, div_self (by positivity)]

/-- Any sequence `p : ℕ → ℝ` with `0 ≤ p 0` solving `∑_{j=0}^n p j * p (n - j) = 1` for all `n`
equals `m ↦ (m.centralBinom : ℝ) / 4 ^ m`. -/
theorem eq_centralBinom_div_four_pow_of_conv {p : ℕ → ℝ} (hp0 : 0 ≤ p 0)
    (hrec : ∀ n, ∑ j ∈ Finset.range (n + 1), p j * p (n - j) = 1) (m : ℕ) :
    p m = (m.centralBinom : ℝ) / 4 ^ m := by
  let a : ℕ → ℝ := fun k ↦ (k.centralBinom : ℝ) / 4 ^ k
  have ha0 : a 0 = 1 := by simp [a]
  have hp0_eq : p 0 = 1 := by have h0 := hrec 0; simp at h0; nlinarith [sq_nonneg (p 0 - 1)]
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => exact hp0_eq.trans ha0.symm
    | succ m =>
      have hp_eq := hrec (m + 1)
      have ha_eq : ∑ j ∈ Finset.range (m + 2), a j * a (m + 1 - j) = 1 :=
        sum_range_centralBinom_div_four_pow (m + 1)
      rw [Finset.sum_range_succ, Finset.sum_range_succ'] at hp_eq ha_eq
      simp only [Nat.sub_self, Nat.sub_zero, hp0_eq, ha0, mul_one, one_mul] at hp_eq ha_eq
      have hmid : ∑ j ∈ Finset.range m, p (j + 1) * p (m + 1 - (j + 1)) =
          ∑ j ∈ Finset.range m, a (j + 1) * a (m + 1 - (j + 1)) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have := Finset.mem_range.mp hj
          rw [ih (j + 1) (by omega), ih (m + 1 - (j + 1)) (by omega)]
      linarith

/-- Explicit formula `p m = (m.centralBinom : ℝ) / 4 ^ m` for the persistence probabilities of an
i.i.d. symmetric atomless random walk. -/
theorem persistence_prob_eq_centralBinom {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    (hξ_ind : iIndepFun ξ P) (hξ_id : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hξ_symm : (P.map (ξ 0)).map Neg.neg = P.map (ξ 0))
    (hξ_noAtoms : NullSingletonClass (P.map (ξ 0))) (m : ℕ) :
    P.real {ω | ∀ k ∈ Finset.Icc 1 m, 0 < ∑ i ∈ Finset.range k, ξ i ω} =
      (m.centralBinom : ℝ) / 4 ^ m :=
  eq_centralBinom_div_four_pow_of_conv measureReal_nonneg
    (persistence_prob_of_symm_noAtoms hξ_ind hξ_id hξ_symm hξ_noAtoms) m

/-- The `m`-th moment of `TauCeti.Probability.arcsineMeasure` equals
`(m.centralBinom : ℝ) / 4 ^ m`. -/
theorem integral_pow_arcsineMeasure_eq_centralBinom (m : ℕ) :
    ∫ x, x ^ m ∂TauCeti.Probability.arcsineMeasure = (m.centralBinom : ℝ) / 4 ^ m := by
  rw [integral_pow_arcsineMeasure, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one,
    mul_one, add_comm (1 : ℝ) (m : ℝ), Real.Gamma_nat_eq_factorial]
  have hg0 : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  induction m with
  | zero =>
    rw [Nat.cast_zero, add_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_self hg0]; simp
  | succ m ih =>
    have hrec : ((m : ℝ) + 1) * ((m + 1).centralBinom : ℝ) =
        2 * (2 * (m : ℝ) + 1) * (m.centralBinom : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    have hfac0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ, pow_succ]
    calc (1 / 2 + (m : ℝ)) * Real.Gamma (1 / 2 + (m : ℝ)) /
            (Real.Gamma (1 / 2) * (((m : ℝ) + 1) * (m.factorial : ℝ)))
        = ((1 / 2 + (m : ℝ)) / ((m : ℝ) + 1)) *
            (Real.Gamma (1 / 2 + (m : ℝ)) / (Real.Gamma (1 / 2) * (m.factorial : ℝ))) := by
          field_simp
      _ = ((1 / 2 + (m : ℝ)) / ((m : ℝ) + 1)) * ((m.centralBinom : ℝ) / 4 ^ m) := by rw [ih]
      _ = ((m + 1).centralBinom : ℝ) / (4 ^ m * 4) := by field_simp; linarith

end CentralBinomialAndMoments

section LevySecondArcsineLaw

private lemma measurableSet_forall_pos {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {f : ι → α → ℝ} (hf : ∀ i, Measurable (f i)) : MeasurableSet {x : α | ∀ i, 0 < f i x} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (hf i)

private lemma measure_brownian_pos_scale {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {m : ℕ} (a : Fin m → ℝ≥0)
    {c : ℝ≥0} (hc : c ≠ 0) :
    P {ω | ∀ k : Fin m, 0 < B (a k) ω} = P {ω | ∀ k : Fin m, 0 < B (c * a k) ω} := by
  let I : Finset ℝ≥0 := Finset.univ.image a
  have hS : MeasurableSet
      {x : I → ℝ | ∀ k : Fin m, 0 < x ⟨a k, Finset.mem_image_of_mem a (Finset.mem_univ k)⟩} :=
    measurableSet_forall_pos fun _ ↦ measurable_pi_apply _
  have hc_pos : (0 : ℝ) < (√(c : ℝ))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)))
  simpa only [Set.preimage_ofPred_eq, Finset.restrict_def, mul_pos_iff_of_pos_left hc_pos] using
    ((hB.hasLaw I).measure_eq hS).trans ((hB.smul hc).hasLaw I |>.measure_eq hS).symm

private theorem levy_second_arcsine_law_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    HasLaw (occupationTime (volume.restrict (Set.Ioc (0 : ℝ) 1))
      (fun s ω ↦ B s.toNNReal ω) (Set.Ioi 0)) arcsineMeasure P := by
  let Bm := brownianMod B P
  let α : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hBm := isBrownianReal_brownianMod hB
  have hBm_meas := measurable_brownianMod_eval hB
  have hBm_cont := continuous_brownianMod hB
  have hBm_joint := measurable_uncurry_brownianMod hB
  refine HasLaw.congr (X := occupationTime α (fun s ω ↦ Bm s.toNNReal ω) (Set.Ioi 0)) ?_
    (by filter_upwards [brownianMod_ae_eq_all hB] with ω hω
        simp only [occupationTime_def, α, Bm, hω])
  have hα_univ : α Set.univ = 1 := by simp [α, Real.volume_Ioc]
  have hα_ne : α ≠ 0 := fun h0 ↦ by
    simpa [hα_univ] using congrArg (fun μ : Measure ℝ ↦ μ Set.univ) h0
  have hα_fin : IsFiniteMeasure α := ⟨by rw [hα_univ]; exact ENNReal.one_lt_top⟩
  have hα_norm : (α Set.univ)⁻¹ • α = uniformMeasure 0 1 := by
    rw [hα_univ, inv_one, one_smul, uniformMeasure_eq_smul]; simp [α]
  let oc : Ω → ℝ := occupationTime α (fun s ω ↦ Bm s.toNNReal ω) (Set.Ioi 0)
  have hoc_meas : Measurable oc := measurable_occupationTime (X := fun (s : ℝ) ω ↦ Bm s.toNNReal ω)
    (hBm_joint.comp (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd)))
    measurableSet_Ioi
  refine eq_arcsineMeasure_of_moments hoc_meas.aemeasurable
    (Filter.Eventually.of_forall fun ω ↦ ⟨occupationTime_nonneg _ _ _ ω, by
      simpa [Measure.real, hα_univ] using occupationTime_le_measureReal_univ (α := α)
        (fun s ω ↦ Bm s.toNNReal ω) (S := Set.Ioi 0) ω⟩) fun m ↦ ?_
  rw [integral_pow_arcsineMeasure_eq_centralBinom m]
  let μU : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1
  let μT : Measure ℝ := gammaMeasure ((m : ℝ) + 1) 1
  have : IsProbabilityMeasure μT := isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one
  let Q : Measure (Ω × (Fin m → ℝ) × ℝ) := P.prod (μU.prod μT)
  have hQ_int : ∫ ω, oc ω ^ m ∂P =
      ∫ p, (occupationTime α (fun s p ↦ Bm s.toNNReal p.1) (Set.Ioi 0) p) ^ m ∂Q :=
    ((measurePreserving_fst (μ := P) (ν := μU.prod μT)).hasLaw.integral_comp
      (f := fun ω ↦ oc ω ^ m) (hoc_meas.pow_const m).aestronglyMeasurable).symm
  rw [hQ_int]
  have hU_mp : MeasurePreserving (fun p : Ω × (Fin m → ℝ) × ℝ ↦ p.2.1) Q μU :=
    measurePreserving_fst.comp measurePreserving_snd
  have hU_law (i : Fin m) :
      HasLaw (fun p : Ω × (Fin m → ℝ) × ℝ ↦ p.2.1 i) ((α Set.univ)⁻¹ • α) Q := by
    rw [hα_norm]; exact ((measurePreserving_eval _ i).comp hU_mp).hasLaw
  rw [sampling_indicator_moment_of_continuous hα_ne
      (X := fun (s : ℝ) (p : Ω × (Fin m → ℝ) × ℝ) ↦ Bm s.toNNReal p.1)
      (fun s ↦ (hBm_meas s.toNNReal).comp measurable_fst)
      (fun p ↦ (hBm_cont p.1).comp continuous_real_toNNReal) measurableSet_Ioi
      ((iIndepFun_iff_hasLaw_pi_pi fun i ↦ by rw [← hα_norm]; exact hU_law i).mpr hU_mp.hasLaw)
      hU_law (indepFun_prod (μ := P) (ν := μU.prod μT)
        (measurable_pi_iff.mpr fun (s : ℝ) ↦ hBm_meas s.toNNReal) measurable_fst).symm,
    show α.real Set.univ = 1 by simp [Measure.real, hα_univ], one_pow, one_mul,
    show {p : Ω × (Fin m → ℝ) × ℝ | ∀ i : Fin m, Bm (p.2.1 i).toNNReal p.1 ∈ Set.Ioi 0} =
        {p | ∀ k : Fin m, 0 < Bm (orderStatistic k p.2.1).toNNReal p.1} by
      ext ⟨ω, u, t⟩; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, orderStatistic_def]
      exact (Tuple.sort u).forall_congr_right.symm]
  have hscale_eq :
      Q {p | ∀ k : Fin m, 0 < Bm (orderStatistic k p.2.1).toNNReal p.1} =
      Q {p | ∀ k : Fin m, 0 < Bm (p.2.2 * orderStatistic k p.2.1).toNNReal p.1} := by
    have hm1 : MeasurableSet
        {p : Ω × (Fin m → ℝ) × ℝ | ∀ k : Fin m, 0 < Bm (orderStatistic k p.2.1).toNNReal p.1} :=
      measurableSet_forall_pos fun k : Fin m ↦ hBm_joint.comp (measurable_fst.prodMk
        (measurable_real_toNNReal.comp
          ((measurable_orderStatistic k).comp (measurable_fst.comp measurable_snd))))
    have hm2 : MeasurableSet
        {p : Ω × (Fin m → ℝ) × ℝ |
          ∀ k : Fin m, 0 < Bm (p.2.2 * orderStatistic k p.2.1).toNNReal p.1} :=
      measurableSet_forall_pos fun k : Fin m ↦ hBm_joint.comp (measurable_fst.prodMk
        (measurable_real_toNNReal.comp ((measurable_snd.comp measurable_snd).mul
          ((measurable_orderStatistic k).comp (measurable_fst.comp measurable_snd)))))
    rw [Measure.prod_apply_symm hm1, Measure.prod_apply_symm hm2]
    refine lintegral_congr_ae ?_
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae
      (ae_pos_gammaMeasure ((m : ℝ) + 1) 1)] with ⟨u, t⟩ ht
    simpa only [Set.preimage_ofPred_eq, Real.toNNReal_mul ht.le] using
      measure_brownian_pos_scale hBm (fun k ↦ (orderStatistic k u).toNNReal)
        (by simpa [Real.toNNReal_eq_zero] using ht)
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let eLaw : ℕ → Measure ℝ := fun _ ↦ expMeasure 1
  let Pwalk : Measure (Ω × (ℕ → ℝ)) := P.prod (Measure.infinitePi eLaw)
  have hdev_prob :
      Q {p | ∀ k : Fin m, 0 < Bm (p.2.2 * orderStatistic k p.2.1).toNNReal p.1} =
      Pwalk {p | ∀ k : Fin m, 0 < Bm (∑ i ∈ Finset.range (k.val + 1), (p.2 i).toNNReal) p.1} := by
    have hU'_law (i : Fin m) : HasLaw (fun q : (Fin m → ℝ) × ℝ ↦ q.1 i) (uniformMeasure 0 1)
        (μU.prod μT) :=
      ((measurePreserving_eval (fun _ : Fin m ↦ uniformMeasure 0 1) i).comp
        measurePreserving_fst).hasLaw
    have hdev := (hasLaw_mul_orderStatistic_eq_partialSums_exp
      ((iIndepFun_iff_hasLaw_pi_pi hU'_law).mpr measurePreserving_fst.hasLaw)
      hU'_law measurePreserving_snd.hasLaw (indepFun_prod measurable_id measurable_id)
      ((iIndepFun_eval_infinitePi eLaw).precomp Fin.val_injective)
      (fun i ↦ (measurePreserving_eval_infinitePi eLaw i.val).hasLaw)).map_eq
    have hA_meas : MeasurableSet
        {p : Ω × (Fin m → ℝ) | ∀ k : Fin m, 0 < Bm (p.2 k).toNNReal p.1} :=
      measurableSet_forall_pos fun k : Fin m ↦ hBm_joint.comp (measurable_fst.prodMk
        (measurable_real_toNNReal.comp ((measurable_pi_apply k).comp measurable_snd)))
    have hmap_prod {β : Type} [MeasurableSpace β] (ν : Measure β) [SFinite ν]
        (g : β → Fin m → ℝ) (hg : Measurable g) :
        (P.prod (ν.map g)) {p | ∀ k : Fin m, 0 < Bm (p.2 k).toNNReal p.1} =
          (P.prod ν) {p | ∀ k : Fin m, 0 < Bm (g p.2 k).toNNReal p.1} := by
      conv_lhs => rw [← Measure.map_id (μ := P)]
      rw [Measure.map_prod_map _ _ measurable_id hg,
        Measure.map_apply (measurable_id.prodMap hg) hA_meas]; rfl
    have h1 := (hmap_prod (μU.prod μT) (fun q k ↦ q.2 * orderStatistic k q.1)
      (Measurable.of_eval fun k ↦
        measurable_snd.mul ((measurable_orderStatistic k).comp measurable_fst))).symm
    have h2 := hmap_prod (Measure.infinitePi eLaw) (fun e k ↦ ∑ j ∈ Finset.Iic k.castSucc, e j.val)
      (Measurable.of_eval fun k ↦ Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j.val)
    change (P.prod (μU.prod μT)) _ = _
    rw [h1, hdev, h2]
    refine measure_congr ?_
    have he_pos : ∀ᵐ p ∂Pwalk, ∀ i : ℕ, 0 ≤ p.2 i := ae_all_iff.mpr fun i ↦
      ((measurePreserving_eval_infinitePi eLaw i).comp
        measurePreserving_snd).quasiMeasurePreserving.ae
        ((ae_pos_gammaMeasure 1 1).mono fun _ h ↦ h.le)
    filter_upwards [he_pos] with ⟨ω, e⟩ he
    refine forall_congr' fun k ↦ ?_
    rw [show (∑ j ∈ Finset.Iic k.castSucc, e j.val).toNNReal =
        ∑ i ∈ Finset.range (k.val + 1), (e i).toNNReal from NNReal.eq <| by
      rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun j _ ↦ he j.val), NNReal.coe_sum,
        show (Finset.Iic k.castSucc : Finset (Fin (m + 1))) =
          Finset.univ.filter (fun j : Fin (m + 1) ↦ j.val < k.val + 1) by
          ext j; simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.le_def, Fin.val_castSucc]; omega,
        sum_filter_lt_eq_range (show k.val + 1 ≤ m + 1 by omega) e]
      exact Finset.sum_congr rfl fun r _ ↦ (Real.coe_toNNReal _ (he r)).symm]
  let Tnat : ℕ → (Ω × (ℕ → ℝ)) → ℝ≥0 := fun k p ↦ ∑ i ∈ Finset.range k, (p.2 i).toNNReal
  let ξ : ℕ → (Ω × (ℕ → ℝ)) → ℝ := fun i p ↦ Bm (Tnat (i + 1) p) p.1 - Bm (Tnat i p) p.1
  have hBm_walk : IsBrownianReal (fun t (p : Ω × (ℕ → ℝ)) ↦ Bm t p.1) Pwalk :=
    ⟨⟨fun I ↦ (hBm.hasLaw I).comp measurePreserving_fst.hasLaw⟩,
      Filter.Eventually.of_forall fun p ↦ hBm_cont p.1⟩
  have hξ_fin (N : ℕ) : HasLaw (fun p (j : Fin N) ↦ ξ j.val p)
      (Measure.pi fun _ : Fin N ↦ laplaceStepLaw) Pwalk := by
    have hE_lawN (i : Fin N) : HasLaw (fun p : Ω × (ℕ → ℝ) ↦ p.2 i.val) (expMeasure 1) Pwalk :=
      ((measurePreserving_eval_infinitePi eLaw i.val).comp measurePreserving_snd).hasLaw
    have hE_piN : HasLaw (fun p (i : Fin N) ↦ p.2 i.val) (Measure.pi fun _ : Fin N ↦ expMeasure 1)
        Pwalk :=
      (((iIndepFun_eval_infinitePi eLaw).precomp Fin.val_injective).hasLaw_pi fun (i : Fin N) ↦
        (measurePreserving_eval_infinitePi eLaw i.val).hasLaw).comp measurePreserving_snd.hasLaw
    have hinc := hasLaw_laplaceWalk_increments hBm_walk
      (fun t ↦ (hBm_meas t).comp measurable_fst) (fun p ↦ hBm_cont p.1)
      ((iIndepFun_iff_hasLaw_pi_pi hE_lawN).mpr hE_piN) hE_lawN
      (indepFun_prod (μ := P) (ν := Measure.infinitePi eLaw) (measurable_pi_iff.mpr hBm_meas)
        (Measurable.of_eval fun i : Fin N ↦ measurable_pi_apply i.val)).symm
    have hsum_eq (p : Ω × (ℕ → ℝ)) (k : Fin (N + 1)) :
        ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.castSucc < k), (p.2 i.val).toNNReal =
          Tnat k.val p := by
      simpa only [Fin.lt_def, Fin.val_castSucc] using
        sum_filter_lt_eq_range (Nat.lt_succ_iff.mp k.isLt) (fun r ↦ (p.2 r).toNNReal)
    simpa only [hsum_eq, Fin.val_succ, Fin.val_castSucc] using hinc
  have hξ_law (i : ℕ) : HasLaw (ξ i) laplaceStepLaw Pwalk := by
    simpa only [Function.comp_def, Function.eval_apply, Fin.val_last] using
      (measurePreserving_eval (fun _ : Fin (i + 1) ↦ laplaceStepLaw) (Fin.last i)).hasLaw.comp
        (hξ_fin (i + 1))
  have hξ_ind : iIndepFun ξ Pwalk := iIndepFun_iff_finset.mpr fun s ↦ by
    let N : ℕ := s.sup id + 1
    exact ((iIndepFun_iff_hasLaw_pi_pi fun j : Fin N ↦ hξ_law j.val).mpr (hξ_fin N)).precomp
      (g := fun x : s ↦ (⟨x.1, Nat.lt_succ_of_le (Finset.le_sup (f := id) x.2)⟩ : Fin N))
      (fun _ _ hab ↦ Subtype.ext (congrArg Fin.val hab))
  have htele (k : ℕ) (p : Ω × (ℕ → ℝ)) : ∑ i ∈ Finset.range k, ξ i p = Bm (Tnat k p) p.1 := by
    simpa only [ξ, Tnat, Bm, Finset.range_zero, Finset.sum_empty, brownianMod_zero hB,
      sub_zero] using Finset.sum_range_sub (fun i ↦ Bm (Tnat i p) p.1) k
  rw [Measure.real, hscale_eq, hdev_prob]
  change Pwalk.real {p | ∀ k : Fin m, 0 < Bm (Tnat (k.val + 1) p) p.1} = _
  rw [show {p : Ω × (ℕ → ℝ) | ∀ k : Fin m, 0 < Bm (Tnat (k.val + 1) p) p.1} =
      {p | ∀ k ∈ Finset.Icc 1 m, 0 < ∑ i ∈ Finset.range k, ξ i p} by
    ext p; simp only [Set.mem_ofPred_eq, htele]
    exact ⟨fun h k hk ↦ by
      have ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
      simpa only [Nat.sub_add_cancel hk1] using h ⟨k - 1, by omega⟩,
      fun h k ↦ h (k.val + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, k.isLt⟩)⟩]
  exact persistence_prob_eq_centralBinom hξ_ind (fun i ↦ (hξ_law i).identDistrib (hξ_law 0))
    (by rw [(hξ_law 0).map_eq, laplaceStepLaw_map_neg])
    (by rw [(hξ_law 0).map_eq]; infer_instance) m

/-- **Lévy's second arcsine law (Theorem 1, `thm:levysfirstarcsinelaw`)**: for any standard real
Brownian motion `B` and any `t > 0`, the proportion of time
`t⁻¹ * ∫ s in (0, t], 1_{B_s > 0} ds` spent above zero has the arcsine distribution
`TauCeti.Probability.arcsineMeasure`. -/
theorem levy_second_arcsine_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {t : ℝ} (ht : 0 < t) :
    HasLaw (fun ω ↦ t⁻¹ * occupationTime (volume.restrict (Set.Ioc 0 t))
      (fun s ω ↦ B s.toNNReal ω) (Set.Ioi 0) ω)
      TauCeti.Probability.arcsineMeasure P := by
  let c : ℝ≥0 := ⟨t, ht.le⟩
  have hc : c ≠ 0 := fun h0 ↦ ht.ne' (congrArg NNReal.toReal h0)
  let B' : ℝ≥0 → Ω → ℝ := fun s ω ↦ (√(c : ℝ))⁻¹ * B (c * s) ω
  have hsqrt_pos : (0 : ℝ) < (√(c : ℝ))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr ht)
  rw [show (fun ω ↦ t⁻¹ * occupationTime (volume.restrict (Set.Ioc 0 t))
        (fun s ω ↦ B s.toNNReal ω) (Set.Ioi 0) ω) =
      occupationTime (volume.restrict (Set.Ioc (0 : ℝ) 1))
        (fun s ω ↦ B' s.toNNReal ω) (Set.Ioi 0) by
    ext ω
    rw [occupationTime_Ioc_eq_intervalIntegral _ ht.le,
      occupationTime_Ioc_eq_intervalIntegral _ zero_le_one]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun s : ℝ ↦ Set.indicator (Set.Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) (B s.toNNReal ω))
      (a := (0 : ℝ)) (b := 1) ht.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hcomp; rw [← hcomp]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hmem : B' u.toNNReal ω ∈ Set.Ioi (0 : ℝ) ↔ B (t * u).toNNReal ω ∈ Set.Ioi (0 : ℝ) := by
      simp only [Set.mem_Ioi, B', Real.toNNReal_mul ht.le, Real.toNNReal_of_nonneg ht.le]
      exact mul_pos_iff_of_pos_left hsqrt_pos
    by_cases h : B' u.toNNReal ω ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mp h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hmem.mpr h)]]
  exact levy_second_arcsine_law_one (hB.smul hc)

/-- Non-vacuity witness: Lévy's second arcsine law instantiated on the canonical glued Wiener
Brownian motion `gluedWienerProcess` under the countable product of `wienerMeasure 1`. -/
theorem levy_second_arcsine_law_gluedWienerProcess {t : ℝ} (ht : 0 < t) :
    HasLaw (fun ω ↦ t⁻¹ * occupationTime (volume.restrict (Set.Ioc 0 t))
      (fun s ω ↦ gluedWienerProcess s.toNNReal ω) (Set.Ioi 0) ω)
      TauCeti.Probability.arcsineMeasure
      (Measure.infinitePi fun _ : ℕ ↦ (wienerMeasure 1 : Measure C(unitInterval, ℝ))) := by
  rw [← stdWienerInfinitePi_def]
  exact levy_second_arcsine_law isBrownianReal_gluedWienerProcess ht

end LevySecondArcsineLaw

end Papers.arxiv_2406_09886
