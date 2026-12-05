module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo Rodrigues Ferreira, Artur Nicolau,
   "Mixing and ergodicity of compositions of inner functions", arXiv:2405.06411,
   https://arxiv.org/abs/2405.06411, DOI: https://doi.org/10.3934/dcds.2024157. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06411.Scenarios

import PaperLib.Analysis.Complex.HardySpace.Disk
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Analysis.Complex.Conformal.Vitali

/-!
# Mixing in the Usual Sense

Formalizes Section 5 (`\label{sec:usual}`) of *Mixing and ergodicity of compositions of inner
functions* (`arXiv:2405.06411`):

- **Lemma 5.1 (`\label{lem:acmixing}`)**: if `F_n = f_{n-1} ∘ ⋯ ∘ f_0` is mixing in the usual
  sense with respect to a probability measure `μ`, and `ν` is a probability measure absolutely
  continuous with respect to `μ`, then `ν(F_n⁻¹(B)) → μ(B)` as `n → ∞` for every measurable set `B`
  (`tendsto_measure_preimage_of_isUsualMixingSeq`).
- **Theorem 5.2 (`\label{thm:mixusual}`)**: for a sequence `{g_n}` of inner functions fixing `0`,
  `{\hat{G}_n}` is mixing in the usual sense on `(∂𝔻, m)` if and only if `{g_n}` is contracting
  (`isUsualMixingSeq_innerBoundarySeq_iff_isContracting`).

## Main declarations

- `Papers.«arxiv-2405.06411».tendsto_measure_preimage_of_isUsualMixingSeq`
- `Papers.«arxiv-2405.06411».isUsualMixingSeq_innerBoundarySeq_of_isContracting`
- `Papers.«arxiv-2405.06411».isUsualMixingSeq_innerBoundarySeq_iff_isContracting`

## Source correspondence

- `\label{lem:acmixing}`: `tendsto_measure_preimage_of_isUsualMixingSeq`.
- `\label{thm:mixusual}`: `isUsualMixingSeq_innerBoundarySeq_of_isContracting`,
  `isUsualMixingSeq_innerBoundarySeq_iff_isContracting`.
-/

@[expose] public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2405_06411

section UsualMixing

private lemma lintegral_finset_sum_ennreal {X ι : Type*} [MeasurableSpace X] (μ : Measure X)
    (S : Finset ι) (f : ι → X → ℝ≥0∞) (hf : ∀ i ∈ S, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ S, f i x ∂μ = ∑ i ∈ S, ∫⁻ x, f i x ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [lintegral_add_left (hf a (Finset.mem_insert_self a T)),
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma tendsto_finset_sum_ennreal {ι : Type*} (S : Finset ι) (f : ι → ℕ → ℝ≥0∞)
    (L : ι → ℝ≥0∞) (hf : ∀ i ∈ S, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ S, f i N) atTop (𝓝 (∑ i ∈ S, L i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a T)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Lemma 5.1 (`\label{lem:acmixing}`)**: if `F_n = f_{n-1} ∘ ⋯ ∘ f_0` is mixing in the usual
sense on a probability space `(X, μ)` and `ν` is a probability measure with `ν ≪ μ`, then
`ν(F_n⁻¹(B)) → μ(B)` as `n → ∞` for every measurable set `B`. -/
theorem tendsto_measure_preimage_of_isUsualMixingSeq {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hν : ν ≪ μ)
    {f : ℕ → X → X} (hf : ∀ n, MeasurePreserving (f n) μ μ)
    (hmix : IsUsualMixingSeq μ (nonautonomousComp f))
    {B : Set X} (hB : MeasurableSet B) :
    Tendsto (fun n : ℕ ↦ ν (nonautonomousComp f n ⁻¹' B)) atTop (𝓝 (μ B)) := by
  let φ : X → ℝ≥0∞ := ν.rnDeriv μ
  have hφ_meas : Measurable φ := MeasureTheory.Measure.measurable_rnDeriv ν μ
  have hwd : μ.withDensity φ = ν := MeasureTheory.Measure.withDensity_rnDeriv_eq ν μ hν
  have hint_φ : ∫⁻ x, φ x ∂μ = 1 := by
    have h1 := withDensity_apply (μ := μ) φ MeasurableSet.univ
    rw [hwd, setLIntegral_univ, measure_univ] at h1
    exact h1.symm
  have hmeas_comp : ∀ n : ℕ, Measurable (nonautonomousComp f n) := by
    intro n
    induction n with
    | zero => exact measurable_id
    | succ n ih => exact (hf n).measurable.comp ih
  have hν_eq : ∀ n : ℕ,
      ν (nonautonomousComp f n ⁻¹' B) =
        ∫⁻ x, (nonautonomousComp f n ⁻¹' B).indicator (1 : X → ℝ≥0∞) x * φ x ∂μ := by
    intro n
    have h1 := withDensity_apply (μ := μ) φ (hmeas_comp n hB)
    rw [hwd, ← lintegral_indicator (hmeas_comp n hB)] at h1
    refine h1.trans (lintegral_congr fun x ↦ ?_)
    by_cases hx : x ∈ nonautonomousComp f n ⁻¹' B <;> simp [hx]
  let s : ℕ → SimpleFunc X ℝ≥0∞ := SimpleFunc.eapprox φ
  have hs_le : ∀ k x, s k x ≤ φ x := by
    intro k x
    have hmono : Monotone (fun n ↦ s n x) :=
      monotone_nat_of_le_succ fun n ↦ SimpleFunc.monotone_eapprox φ (Nat.le_succ n) x
    exact hmono.ge_of_tendsto (SimpleFunc.tendsto_eapprox hφ_meas x) k
  have hs_lim : Tendsto (fun k : ℕ ↦ ∫⁻ x, s k x ∂μ) atTop (𝓝 1) := by
    rw [← hint_φ]
    exact lintegral_tendsto_of_tendsto_of_monotone (fun k ↦ (s k).aemeasurable)
      (Eventually.of_forall fun x _ _ h ↦ SimpleFunc.monotone_eapprox φ h x)
      (Eventually.of_forall fun x ↦ SimpleFunc.tendsto_eapprox hφ_meas x)
  have hs_diff_lim : Tendsto (fun k : ℕ ↦ ∫⁻ x, (φ x - s k x) ∂μ) atTop (𝓝 0) := by
    have hsub : ∀ k : ℕ, ∫⁻ x, (φ x - s k x) ∂μ = 1 - ∫⁻ x, s k x ∂μ := by
      intro k
      have hs_int_ne_top : ∫⁻ x, s k x ∂μ ≠ ⊤ :=
        ne_top_of_le_ne_top (by rw [hint_φ]; exact ENNReal.one_ne_top)
          (lintegral_mono (hs_le k))
      rw [lintegral_sub (s k).measurable hs_int_ne_top (Eventually.of_forall fun x ↦ hs_le k x),
        hint_φ]
    simp_rw [hsub]
    have h0 : (1 : ℝ≥0∞) - 1 = 0 := tsub_self 1
    rw [← h0]
    exact ENNReal.Tendsto.sub tendsto_const_nhds hs_lim (Or.inl ENNReal.one_ne_top)
  have hs_mix : ∀ k : ℕ,
      Tendsto (fun n : ℕ ↦
        ∫⁻ x, (nonautonomousComp f n ⁻¹' B).indicator (1 : X → ℝ≥0∞) x * s k x ∂μ)
        atTop (𝓝 ((∫⁻ x, s k x ∂μ) * μ B)) := by
    intro k
    have hrew : ∀ n : ℕ,
        (∫⁻ x, (nonautonomousComp f n ⁻¹' B).indicator (1 : X → ℝ≥0∞) x * s k x ∂μ) =
          ∑ c ∈ (s k).range, c * μ ((s k ⁻¹' {c}) ∩ nonautonomousComp f n ⁻¹' B) := by
      intro n
      have hsum_fn : ∀ x,
          (nonautonomousComp f n ⁻¹' B).indicator (1 : X → ℝ≥0∞) x * s k x =
            ∑ c ∈ (s k).range,
              (c * ((s k ⁻¹' {c}) ∩ nonautonomousComp f n ⁻¹' B).indicator
                (fun _ ↦ (1 : ℝ≥0∞)) x) := by
        intro x
        have hmem : s k x ∈ (s k).range := (s k).mem_range_self x
        rw [Finset.sum_eq_single (s k x)]
        · by_cases hx : x ∈ nonautonomousComp f n ⁻¹' B <;> simp [hx]
        · intro c _ hc
          have hnot : x ∉ (s k ⁻¹' {c}) ∩ nonautonomousComp f n ⁻¹' B := by
            simp [Ne.symm hc]
          simp [hnot]
        · intro hnot; exact False.elim (hnot hmem)
      simp_rw [hsum_fn]
      rw [lintegral_finset_sum_ennreal]
      · refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hset_meas : MeasurableSet ((s k ⁻¹' {c}) ∩ nonautonomousComp f n ⁻¹' B) :=
          ((s k).measurableSet_fiber c).inter (hmeas_comp n hB)
        rw [lintegral_const_mul c (measurable_const.indicator hset_meas),
          lintegral_indicator hset_meas, setLIntegral_const, one_mul]
      · exact fun c _ ↦ Measurable.const_mul (measurable_const.indicator
          (((s k).measurableSet_fiber c).inter (hmeas_comp n hB))) _
    have hs_sum : ∫⁻ x, s k x ∂μ = ∑ c ∈ (s k).range, c * μ (s k ⁻¹' {c}) := by
      have hsum_s : ∀ x, s k x =
          ∑ c ∈ (s k).range, c * (s k ⁻¹' {c}).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
        intro x
        have hmem : s k x ∈ (s k).range := (s k).mem_range_self x
        rw [Finset.sum_eq_single (s k x)]
        · simp
        · intro c _ hc; simp [Ne.symm hc]
        · intro hnot; exact False.elim (hnot hmem)
      simp_rw [hsum_s]
      rw [lintegral_finset_sum_ennreal]
      · refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [lintegral_const_mul c (measurable_const.indicator ((s k).measurableSet_fiber c)),
          lintegral_indicator ((s k).measurableSet_fiber c), setLIntegral_const, one_mul]
      · exact fun c _ ↦ Measurable.const_mul
          (measurable_const.indicator ((s k).measurableSet_fiber c)) _
    have hlim_rhs : (∫⁻ x, s k x ∂μ) * μ B =
        ∑ c ∈ (s k).range, c * (μ (s k ⁻¹' {c}) * μ B) := by
      rw [hs_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      ring
    simp_rw [hrew]
    rw [hlim_rhs]
    refine tendsto_finset_sum_ennreal (s k).range _ _ fun c hc ↦ ?_
    obtain ⟨x, _, rfl⟩ := SimpleFunc.mem_range.mp hc
    exact ENNReal.Tendsto.const_mul
      (hmix (s k ⁻¹' {SimpleFunc.eapprox φ k x}) B
        ((s k).measurableSet_fiber (SimpleFunc.eapprox φ k x)) hB)
      (Or.inr (SimpleFunc.eapprox_lt_top φ k x).ne)
  have hsK_ne_top : ∀ k : ℕ, ∫⁻ x, s k x ∂μ ≠ ⊤ := fun k ↦
    ne_top_of_le_ne_top (by rw [hint_φ]; exact ENNReal.one_ne_top) (lintegral_mono (hs_le k))
  have hs_diff_real : Tendsto (fun k : ℕ ↦ (∫⁻ x, (φ x - s k x) ∂μ).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hs_diff_lim
  have hs_mix_real : ∀ k : ℕ,
      Tendsto (fun n : ℕ ↦
        (∫⁻ x, (nonautonomousComp f n ⁻¹' B).indicator (1 : X → ℝ≥0∞) x * s k x ∂μ).toReal)
        atTop (𝓝 (((∫⁻ x, s k x ∂μ) * μ B).toReal)) := fun k ↦
    (ENNReal.tendsto_toReal (ENNReal.mul_ne_top (hsK_ne_top k) (measure_ne_top μ B))).comp
      (hs_mix k)
  refine (ENNReal.tendsto_toReal_iff (fun _ ↦ measure_ne_top ν _) (measure_ne_top μ B)).mp ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hs_diff_real (ε / 3) (by positivity)
  have hK_diff_real : (∫⁻ x, (φ x - s K x) ∂μ).toReal < ε / 3 := by
    have hd := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hd
    exact hd
  have hK_diff_ne_top : ∫⁻ x, (φ x - s K x) ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [hint_φ]; exact ENNReal.one_ne_top)
      (lintegral_mono fun _ ↦ tsub_le_self)
  have hK_tot_real : 1 - (∫⁻ x, s K x ∂μ).toReal < ε / 3 := by
    have hsub : ∫⁻ x, (φ x - s K x) ∂μ = 1 - ∫⁻ x, s K x ∂μ := by
      rw [lintegral_sub (s K).measurable (hsK_ne_top K) (Eventually.of_forall fun x ↦ hs_le K x),
        hint_φ]
    have hto := congrArg ENNReal.toReal hsub
    rw [ENNReal.toReal_sub_of_le ((lintegral_mono (hs_le K)).trans_eq hint_φ) ENNReal.one_ne_top,
      ENNReal.toReal_one] at hto
    linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hs_mix_real K) (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have hn_mix :
      |(∫⁻ x, (nonautonomousComp f n ⁻¹' B).indicator (1 : X → ℝ≥0∞) x * s K x ∂μ).toReal -
        ((∫⁻ x, s K x ∂μ) * μ B).toReal| < ε / 3 := by
    simpa only [Real.dist_eq] using hN n hn
  have hν_ne_top : ν (nonautonomousComp f n ⁻¹' B) ≠ ⊤ := measure_ne_top ν _
  have hlow :
      (∫⁻ x, (nonautonomousComp f n ⁻¹' B).indicator (1 : X → ℝ≥0∞) x * s K x ∂μ).toReal ≤
        (ν (nonautonomousComp f n ⁻¹' B)).toReal := by
    rw [hν_eq n]
    exact ENNReal.toReal_mono (by rw [← hν_eq n]; exact hν_ne_top)
      (lintegral_mono fun x ↦ mul_le_mul_right (hs_le K x) _)
  have hhigh :
      (ν (nonautonomousComp f n ⁻¹' B)).toReal ≤
        (∫⁻ x, (nonautonomousComp f n ⁻¹' B).indicator (1 : X → ℝ≥0∞) x * s K x ∂μ).toReal +
          (∫⁻ x, (φ x - s K x) ∂μ).toReal := by
    have hle_sum : ∀ x,
        (nonautonomousComp f n ⁻¹' B).indicator (1 : X → ℝ≥0∞) x * φ x ≤
          (nonautonomousComp f n ⁻¹' B).indicator (1 : X → ℝ≥0∞) x * s K x + (φ x - s K x) := by
      intro x
      by_cases hx : x ∈ nonautonomousComp f n ⁻¹' B
      · simp [hx, add_tsub_cancel_of_le (hs_le K x)]
      · simp [hx]
    have hlint_le :
        ∫⁻ x, (nonautonomousComp f n ⁻¹' B).indicator (1 : X → ℝ≥0∞) x * φ x ∂μ ≤
          (∫⁻ x, (nonautonomousComp f n ⁻¹' B).indicator (1 : X → ℝ≥0∞) x * s K x ∂μ) +
            ∫⁻ x, (φ x - s K x) ∂μ :=
      (lintegral_mono hle_sum).trans_eq
        (lintegral_add_left
          (Measurable.mul (measurable_const.indicator (hmeas_comp n hB)) (s K).measurable) _)
    have hsK_prod_ne_top :
        ∫⁻ x, (nonautonomousComp f n ⁻¹' B).indicator (1 : X → ℝ≥0∞) x * s K x ∂μ ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [← hν_eq n]; exact hν_ne_top)
        (lintegral_mono fun x ↦ mul_le_mul_right (hs_le K x) _)
    rw [hν_eq n, ← ENNReal.toReal_add hsK_prod_ne_top hK_diff_ne_top]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hsK_prod_ne_top, hK_diff_ne_top⟩) hlint_le
  have hmid_le : ((∫⁻ x, s K x ∂μ) * μ B).toReal ≤ (μ B).toReal := by
    rw [ENNReal.toReal_mul]
    have h1 : (∫⁻ x, s K x ∂μ).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top
        ((lintegral_mono (hs_le K)).trans_eq hint_φ)
    nlinarith [ENNReal.toReal_nonneg (a := μ B)]
  have hmid_ge : (μ B).toReal - ε / 3 ≤ ((∫⁻ x, s K x ∂μ) * μ B).toReal := by
    rw [ENNReal.toReal_mul]
    have hμB_le1 : (μ B).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ) (s := B))
    nlinarith [ENNReal.toReal_nonneg (a := μ B)]
  rw [abs_lt] at hn_mix ⊢
  constructor <;> linarith [ENNReal.toReal_nonneg (a := ∫⁻ x, (φ x - s K x) ∂μ)]

private lemma differentiableOn_iteratedDeriv_ball {h : ℂ → ℂ}
    (hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) (n : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv n h) (ball (0 : ℂ) 1) := by
  induction n with
  | zero => simpa using hh_diff
  | succ n ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv isOpen_ball

private lemma iteratedDeriv_comp_const_mul_on_ball {h : ℂ → ℂ}
    (hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) {c : ℂ} (hc : ‖c‖ ≤ 1)
    (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    iteratedDeriv n (fun w ↦ h (c * w)) z = c ^ n * iteratedDeriv n h (c * z) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
      have hev : ∀ᶠ w in 𝓝 z,
          iteratedDeriv n (fun u ↦ h (c * u)) w = c ^ n * iteratedDeriv n h (c * w) :=
        (isOpen_ball.eventually_mem hz).mono fun w hw ↦ ih hw
      have hcz : c * z ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul]
        calc ‖c‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg z)
          _ = ‖z‖ := one_mul _
          _ < 1 := mem_ball_zero_iff.mp hz
      have hdiff_n : DifferentiableAt ℂ (iteratedDeriv n h) (c * z) :=
        ((differentiableOn_iteratedDeriv_ball hh_diff n) (c * z) hcz).differentiableAt
          (isOpen_ball.mem_nhds hcz)
      have hcomp_diff : DifferentiableAt ℂ (fun x ↦ iteratedDeriv n h (c * x)) z :=
        hdiff_n.comp z (differentiableAt_const c |>.mul differentiableAt_id)
      rw [iteratedDeriv_succ, iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hev,
        deriv_const_mul (c ^ n) hcomp_diff]
      change c ^ n * deriv (iteratedDeriv n h ∘ fun w : ℂ ↦ c * w) z = _
      rw [deriv_comp z hdiff_n (differentiableAt_const c |>.mul differentiableAt_id)]
      have hderiv_cz : deriv (fun w : ℂ ↦ c * w) z = c := by
        simp
      rw [hderiv_cz]
      ring

private lemma iteratedDeriv_zero_div_factorial_eq_integral_half {h : ℂ → ℂ}
    (hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) (n : ℕ) :
    iteratedDeriv n h 0 / (n.factorial : ℂ) =
      (2 : ℂ) ^ n * ∫ ξ, (star ξ) ^ n * h ((1 / 2 : ℂ) * ξ) ∂Complex.unitCircleMeasure := by
  let h_half : ℂ → ℂ := fun z ↦ h ((1 / 2 : ℂ) * z)
  have hmaps : MapsTo (fun z : ℂ ↦ (1 / 2 : ℂ) * z) (closedBall (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro z hz
    rw [mem_ball_zero_iff, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    linarith [mem_closedBall_zero_iff.mp hz]
  have hh_half_diff : DifferentiableOn ℂ h_half (closedBall (0 : ℂ) 1) :=
    hh_diff.comp (differentiableOn_const _ |>.mul differentiableOn_id) hmaps
  have hhardy : Complex.IsInUnitDiskHardy h_half :=
    Complex.isInUnitDiskHardy_of_continuousOn_closedBall hh_half_diff.continuousOn
      (hh_half_diff.mono ball_subset_closedBall)
  have hcauchy := Complex.integral_star_pow_div_one_sub_mul_star_pow_smul_unitCircleMeasure
    hhardy (w := 0) (by simp) n
  simp only [zero_mul, sub_zero, one_pow, div_one, smul_eq_mul] at hcauchy
  have hderiv : iteratedDeriv n h_half 0 = (1 / 2 : ℂ) ^ n * iteratedDeriv n h 0 := by
    simpa [h_half] using iteratedDeriv_comp_const_mul_on_ball hh_diff
      (by norm_num : ‖(1 / 2 : ℂ)‖ ≤ 1) n (mem_ball_self zero_lt_one)
  rw [hcauchy, hderiv]
  have h2 : ((2 : ℂ) ^ n) * ((1 / 2 : ℂ) ^ n) = 1 := by
    rw [← mul_pow]
    norm_num
  symm
  calc (2 : ℂ) ^ n * ((n.factorial : ℂ)⁻¹ * ((1 / 2 : ℂ) ^ n * iteratedDeriv n h 0))
      = ((2 : ℂ) ^ n * (1 / 2 : ℂ) ^ n) * ((n.factorial : ℂ)⁻¹ * iteratedDeriv n h 0) := by ring
    _ = iteratedDeriv n h 0 / (n.factorial : ℂ) := by rw [h2, one_mul, div_eq_inv_mul]

private lemma tendsto_integral_trigMonomial_of_isContracting {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, Complex.IsInnerFunction (g n)) (hg0 : ∀ n, g n 0 = 0)
    (hcont : IsContractingInnerSeq g) (k ℓ : ℤ) :
    Tendsto (fun n : ℕ ↦
      ∫ ξ, trigMonomial k ξ * trigMonomial ℓ (innerBoundarySeq g n ξ) ∂Complex.unitCircleMeasure)
      atTop (𝓝 ((∫ ξ, trigMonomial k ξ ∂Complex.unitCircleMeasure) *
        (∫ ξ, trigMonomial ℓ ξ ∂Complex.unitCircleMeasure))) := by
  have : IsProbabilityMeasure Complex.unitCircleMeasure :=
    Complex.isProbabilityMeasure_unitCircleMeasure
  have hpos_ell : ∀ (m : ℕ) (j : ℤ), 1 ≤ m →
      Tendsto (fun n : ℕ ↦
        ∫ ξ, trigMonomial j ξ * trigMonomial (m : ℤ) (innerBoundarySeq g n ξ)
          ∂Complex.unitCircleMeasure)
        atTop (𝓝 0) := by
    intro m j hm
    let H : ℕ → ℂ → ℂ := fun n z ↦ (innerCompSeq g n z) ^ m
    have hH_inner : ∀ n, Complex.IsInnerFunction (H n) := fun n ↦
      (Complex.isInnerFunction_pow hm).comp (isInnerFunction_innerCompSeq hg n)
    have hH0 : ∀ n, H n 0 = 0 := fun n ↦ by
      dsimp [H]; rw [innerCompSeq_apply_zero hg0 n, zero_pow (by omega)]
    have hae_pow : ∀ n,
        (fun ξ ↦ trigMonomial (m : ℤ) (innerBoundarySeq g n ξ)) =ᵐ[Complex.unitCircleMeasure]
          Complex.innerRadialMap (H n) := by
      intro n
      have hc := (isInnerFunction_innerCompSeq hg n).ae_innerRadialMap_comp
        (Complex.isInnerFunction_pow hm).isBoundedHolomorphicOn
      filter_upwards [hc, (isInnerFunction_innerCompSeq hg n).ae_mem_unitCircleSet_innerRadialMap]
        with ξ h1 h2
      have hpow_at : Complex.innerRadialMap (fun z : ℂ ↦ z ^ m) (innerBoundarySeq g n ξ) =
          (innerBoundarySeq g n ξ) ^ m :=
        Complex.innerRadialMap_of_continuousAt h2 (continuous_pow m).continuousAt
      change (innerBoundarySeq g n ξ) ^ m =
        Complex.innerRadialMap ((fun z ↦ z ^ m) ∘ innerCompSeq g n) ξ
      rw [h1, Function.comp_apply]
      exact hpow_at.symm
    rcases le_or_gt 0 j with hj0 | hj_neg
    · obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · refine Tendsto.congr (fun n ↦ ?_) tendsto_const_nhds
        symm
        have hae_int : (fun ξ ↦ trigMonomial ((0 : ℕ) : ℤ) ξ *
            trigMonomial (m : ℤ) (innerBoundarySeq g n ξ)) =ᵐ[Complex.unitCircleMeasure]
            fun ξ ↦ Complex.innerRadialMap (H n) ξ * (star ξ) ^ 0 := by
          filter_upwards [hae_pow n] with ξ hξ
          simp only [Nat.cast_zero, trigMonomial_zero, one_mul, hξ, pow_zero, mul_one]
        rw [integral_congr_ae hae_int]
        exact (integral_innerRadialMap_mul_star_pow_eq (hH_inner n) 0).trans (by simp [hH0 n])
      · refine Tendsto.congr (fun n ↦ ?_) tendsto_const_nhds
        symm
        have hae_int : (fun ξ ↦ trigMonomial (p : ℤ) ξ *
            trigMonomial (m : ℤ) (innerBoundarySeq g n ξ)) =ᵐ[Complex.unitCircleMeasure]
            fun ξ ↦ Complex.innerRadialMap (H n) ξ * ξ ^ p := by
          filter_upwards [hae_pow n] with ξ hξ
          rw [hξ, trigMonomial_natCast, mul_comm]
        rw [integral_congr_ae hae_int, integral_innerRadialMap_mul_pow_eq_zero (hH_inner n) hp]
    · obtain ⟨p, rfl⟩ := Int.eq_negSucc_of_lt_zero hj_neg
      let q : ℕ := p + 1
      have hrew : ∀ k : ℕ,
          (∫ ξ, trigMonomial (Int.negSucc p) ξ *
              trigMonomial (m : ℤ) (innerBoundarySeq g k ξ) ∂Complex.unitCircleMeasure) =
            iteratedDeriv q (H k) 0 / (q.factorial : ℂ) := by
        intro k
        have hae_int : (fun ξ ↦ trigMonomial (Int.negSucc p) ξ *
            trigMonomial (m : ℤ) (innerBoundarySeq g k ξ)) =ᵐ[Complex.unitCircleMeasure]
            fun ξ ↦ Complex.innerRadialMap (H k) ξ * (star ξ) ^ q := by
          filter_upwards [Complex.ae_mem_unitCircleSet, hae_pow k] with ξ hξ hpow
          have hstar : trigMonomial (Int.negSucc p) ξ = (star ξ) ^ q := by
            rw [trigMonomial_def, zpow_negSucc, ← inv_pow,
              Complex.star_eq_inv_of_mem_unitCircleSet hξ]
          rw [hstar, hpow, mul_comm]
        rw [integral_congr_ae hae_int]
        exact integral_innerRadialMap_mul_star_pow_eq (hH_inner k) q
      have hrew' : ∀ k : ℕ,
          (∫ ξ, trigMonomial (Int.negSucc p) ξ *
              trigMonomial (m : ℤ) (innerBoundarySeq g k ξ) ∂Complex.unitCircleMeasure) =
            (2 : ℂ) ^ q * ∫ ξ, (star ξ) ^ q * H k ((1 / 2 : ℂ) * ξ) ∂Complex.unitCircleMeasure :=
        fun k ↦ (hrew k).trans
          (iteratedDeriv_zero_div_factorial_eq_integral_half (hH_inner k).differentiableOn q)
      simp_rw [hrew']
      have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hcont
        (closedBall (0 : ℂ) (1 / 2))
        (fun z hz ↦ by
          rw [mem_ball_zero_iff]
          linarith [mem_closedBall_zero_iff.mp hz])
        (isCompact_closedBall 0 (1 / 2))
      rw [Metric.tendstoUniformlyOn_iff] at hunif
      rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
      intro ε hε
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ q := pow_pos (by norm_num) q
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (hunif (min 1 ((ε / 2) / (2 : ℝ) ^ q))
          (lt_min zero_lt_one (div_pos (half_pos hε) h2pos)))
      refine ⟨N, fun n hn ↦ ?_⟩
      have hbound_ball : ∀ ξ ∈ Complex.unitCircleSet, ‖H n ((1 / 2 : ℂ) * ξ)‖ ≤
          min 1 ((ε / 2) / (2 : ℝ) ^ q) := by
        intro ξ hξ
        have hmem : (1 / 2 : ℂ) * ξ ∈ closedBall (0 : ℂ) (1 / 2) := by
          rw [mem_closedBall_zero_iff, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num,
            Complex.mem_unitCircleSet_iff.mp hξ, mul_one]
        have hd := hN n hn ((1 / 2 : ℂ) * ξ) hmem
        rw [dist_zero_left] at hd
        dsimp [H]
        rw [norm_pow]
        calc ‖innerCompSeq g n ((1 / 2 : ℂ) * ξ)‖ ^ m
            ≤ ‖innerCompSeq g n ((1 / 2 : ℂ) * ξ)‖ ^ 1 :=
              pow_le_pow_of_le_one (norm_nonneg _)
                (hd.le.trans (min_le_left _ _)) (by omega)
          _ = ‖innerCompSeq g n ((1 / 2 : ℂ) * ξ)‖ := pow_one _
          _ ≤ min 1 ((ε / 2) / (2 : ℝ) ^ q) := hd.le
      rw [Real.dist_eq, sub_zero, norm_mul, norm_pow, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num,
        abs_of_nonneg (mul_nonneg (pow_nonneg (by norm_num) q) (norm_nonneg _))]
      have hint_le : ‖∫ ξ, (star ξ) ^ q * H n ((1 / 2 : ℂ) * ξ) ∂Complex.unitCircleMeasure‖ ≤
          min 1 ((ε / 2) / (2 : ℝ) ^ q) := by
        calc ‖∫ ξ, (star ξ) ^ q * H n ((1 / 2 : ℂ) * ξ) ∂Complex.unitCircleMeasure‖
            ≤ ∫ ξ, ‖(star ξ) ^ q * H n ((1 / 2 : ℂ) * ξ)‖ ∂Complex.unitCircleMeasure :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _ξ, min 1 ((ε / 2) / (2 : ℝ) ^ q) ∂Complex.unitCircleMeasure := by
              refine integral_mono_ae ?_ (integrable_const _) ?_
              · refine Integrable.of_bound ?_ 1 (Complex.ae_mem_unitCircleSet.mono fun ξ hξ ↦ ?_)
                · have hcont_on : ContinuousOn (fun ξ : ℂ ↦
                      (star ξ) ^ q * H n ((1 / 2 : ℂ) * ξ)) Complex.unitCircleSet := by
                    refine (continuous_star.pow q).continuousOn.mul
                      ((hH_inner n).differentiableOn.continuousOn.comp
                        (continuous_const.mul continuous_id).continuousOn fun ξ hξ ↦ ?_)
                    rw [mem_ball_zero_iff, norm_mul,
                      show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num,
                      Complex.mem_unitCircleSet_iff.mp hξ, mul_one]
                    norm_num
                  exact Measure.restrict_eq_self_of_ae_mem Complex.ae_mem_unitCircleSet ▸
                    hcont_on.norm.aestronglyMeasurable Complex.measurableSet_unitCircleSet
                · rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_pow, norm_star,
                    Complex.mem_unitCircleSet_iff.mp hξ, one_pow, one_mul]
                  exact (hbound_ball ξ hξ).trans (min_le_left _ _)
              · filter_upwards [Complex.ae_mem_unitCircleSet] with ξ hξ
                rw [norm_mul, norm_pow, norm_star, Complex.mem_unitCircleSet_iff.mp hξ,
                  one_pow, one_mul]
                exact hbound_ball ξ hξ
          _ = min 1 ((ε / 2) / (2 : ℝ) ^ q) := by simp
      calc (2 : ℝ) ^ q * ‖∫ ξ, (star ξ) ^ q * H n ((1 / 2 : ℂ) * ξ) ∂Complex.unitCircleMeasure‖
          ≤ (2 : ℝ) ^ q * ((ε / 2) / (2 : ℝ) ^ q) :=
            mul_le_mul_of_nonneg_left (hint_le.trans (min_le_right _ _)) h2pos.le
        _ = ε / 2 := mul_div_cancel₀ (ε / 2) h2pos.ne'
        _ < ε := half_lt_self hε
  rcases lt_trichotomy ℓ 0 with hℓ_neg | rfl | hℓ_pos
  · obtain ⟨p, rfl⟩ := Int.eq_negSucc_of_lt_zero hℓ_neg
    have hℓ0 : Int.negSucc p ≠ 0 := Int.negSucc_ne_zero p
    rw [integral_trigMonomial_eq_zero hℓ0, mul_zero]
    have hconj := (Complex.conjCLE : ℂ →L[ℝ] ℂ).continuous.continuousAt.tendsto.comp
      (hpos_ell (p + 1) (-k) (by omega))
    simp only [Function.comp_def, map_zero] at hconj
    refine hconj.congr fun n ↦ ?_
    change star (∫ ξ, trigMonomial (-k) ξ *
      trigMonomial ((p + 1 : ℕ) : ℤ) (innerBoundarySeq g n ξ) ∂Complex.unitCircleMeasure) = _
    rw [← starRingEnd_apply, ← integral_conj]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ae_mem_unitCircleSet,
      (isInnerFunction_innerCompSeq hg n).ae_mem_unitCircleSet_innerRadialMap] with ξ hξ hgn
    change starRingEnd ℂ (trigMonomial (-k) ξ *
      trigMonomial ((p + 1 : ℕ) : ℤ) (Complex.innerRadialMap (innerCompSeq g n) ξ)) =
      trigMonomial k ξ *
        trigMonomial (Int.negSucc p) (Complex.innerRadialMap (innerCompSeq g n) ξ)
    rw [starRingEnd_apply, star_mul',
      star_trigMonomial_of_mem_unitCircleSet (-k) hξ, neg_neg,
      star_trigMonomial_of_mem_unitCircleSet ((p + 1 : ℕ) : ℤ) hgn,
      show -((p + 1 : ℕ) : ℤ) = Int.negSucc p by omega]
  · refine tendsto_const_nhds.congr fun n ↦ ?_
    simp [integral_const]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hℓ_pos.le
    have hm : 1 ≤ m := by omega
    have hℓ0 : (m : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (by omega)
    rw [integral_trigMonomial_eq_zero hℓ0, mul_zero]
    exact hpos_ell m k hm

private lemma norm_integral_mul_le_of_memLp {f g : ℂ → ℂ}
    (hf : MemLp f 2 Complex.unitCircleMeasure) (hg : MemLp g 2 Complex.unitCircleMeasure)
    {δ : ℝ} (hδ : 0 < δ) :
    ‖∫ ξ, f ξ * g ξ ∂Complex.unitCircleMeasure‖ ≤
      (1 / (2 * δ)) * (∫ ξ, ‖f ξ‖ ^ 2 ∂Complex.unitCircleMeasure) +
        (δ / 2) * (∫ ξ, ‖g ξ‖ ^ 2 ∂Complex.unitCircleMeasure) := by
  have hint_fg : Integrable (fun ξ ↦ f ξ * g ξ) Complex.unitCircleMeasure :=
    hf.integrable_mul hg
  have hint_f2 : Integrable (fun ξ ↦ ‖f ξ‖ ^ 2) Complex.unitCircleMeasure :=
    (hf.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
      (Eventually.of_forall fun _ ↦ by simp)
  have hint_g2 : Integrable (fun ξ ↦ ‖g ξ‖ ^ 2) Complex.unitCircleMeasure :=
    (hg.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
      (Eventually.of_forall fun _ ↦ by simp)
  have hpt : ∀ ξ : ℂ,
      ‖f ξ * g ξ‖ ≤ (1 / (2 * δ)) * ‖f ξ‖ ^ 2 + (δ / 2) * ‖g ξ‖ ^ 2 := by
    intro ξ
    rw [norm_mul]
    have hsq : 0 ≤ (‖f ξ‖ - δ * ‖g ξ‖) ^ 2 := sq_nonneg _
    have h2 : 2 * δ * (‖f ξ‖ * ‖g ξ‖) ≤ ‖f ξ‖ ^ 2 + δ ^ 2 * ‖g ξ‖ ^ 2 := by nlinarith
    have h2δ : 0 < 2 * δ := by positivity
    calc ‖f ξ‖ * ‖g ξ‖ = (2 * δ * (‖f ξ‖ * ‖g ξ‖)) / (2 * δ) := by field_simp [h2δ.ne']
      _ ≤ (‖f ξ‖ ^ 2 + δ ^ 2 * ‖g ξ‖ ^ 2) / (2 * δ) := div_le_div_of_nonneg_right h2 h2δ.le
      _ = (1 / (2 * δ)) * ‖f ξ‖ ^ 2 + (δ / 2) * ‖g ξ‖ ^ 2 := by field_simp [hδ.ne']
  calc ‖∫ ξ, f ξ * g ξ ∂Complex.unitCircleMeasure‖
      ≤ ∫ ξ, ‖f ξ * g ξ‖ ∂Complex.unitCircleMeasure := norm_integral_le_integral_norm _
    _ ≤ ∫ ξ, ((1 / (2 * δ)) * ‖f ξ‖ ^ 2 + (δ / 2) * ‖g ξ‖ ^ 2) ∂Complex.unitCircleMeasure :=
        integral_mono hint_fg.norm ((hint_f2.const_mul _).add (hint_g2.const_mul _)) hpt
    _ = (1 / (2 * δ)) * (∫ ξ, ‖f ξ‖ ^ 2 ∂Complex.unitCircleMeasure) +
          (δ / 2) * (∫ ξ, ‖g ξ‖ ^ 2 ∂Complex.unitCircleMeasure) := by
        rw [integral_add (hint_f2.const_mul _) (hint_g2.const_mul _),
          integral_const_mul, integral_const_mul]

private lemma integrable_finset_sum_aux {ι E : Type*} [NormedAddCommGroup E]
    (S : Finset ι) (f : ι → ℂ → E)
    (hf : ∀ i ∈ S, Integrable (f i) Complex.unitCircleMeasure) :
    Integrable (fun ξ ↦ ∑ i ∈ S, f i ξ) Complex.unitCircleMeasure := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a T)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset ι) (f : ι → ℂ → E)
    (hf : ∀ i ∈ S, Integrable (f i) Complex.unitCircleMeasure) :
    ∫ ξ, ∑ i ∈ S, f i ξ ∂Complex.unitCircleMeasure =
      ∑ i ∈ S, ∫ ξ, f i ξ ∂Complex.unitCircleMeasure := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a T))
          (integrable_finset_sum_aux T f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma memLp_finset_sum_aux {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ S, MemLp (f i) 2 Complex.unitCircleMeasure) :
    MemLp (fun ξ ↦ ∑ i ∈ S, f i ξ) 2 Complex.unitCircleMeasure := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a S)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_finset_sum_zero_aux {ι : Type*} (S : Finset ι) (f : ι → ℕ → ℂ)
    (hf : ∀ i ∈ S, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ S, f i N) atTop (𝓝 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      simpa using (hf a (Finset.mem_insert_self a S)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_integral_mul_comp_of_isContracting {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, Complex.IsInnerFunction (g n)) (hg0 : ∀ n, g n 0 = 0)
    (hcont : IsContractingInnerSeq g) {φ ψ : ℂ → ℂ}
    (hφ : MemLp φ 2 Complex.unitCircleMeasure) (hψ : MemLp ψ 2 Complex.unitCircleMeasure) :
    Tendsto (fun n : ℕ ↦
      ∫ ξ, φ ξ * ψ (innerBoundarySeq g n ξ) ∂Complex.unitCircleMeasure)
      atTop (𝓝 ((∫ ξ, φ ξ ∂Complex.unitCircleMeasure) *
        (∫ ξ, ψ ξ ∂Complex.unitCircleMeasure))) := by
  have : IsProbabilityMeasure Complex.unitCircleMeasure :=
    Complex.isProbabilityMeasure_unitCircleMeasure
  have hpoly : ∀ (S T : Finset ℤ) (a b : ℤ → ℂ),
      Tendsto (fun n : ℕ ↦
        ∫ ξ, (∑ k ∈ S, a k * trigMonomial k ξ) *
          (∑ ℓ ∈ T, b ℓ * trigMonomial ℓ (innerBoundarySeq g n ξ)) ∂Complex.unitCircleMeasure)
        atTop (𝓝 ((∫ ξ, (∑ k ∈ S, a k * trigMonomial k ξ) ∂Complex.unitCircleMeasure) *
          (∫ ξ, (∑ ℓ ∈ T, b ℓ * trigMonomial ℓ ξ) ∂Complex.unitCircleMeasure))) := by
    intro S T a b
    have hint_P : ∫ ξ, (∑ k ∈ S, a k * trigMonomial k ξ) ∂Complex.unitCircleMeasure =
        ∑ k ∈ S, a k * ∫ ξ, trigMonomial k ξ ∂Complex.unitCircleMeasure := by
      rw [integral_finset_sum_aux S (fun k ξ ↦ a k * trigMonomial k ξ) fun k _ ↦
        ((memLp_trigMonomial k).integrable one_le_two).const_mul (a k)]
      exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
    have hint_Q : ∫ ξ, (∑ ℓ ∈ T, b ℓ * trigMonomial ℓ ξ) ∂Complex.unitCircleMeasure =
        ∑ ℓ ∈ T, b ℓ * ∫ ξ, trigMonomial ℓ ξ ∂Complex.unitCircleMeasure := by
      rw [integral_finset_sum_aux T (fun ℓ ξ ↦ b ℓ * trigMonomial ℓ ξ) fun ℓ _ ↦
        ((memLp_trigMonomial ℓ).integrable one_le_two).const_mul (b ℓ)]
      exact Finset.sum_congr rfl fun ℓ _ ↦ integral_const_mul _ _
    have hprod_sum :
        (∑ k ∈ S, a k * ∫ ξ, trigMonomial k ξ ∂Complex.unitCircleMeasure) *
          (∑ ℓ ∈ T, b ℓ * ∫ ξ, trigMonomial ℓ ξ ∂Complex.unitCircleMeasure) =
        ∑ p ∈ S ×ˢ T, (a p.1 * b p.2) *
          ((∫ ξ, trigMonomial p.1 ξ ∂Complex.unitCircleMeasure) *
            (∫ ξ, trigMonomial p.2 ξ ∂Complex.unitCircleMeasure)) := by
      rw [Finset.sum_mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
      ring
    have hlhs_eq : ∀ n : ℕ,
        (∫ ξ, (∑ k ∈ S, a k * trigMonomial k ξ) *
          (∑ ℓ ∈ T, b ℓ * trigMonomial ℓ (innerBoundarySeq g n ξ)) ∂Complex.unitCircleMeasure) =
        ∑ p ∈ S ×ˢ T, (a p.1 * b p.2) *
          (∫ ξ, trigMonomial p.1 ξ * trigMonomial p.2 (innerBoundarySeq g n ξ)
            ∂Complex.unitCircleMeasure) := by
      intro n
      have hfn : ∀ ξ : ℂ,
          (∑ k ∈ S, a k * trigMonomial k ξ) *
            (∑ ℓ ∈ T, b ℓ * trigMonomial ℓ (innerBoundarySeq g n ξ)) =
          ∑ p ∈ S ×ˢ T, (a p.1 * b p.2) *
            (trigMonomial p.1 ξ * trigMonomial p.2 (innerBoundarySeq g n ξ)) := by
        intro ξ
        rw [Finset.sum_mul_sum, Finset.sum_product]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
        ring
      simp_rw [hfn]
      rw [integral_finset_sum_aux (S ×ˢ T)
        (fun p ξ ↦ (a p.1 * b p.2) *
          (trigMonomial p.1 ξ * trigMonomial p.2 (innerBoundarySeq g n ξ)))
        fun p _ ↦
          ((memLp_trigMonomial p.1).integrable_mul
            ((memLp_trigMonomial p.2).comp_measurePreserving
              (measurePreserving_innerBoundarySeq hg hg0 n))).const_mul _]
      exact Finset.sum_congr rfl fun p _ ↦ integral_const_mul _ _
    simp_rw [hlhs_eq]
    rw [hint_P, hint_Q, hprod_sum, tendsto_iff_norm_sub_tendsto_zero]
    have hdiff_sum : (fun n : ℕ ↦
        ‖(∑ p ∈ S ×ˢ T, (a p.1 * b p.2) *
            (∫ ξ, trigMonomial p.1 ξ * trigMonomial p.2 (innerBoundarySeq g n ξ)
              ∂Complex.unitCircleMeasure)) -
          ∑ p ∈ S ×ˢ T, (a p.1 * b p.2) *
            ((∫ ξ, trigMonomial p.1 ξ ∂Complex.unitCircleMeasure) *
              (∫ ξ, trigMonomial p.2 ξ ∂Complex.unitCircleMeasure))‖) =
        fun n : ℕ ↦ ‖∑ p ∈ S ×ˢ T, (a p.1 * b p.2) *
          ((∫ ξ, trigMonomial p.1 ξ * trigMonomial p.2 (innerBoundarySeq g n ξ)
              ∂Complex.unitCircleMeasure) -
            (∫ ξ, trigMonomial p.1 ξ ∂Complex.unitCircleMeasure) *
              (∫ ξ, trigMonomial p.2 ξ ∂Complex.unitCircleMeasure))‖ := by
      ext n
      rw [← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    rw [hdiff_sum, ← tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_finset_sum_zero_aux (S ×ˢ T) _ fun p _ ↦ ?_
    have hp := (tendsto_integral_trigMonomial_of_isContracting hg hg0 hcont p.1 p.2).sub
      (tendsto_const_nhds (x :=
        (∫ ξ, trigMonomial p.1 ξ ∂Complex.unitCircleMeasure) *
          (∫ ξ, trigMonomial p.2 ξ ∂Complex.unitCircleMeasure)))
    rw [sub_self] at hp
    simpa using hp.const_mul (a p.1 * b p.2)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let Iφ : ℝ := ∫ ξ, ‖φ ξ‖ ^ 2 ∂Complex.unitCircleMeasure
  let Iψ : ℝ := ∫ ξ, ‖ψ ξ‖ ^ 2 ∂Complex.unitCircleMeasure
  have hIφ_nn : 0 ≤ Iφ := integral_nonneg fun _ ↦ sq_nonneg _
  have hIψ_nn : 0 ≤ Iψ := integral_nonneg fun _ ↦ sq_nonneg _
  let C : ℝ := 2 * Iφ + 2 * Iψ + 6
  have hC_pos : 0 < C := by positivity
  let δ : ℝ := min 1 (ε / (3 * C))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  obtain ⟨S, a, hP_approx⟩ := exists_trigPoly_approx_L2 hφ hδ_pos
  obtain ⟨T, b, hQ_approx⟩ := exists_trigPoly_approx_L2 hψ hδ_pos
  let P : ℂ → ℂ := fun ξ ↦ ∑ k ∈ S, a k * trigMonomial k ξ
  let Q : ℂ → ℂ := fun ξ ↦ ∑ ℓ ∈ T, b ℓ * trigMonomial ℓ ξ
  have hP_mem : MemLp P 2 Complex.unitCircleMeasure :=
    memLp_finset_sum_aux S _ fun k _ ↦ (memLp_trigMonomial k).const_mul (a k)
  have hQ_mem : MemLp Q 2 Complex.unitCircleMeasure :=
    memLp_finset_sum_aux T _ fun ℓ _ ↦ (memLp_trigMonomial ℓ).const_mul (b ℓ)
  have hIQ_le : (∫ ξ, ‖Q ξ‖ ^ 2 ∂Complex.unitCircleMeasure) ≤ 2 * Iψ + 2 := by
    have hpt : ∀ ξ : ℂ, ‖Q ξ‖ ^ 2 ≤ 2 * ‖ψ ξ‖ ^ 2 + 2 * ‖ψ ξ - Q ξ‖ ^ 2 := by
      intro ξ
      have h1 : ‖Q ξ‖ ≤ ‖ψ ξ‖ + ‖ψ ξ - Q ξ‖ := by
        simpa [sub_sub_cancel] using norm_sub_le (ψ ξ) (ψ ξ - Q ξ)
      calc ‖Q ξ‖ ^ 2 ≤ (‖ψ ξ‖ + ‖ψ ξ - Q ξ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ 2 * ‖ψ ξ‖ ^ 2 + 2 * ‖ψ ξ - Q ξ‖ ^ 2 := by nlinarith [sq_nonneg (‖ψ ξ‖ - ‖ψ ξ - Q ξ‖)]
    have hint_rhs : Integrable (fun ξ ↦ 2 * ‖ψ ξ‖ ^ 2 + 2 * ‖ψ ξ - Q ξ‖ ^ 2)
        Complex.unitCircleMeasure :=
      (((hψ.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
          (Eventually.of_forall fun _ ↦ by simp)).const_mul 2).add
        ((((hψ.sub hQ_mem).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
          (Eventually.of_forall fun _ ↦ by simp)).const_mul 2)
    have hδsq : δ ^ 2 ≤ 1 := pow_le_one₀ hδ_pos.le hδ_le1
    calc ∫ ξ, ‖Q ξ‖ ^ 2 ∂Complex.unitCircleMeasure
        ≤ ∫ ξ, (2 * ‖ψ ξ‖ ^ 2 + 2 * ‖ψ ξ - Q ξ‖ ^ 2) ∂Complex.unitCircleMeasure :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) hint_rhs
            (Eventually.of_forall hpt)
      _ = 2 * Iψ + 2 * ∫ ξ, ‖ψ ξ - Q ξ‖ ^ 2 ∂Complex.unitCircleMeasure := by
          rw [integral_add
            (((hψ.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
              (Eventually.of_forall fun _ ↦ by simp)).const_mul 2)
            ((((hψ.sub hQ_mem).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
              (Eventually.of_forall fun _ ↦ by simp)).const_mul 2),
            integral_const_mul, integral_const_mul]
      _ ≤ 2 * Iψ + 2 * 1 := by linarith [hQ_approx]
      _ = 2 * Iψ + 2 := by ring
  have ht1 : ∀ n : ℕ,
      ‖(∫ ξ, φ ξ * ψ (innerBoundarySeq g n ξ) ∂Complex.unitCircleMeasure) -
        (∫ ξ, P ξ * Q (innerBoundarySeq g n ξ) ∂Complex.unitCircleMeasure)‖ ≤ ε / 3 := by
    intro n
    have hmp := measurePreserving_innerBoundarySeq hg hg0 n
    have hint1 : Integrable (fun ξ ↦ φ ξ * ψ (innerBoundarySeq g n ξ))
        Complex.unitCircleMeasure :=
      hφ.integrable_mul (hψ.comp_measurePreserving hmp)
    have hint2 : Integrable (fun ξ ↦ P ξ * Q (innerBoundarySeq g n ξ))
        Complex.unitCircleMeasure :=
      hP_mem.integrable_mul (hQ_mem.comp_measurePreserving hmp)
    rw [← integral_sub hint1 hint2]
    have hsplit : ∀ ξ : ℂ,
        φ ξ * ψ (innerBoundarySeq g n ξ) - P ξ * Q (innerBoundarySeq g n ξ) =
          (φ ξ - P ξ) * Q (innerBoundarySeq g n ξ) +
            φ ξ * (ψ (innerBoundarySeq g n ξ) - Q (innerBoundarySeq g n ξ)) := fun ξ ↦ by ring
    simp_rw [hsplit]
    have hint_a : Integrable (fun ξ ↦ (φ ξ - P ξ) * Q (innerBoundarySeq g n ξ))
        Complex.unitCircleMeasure :=
      (hφ.sub hP_mem).integrable_mul (hQ_mem.comp_measurePreserving hmp)
    have hint_b :
        Integrable (fun ξ ↦ φ ξ * (ψ (innerBoundarySeq g n ξ) - Q (innerBoundarySeq g n ξ)))
          Complex.unitCircleMeasure :=
      hφ.integrable_mul ((hψ.sub hQ_mem).comp_measurePreserving hmp)
    rw [integral_add hint_a hint_b]
    have ha_le := norm_integral_mul_le_of_memLp (hφ.sub hP_mem)
      (hQ_mem.comp_measurePreserving hmp) hδ_pos
    have hb_le := norm_integral_mul_le_of_memLp
      ((hψ.sub hQ_mem).comp_measurePreserving hmp) hφ hδ_pos
    simp only [Pi.sub_apply, Function.comp_apply] at ha_le hb_le
    have hQ_comp_eq : ∫ ξ, ‖Q (innerBoundarySeq g n ξ)‖ ^ 2 ∂Complex.unitCircleMeasure =
        ∫ ξ, ‖Q ξ‖ ^ 2 ∂Complex.unitCircleMeasure := by
      have haesm : AEStronglyMeasurable (fun ξ ↦ ‖Q ξ‖ ^ 2) Complex.unitCircleMeasure :=
        (continuous_pow 2).comp_aestronglyMeasurable hQ_mem.aestronglyMeasurable.norm
      conv_rhs => rw [← hmp.map_eq]
      exact (integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ haesm)).symm
    have hψQ_comp_eq :
        ∫ ξ, ‖ψ (innerBoundarySeq g n ξ) - Q (innerBoundarySeq g n ξ)‖ ^ 2
          ∂Complex.unitCircleMeasure =
        ∫ ξ, ‖ψ ξ - Q ξ‖ ^ 2 ∂Complex.unitCircleMeasure := by
      have haesm : AEStronglyMeasurable (fun ξ ↦ ‖ψ ξ - Q ξ‖ ^ 2) Complex.unitCircleMeasure :=
        (continuous_pow 2).comp_aestronglyMeasurable (hψ.sub hQ_mem).aestronglyMeasurable.norm
      conv_rhs => rw [← hmp.map_eq]
      exact (integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ haesm)).symm
    rw [hQ_comp_eq] at ha_le
    rw [hψQ_comp_eq] at hb_le
    have h1 : (1 / (2 * δ)) * (∫ ξ, ‖φ ξ - P ξ‖ ^ 2 ∂Complex.unitCircleMeasure) ≤ δ / 2 := by
      calc (1 / (2 * δ)) * (∫ ξ, ‖φ ξ - P ξ‖ ^ 2 ∂Complex.unitCircleMeasure)
          ≤ (1 / (2 * δ)) * δ ^ 2 :=
            mul_le_mul_of_nonneg_left hP_approx (by positivity)
        _ = δ / 2 := by field_simp [hδ_pos.ne']
    have h2 : (1 / (2 * δ)) * (∫ ξ, ‖ψ ξ - Q ξ‖ ^ 2 ∂Complex.unitCircleMeasure) ≤ δ / 2 := by
      calc (1 / (2 * δ)) * (∫ ξ, ‖ψ ξ - Q ξ‖ ^ 2 ∂Complex.unitCircleMeasure)
          ≤ (1 / (2 * δ)) * δ ^ 2 :=
            mul_le_mul_of_nonneg_left hQ_approx (by positivity)
        _ = δ / 2 := by field_simp [hδ_pos.ne']
    have hδC : δ * C ≤ ε / 3 := by
      calc δ * C ≤ (ε / (3 * C)) * C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC_pos.le
        _ = ε / 3 := by field_simp [hC_pos.ne']
    have ha_le' : ‖∫ ξ, (φ ξ - P ξ) * Q (innerBoundarySeq g n ξ) ∂Complex.unitCircleMeasure‖ ≤
        δ / 2 + (δ / 2) * (2 * Iψ + 2) :=
      ha_le.trans (add_le_add h1 (mul_le_mul_of_nonneg_left hIQ_le (by positivity)))
    have hb_le' : ‖∫ ξ, φ ξ * (ψ (innerBoundarySeq g n ξ) - Q (innerBoundarySeq g n ξ))
        ∂Complex.unitCircleMeasure‖ ≤ δ / 2 + (δ / 2) * Iφ := by
      have hb_comm :
          ∫ ξ, φ ξ * (ψ (innerBoundarySeq g n ξ) - Q (innerBoundarySeq g n ξ))
            ∂Complex.unitCircleMeasure =
          ∫ ξ, (ψ (innerBoundarySeq g n ξ) - Q (innerBoundarySeq g n ξ)) * φ ξ
            ∂Complex.unitCircleMeasure :=
        integral_congr_ae (Eventually.of_forall fun ξ ↦ mul_comm _ _)
      rw [hb_comm]
      exact hb_le.trans (add_le_add h2 le_rfl)
    calc ‖(∫ ξ, (φ ξ - P ξ) * Q (innerBoundarySeq g n ξ) ∂Complex.unitCircleMeasure) +
            ∫ ξ, φ ξ * (ψ (innerBoundarySeq g n ξ) - Q (innerBoundarySeq g n ξ))
              ∂Complex.unitCircleMeasure‖
        ≤ ‖∫ ξ, (φ ξ - P ξ) * Q (innerBoundarySeq g n ξ) ∂Complex.unitCircleMeasure‖ +
            ‖∫ ξ, φ ξ * (ψ (innerBoundarySeq g n ξ) - Q (innerBoundarySeq g n ξ))
              ∂Complex.unitCircleMeasure‖ := norm_add_le _ _
      _ ≤ (δ / 2 + (δ / 2) * (2 * Iψ + 2)) + (δ / 2 + (δ / 2) * Iφ) :=
          add_le_add ha_le' hb_le'
      _ ≤ δ * C := by dsimp [C]; nlinarith [hIφ_nn, hIψ_nn]
      _ ≤ ε / 3 := hδC
  have ht3 :
      ‖(∫ ξ, P ξ ∂Complex.unitCircleMeasure) * (∫ ξ, Q ξ ∂Complex.unitCircleMeasure) -
        (∫ ξ, φ ξ ∂Complex.unitCircleMeasure) * (∫ ξ, ψ ξ ∂Complex.unitCircleMeasure)‖ < ε / 3 := by
    have hsplit :
        (∫ ξ, P ξ ∂Complex.unitCircleMeasure) * (∫ ξ, Q ξ ∂Complex.unitCircleMeasure) -
          (∫ ξ, φ ξ ∂Complex.unitCircleMeasure) * (∫ ξ, ψ ξ ∂Complex.unitCircleMeasure) =
        (∫ ξ, (P ξ - φ ξ) * 1 ∂Complex.unitCircleMeasure) *
            (∫ ξ, Q ξ ∂Complex.unitCircleMeasure) +
          (∫ ξ, φ ξ ∂Complex.unitCircleMeasure) *
            (∫ ξ, (Q ξ - ψ ξ) * 1 ∂Complex.unitCircleMeasure) := by
      simp_rw [mul_one]
      rw [integral_sub (hP_mem.integrable one_le_two) (hφ.integrable one_le_two),
        integral_sub (hQ_mem.integrable one_le_two) (hψ.integrable one_le_two)]
      ring
    rw [hsplit]
    have hPφ_le := norm_integral_mul_le_of_memLp (hP_mem.sub hφ) (memLp_const (1 : ℂ)) hδ_pos
    have hQψ_le := norm_integral_mul_le_of_memLp (hQ_mem.sub hψ) (memLp_const (1 : ℂ)) hδ_pos
    have hPφ_sq : ∫ ξ, ‖P ξ - φ ξ‖ ^ 2 ∂Complex.unitCircleMeasure ≤ δ ^ 2 := by
      simpa only [norm_sub_rev] using hP_approx
    have hQψ_sq : ∫ ξ, ‖Q ξ - ψ ξ‖ ^ 2 ∂Complex.unitCircleMeasure ≤ δ ^ 2 := by
      simpa only [norm_sub_rev] using hQ_approx
    have h1 : ‖∫ ξ, (P ξ - φ ξ) * 1 ∂Complex.unitCircleMeasure‖ ≤ δ := by
      have h1' : (1 / (2 * δ)) * (∫ ξ, ‖P ξ - φ ξ‖ ^ 2 ∂Complex.unitCircleMeasure) ≤ δ / 2 := by
        calc (1 / (2 * δ)) * (∫ ξ, ‖P ξ - φ ξ‖ ^ 2 ∂Complex.unitCircleMeasure)
            ≤ (1 / (2 * δ)) * δ ^ 2 := mul_le_mul_of_nonneg_left hPφ_sq (by positivity)
          _ = δ / 2 := by field_simp [hδ_pos.ne']
      simp only [Pi.sub_apply, norm_one, one_pow, integral_const, probReal_univ,
        smul_eq_mul, mul_one] at hPφ_le
      simpa only [mul_one] using hPφ_le.trans (by linarith)
    have h2 : ‖∫ ξ, (Q ξ - ψ ξ) * 1 ∂Complex.unitCircleMeasure‖ ≤ δ := by
      have h2' : (1 / (2 * δ)) * (∫ ξ, ‖Q ξ - ψ ξ‖ ^ 2 ∂Complex.unitCircleMeasure) ≤ δ / 2 := by
        calc (1 / (2 * δ)) * (∫ ξ, ‖Q ξ - ψ ξ‖ ^ 2 ∂Complex.unitCircleMeasure)
            ≤ (1 / (2 * δ)) * δ ^ 2 := mul_le_mul_of_nonneg_left hQψ_sq (by positivity)
          _ = δ / 2 := by field_simp [hδ_pos.ne']
      simp only [Pi.sub_apply, norm_one, one_pow, integral_const, probReal_univ,
        smul_eq_mul, mul_one] at hQψ_le
      simpa only [mul_one] using hQψ_le.trans (by linarith)
    have hQ_int_le : ‖∫ ξ, Q ξ ∂Complex.unitCircleMeasure‖ ≤ Iψ + 2 := by
      have h1' := norm_integral_mul_le_of_memLp (memLp_const (1 : ℂ)) hQ_mem
        (by norm_num : (0 : ℝ) < 1)
      simp only [one_mul, norm_one, one_pow, integral_const, probReal_univ, smul_eq_mul,
        mul_one] at h1'
      linarith [hIQ_le]
    have hφ_int_le : ‖∫ ξ, φ ξ ∂Complex.unitCircleMeasure‖ ≤ Iφ + 1 := by
      have h1' := norm_integral_mul_le_of_memLp (memLp_const (1 : ℂ)) hφ
        (by norm_num : (0 : ℝ) < 1)
      simp only [one_mul, norm_one, one_pow, integral_const, probReal_univ, smul_eq_mul,
        mul_one] at h1'
      linarith
    have hδC : δ * C ≤ ε / 3 := by
      calc δ * C ≤ (ε / (3 * C)) * C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC_pos.le
        _ = ε / 3 := by field_simp [hC_pos.ne']
    let x1 : ℂ := (∫ ξ, (P ξ - φ ξ) * 1 ∂Complex.unitCircleMeasure) *
      (∫ ξ, Q ξ ∂Complex.unitCircleMeasure)
    let x2 : ℂ := (∫ ξ, φ ξ ∂Complex.unitCircleMeasure) *
      (∫ ξ, (Q ξ - ψ ξ) * 1 ∂Complex.unitCircleMeasure)
    have hx12 : ‖x1 + x2‖ ≤ ‖x1‖ + ‖x2‖ := norm_add_le x1 x2
    have hx1_norm : ‖x1‖ ≤ δ * (Iψ + 2) := by
      dsimp [x1]; rw [norm_mul]
      exact mul_le_mul h1 hQ_int_le (norm_nonneg _) hδ_pos.le
    have hx2_norm : ‖x2‖ ≤ (Iφ + 1) * δ := by
      dsimp [x2]; rw [norm_mul]
      exact mul_le_mul hφ_int_le h2 (norm_nonneg _) (by positivity)
    change ‖x1 + x2‖ < ε / 3
    calc ‖x1 + x2‖ ≤ ‖x1‖ + ‖x2‖ := hx12
      _ ≤ δ * (Iψ + 2) + (Iφ + 1) * δ := add_le_add hx1_norm hx2_norm
      _ < δ * C := by dsimp [C]; nlinarith
      _ ≤ ε / 3 := hδC
  have ht2 := Metric.tendsto_nhds.mp (hpoly S T a b) (ε / 3) (by positivity)
  filter_upwards [ht2] with n hn
  rw [dist_eq_norm] at hn ⊢
  let d1 : ℂ := (∫ ξ, φ ξ * ψ (innerBoundarySeq g n ξ) ∂Complex.unitCircleMeasure) -
    (∫ ξ, P ξ * Q (innerBoundarySeq g n ξ) ∂Complex.unitCircleMeasure)
  let d2 : ℂ := (∫ ξ, P ξ * Q (innerBoundarySeq g n ξ) ∂Complex.unitCircleMeasure) -
    (∫ ξ, P ξ ∂Complex.unitCircleMeasure) * (∫ ξ, Q ξ ∂Complex.unitCircleMeasure)
  let d3 : ℂ := (∫ ξ, P ξ ∂Complex.unitCircleMeasure) * (∫ ξ, Q ξ ∂Complex.unitCircleMeasure) -
    (∫ ξ, φ ξ ∂Complex.unitCircleMeasure) * (∫ ξ, ψ ξ ∂Complex.unitCircleMeasure)
  have htri :
      (∫ ξ, φ ξ * ψ (innerBoundarySeq g n ξ) ∂Complex.unitCircleMeasure) -
        (∫ ξ, φ ξ ∂Complex.unitCircleMeasure) * (∫ ξ, ψ ξ ∂Complex.unitCircleMeasure) =
      d1 + d2 + d3 := by dsimp [d1, d2, d3]; ring
  rw [htri]
  have hnorm3 : ‖d1 + d2 + d3‖ ≤ ‖d1‖ + ‖d2‖ + ‖d3‖ :=
    (norm_add_le (d1 + d2) d3).trans (add_le_add (norm_add_le d1 d2) le_rfl)
  change ‖d1 + d2 + d3‖ < ε
  linarith [ht1 n]

/-- **Theorem 5.2, sufficiency (`\label{thm:mixusual}`)**: if `{g_n}` is a contracting sequence of
inner functions fixing `0`, then `{\hat{G}_n}` is mixing in the usual sense on `(∂𝔻, m)`. -/
theorem isUsualMixingSeq_innerBoundarySeq_of_isContracting {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, Complex.IsInnerFunction (g n)) (hg0 : ∀ n, g n 0 = 0)
    (hcont : IsContractingInnerSeq g) :
    IsUsualMixingSeq Complex.unitCircleMeasure (innerBoundarySeq g) := by
  have : IsProbabilityMeasure Complex.unitCircleMeasure :=
    Complex.isProbabilityMeasure_unitCircleMeasure
  intro A B hA hB
  let φ : ℂ → ℂ := A.indicator 1
  let ψ : ℂ → ℂ := B.indicator 1
  have hφ : MemLp φ 2 Complex.unitCircleMeasure :=
    MemLp.of_bound (measurable_const.indicator hA).aestronglyMeasurable 1
      (Eventually.of_forall fun ξ ↦ by by_cases h : ξ ∈ A <;> simp [φ, h])
  have hψ : MemLp ψ 2 Complex.unitCircleMeasure :=
    MemLp.of_bound (measurable_const.indicator hB).aestronglyMeasurable 1
      (Eventually.of_forall fun ξ ↦ by by_cases h : ξ ∈ B <;> simp [ψ, h])
  have hlim := tendsto_integral_mul_comp_of_isContracting hg hg0 hcont hφ hψ
  have hre_lim := (Complex.continuous_re.continuousAt.tendsto.comp hlim)
  simp only [Function.comp_def] at hre_lim
  have hlhs_eq : ∀ n : ℕ,
      (∫ ξ, φ ξ * ψ (innerBoundarySeq g n ξ) ∂Complex.unitCircleMeasure).re =
        (Complex.unitCircleMeasure (A ∩ innerBoundarySeq g n ⁻¹' B)).toReal := by
    intro n
    have hmeas_n : Measurable (innerBoundarySeq g n) :=
      (isInnerFunction_innerCompSeq hg n).measurable_innerRadialMap
    have hprod : (fun ξ ↦ φ ξ * ψ (innerBoundarySeq g n ξ)) =
        (A ∩ innerBoundarySeq g n ⁻¹' B).indicator (fun _ ↦ (1 : ℂ)) := by
      ext ξ
      by_cases h1 : ξ ∈ A <;> by_cases h2 : innerBoundarySeq g n ξ ∈ B <;> simp [φ, ψ, h1, h2]
    rw [hprod, integral_indicator_const 1 (hA.inter (hmeas_n hB))]
    simp [Measure.real]
  have hrhs_eq :
      ((∫ ξ, φ ξ ∂Complex.unitCircleMeasure) * (∫ ξ, ψ ξ ∂Complex.unitCircleMeasure)).re =
        (Complex.unitCircleMeasure A * Complex.unitCircleMeasure B).toReal := by
    have hφ_int : ∫ ξ, φ ξ ∂Complex.unitCircleMeasure =
        ((Complex.unitCircleMeasure A).toReal : ℂ) := by
      change ∫ ξ, A.indicator (fun _ ↦ (1 : ℂ)) ξ ∂Complex.unitCircleMeasure = _
      rw [integral_indicator_const 1 hA]
      simp [Measure.real]
    have hψ_int : ∫ ξ, ψ ξ ∂Complex.unitCircleMeasure =
        ((Complex.unitCircleMeasure B).toReal : ℂ) := by
      change ∫ ξ, B.indicator (fun _ ↦ (1 : ℂ)) ξ ∂Complex.unitCircleMeasure = _
      rw [integral_indicator_const 1 hB]
      simp [Measure.real]
    rw [hφ_int, hψ_int, ← Complex.ofReal_mul, Complex.ofReal_re, ENNReal.toReal_mul]
  simp_rw [hlhs_eq] at hre_lim
  rw [hrhs_eq] at hre_lim
  exact (ENNReal.tendsto_toReal_iff (fun _ ↦ measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp hre_lim

private lemma tendsto_diskHarmonicMeasure_apply {w : ℕ → ℂ} {w₀ : ℂ}
    (hw₀ : w₀ ∈ ball (0 : ℂ) 1) (hw_lim : Tendsto w atTop (𝓝 w₀))
    {B : Set ℂ} (hB : MeasurableSet B) :
    Tendsto (fun n : ℕ ↦ Complex.diskHarmonicMeasure (w n) B) atTop
      (𝓝 (Complex.diskHarmonicMeasure w₀ B)) := by
  have : IsProbabilityMeasure Complex.unitCircleMeasure :=
    Complex.isProbabilityMeasure_unitCircleMeasure
  let r : ℝ := (‖w₀‖ + 1) / 2
  have hw₀_lt1 : ‖w₀‖ < 1 := mem_ball_zero_iff.mp hw₀
  have hr_gt : ‖w₀‖ < r := by dsimp [r]; linarith
  have hr_lt1 : r < 1 := by dsimp [r]; linarith
  have hr_nn : 0 ≤ r := (norm_nonneg w₀).trans hr_gt.le
  have hev_r : ∀ᶠ n : ℕ in atTop, ‖w n‖ < r :=
    (Metric.tendsto_nhds.mp hw_lim (r - ‖w₀‖) (by linarith)).mono fun n hn ↦ by
      rw [dist_eq_norm] at hn
      linarith [norm_sub_norm_le (w n) w₀]
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_r
  have hreal_lim : Tendsto (fun n : ℕ ↦
      ∫ ξ, B.indicator (fun _ ↦ (1 : ℝ)) ξ * poissonKernel 0 (w (n + N₀)) ξ
        ∂Complex.unitCircleMeasure)
      atTop (𝓝 (∫ ξ, B.indicator (fun _ ↦ (1 : ℝ)) ξ * poissonKernel 0 w₀ ξ
        ∂Complex.unitCircleMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 + r) / (1 - r)) ?_
      (integrable_const _) ?_ ?_
    · intro n
      have hK_meas : Measurable (poissonKernel 0 (w (n + N₀))) := by
        have : poissonKernel 0 (w (n + N₀)) =
            fun z ↦ (‖z - 0‖ ^ 2 - ‖w (n + N₀) - 0‖ ^ 2) /
              ‖z - 0 - (w (n + N₀) - 0)‖ ^ 2 :=
          funext (poissonKernel_def 0 (w (n + N₀)))
        rw [this]; fun_prop
      exact ((measurable_const.indicator hB).mul hK_meas).aestronglyMeasurable
    · intro n
      have hwn : ‖w (n + N₀)‖ < r := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
      filter_upwards [Complex.ae_mem_unitCircleSet] with ξ hξ
      have hξ1 : ‖ξ‖ = 1 := Complex.mem_unitCircleSet_iff.mp hξ
      have hKeq : poissonKernel 0 (w (n + N₀)) ξ =
          (1 - ‖w (n + N₀)‖ ^ 2) / ‖ξ - w (n + N₀)‖ ^ 2 := by
        rw [poissonKernel_def, sub_zero, sub_zero, hξ1, one_pow]
      have hKnn : 0 ≤ poissonKernel 0 (w (n + N₀)) ξ := by
        rw [hKeq]
        refine div_nonneg ?_ (sq_nonneg _)
        nlinarith [norm_nonneg (w (n + N₀))]
      have hKbd : poissonKernel 0 (w (n + N₀)) ξ ≤ (1 + r) / (1 - r) := by
        rw [hKeq]
        have h1w_pos : 0 < 1 - ‖w (n + N₀)‖ := by linarith
        have h1r_pos : 0 < 1 - r := by linarith
        have hdiff_ge1 : 1 - ‖w (n + N₀)‖ ≤ ‖ξ - w (n + N₀)‖ := by
          linarith [norm_sub_norm_le ξ (w (n + N₀))]
        have hdiff_ge2 : 1 - r ≤ ‖ξ - w (n + N₀)‖ := by linarith
        have hden_le : (1 - ‖w (n + N₀)‖) * (1 - r) ≤ ‖ξ - w (n + N₀)‖ ^ 2 := by
          rw [sq]
          exact mul_le_mul hdiff_ge1 hdiff_ge2 h1r_pos.le (norm_nonneg _)
        have hnum_eq : 1 - ‖w (n + N₀)‖ ^ 2 =
            (1 - ‖w (n + N₀)‖) * (1 + ‖w (n + N₀)‖) := by ring
        calc (1 - ‖w (n + N₀)‖ ^ 2) / ‖ξ - w (n + N₀)‖ ^ 2
            ≤ ((1 - ‖w (n + N₀)‖) * (1 + ‖w (n + N₀)‖)) /
                ((1 - ‖w (n + N₀)‖) * (1 - r)) := by
              rw [hnum_eq]
              exact div_le_div₀ (by positivity) le_rfl (mul_pos h1w_pos h1r_pos) hden_le
          _ = (1 + ‖w (n + N₀)‖) / (1 - r) :=
              mul_div_mul_left _ _ h1w_pos.ne'
          _ ≤ (1 + r) / (1 - r) :=
              div_le_div_of_nonneg_right (by linarith) h1r_pos.le
      by_cases hξB : ξ ∈ B
      · simp [hξB, Real.norm_of_nonneg hKnn, hKbd]
      · have hC : 0 ≤ (1 + r) / (1 - r) := div_nonneg (by linarith) (by linarith)
        simp [hξB, hC]
    · filter_upwards [Complex.ae_mem_unitCircleSet] with ξ hξ
      have hne : ξ - 0 - (w₀ - 0) ≠ 0 := by
        intro h0
        have heq : ξ = w₀ := by linear_combination h0
        linarith [Complex.mem_unitCircleSet_iff.mp hξ, hw₀_lt1, congrArg norm heq]
      have hK_cont : ContinuousAt (fun z : ℂ ↦ poissonKernel 0 z ξ) w₀ := by
        have hfn : (fun z : ℂ ↦ poissonKernel 0 z ξ) =
            fun z ↦ (‖ξ - 0‖ ^ 2 - ‖z - 0‖ ^ 2) / ‖ξ - 0 - (z - 0)‖ ^ 2 :=
          funext fun z ↦ poissonKernel_def 0 z ξ
        rw [hfn]
        fun_prop (disch := positivity)
      exact tendsto_const_nhds.mul
        (hK_cont.tendsto.comp (hw_lim.comp (tendsto_add_atTop_nat N₀)))
  have htoReal : ∀ z ∈ ball (0 : ℂ) 1,
      (Complex.diskHarmonicMeasure z B).toReal =
        ∫ ξ, B.indicator (fun _ ↦ (1 : ℝ)) ξ * poissonKernel 0 z ξ
          ∂Complex.unitCircleMeasure := by
    intro z hz
    have h1 := Complex.integral_diskHarmonicMeasure_eq hz (B.indicator (fun _ ↦ (1 : ℝ)))
    rw [integral_indicator_const 1 hB, smul_eq_mul, mul_one] at h1
    change (Complex.diskHarmonicMeasure z B).toReal = _ at h1
    rw [h1]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm]
  have hreal_shift : Tendsto (fun n : ℕ ↦
      (Complex.diskHarmonicMeasure (w (n + N₀)) B).toReal) atTop
      (𝓝 (Complex.diskHarmonicMeasure w₀ B).toReal) := by
    rw [htoReal w₀ hw₀]
    refine hreal_lim.congr fun n ↦ ?_
    exact (htoReal (w (n + N₀))
      (mem_ball_zero_iff.mpr ((hN₀ (n + N₀) (Nat.le_add_left N₀ n)).trans hr_lt1))).symm
  have hprob_w₀ : IsProbabilityMeasure (Complex.diskHarmonicMeasure w₀) :=
    Complex.isProbabilityMeasure_diskHarmonicMeasure hw₀
  have hprob_wn : ∀ n : ℕ, IsProbabilityMeasure (Complex.diskHarmonicMeasure (w (n + N₀))) :=
    fun n ↦ Complex.isProbabilityMeasure_diskHarmonicMeasure
      (mem_ball_zero_iff.mpr ((hN₀ (n + N₀) (Nat.le_add_left N₀ n)).trans hr_lt1))
  have hmeas_shift : Tendsto (fun n : ℕ ↦ Complex.diskHarmonicMeasure (w (n + N₀)) B) atTop
      (𝓝 (Complex.diskHarmonicMeasure w₀ B)) :=
    (ENNReal.tendsto_toReal_iff
      (fun n ↦ measure_ne_top (Complex.diskHarmonicMeasure (w (n + N₀))) B)
      (measure_ne_top (Complex.diskHarmonicMeasure w₀) B)).mp hreal_shift
  exact (tendsto_add_atTop_iff_nat N₀).mp hmeas_shift

private lemma ae_innerBoundarySeq_eq_nonautonomousComp {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, Complex.IsInnerFunction (g n)) (n : ℕ) :
    innerBoundarySeq g n =ᵐ[Complex.unitCircleMeasure]
      nonautonomousComp (fun k ↦ Complex.innerRadialMap (g k)) n := by
  induction n with
  | zero =>
      exact Complex.ae_mem_unitCircleSet.mono fun ξ hξ ↦
        Complex.innerRadialMap_of_continuousAt hξ continuousAt_id
  | succ n ih =>
      have hc := (isInnerFunction_innerCompSeq hg n).ae_innerRadialMap_comp
        (hg n).isBoundedHolomorphicOn
      filter_upwards [hc, ih] with ξ h1 h2
      change Complex.innerRadialMap (g n ∘ innerCompSeq g n) ξ =
        Complex.innerRadialMap (g n)
          (nonautonomousComp (fun k ↦ Complex.innerRadialMap (g k)) n ξ)
      rw [h1, Function.comp_apply]
      exact congrArg (Complex.innerRadialMap (g n)) h2

/-- **Theorem 5.2 (`\label{thm:mixusual}`)**: for a sequence `{g_n}` of inner functions fixing `0`,
`{\hat{G}_n}` is mixing in the usual sense on `(∂𝔻, m)` if and only if `{g_n}` is contracting. -/
theorem isUsualMixingSeq_innerBoundarySeq_iff_isContracting {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, Complex.IsInnerFunction (g n)) (hg0 : ∀ n, g n 0 = 0) :
    IsUsualMixingSeq Complex.unitCircleMeasure (innerBoundarySeq g) ↔
      IsContractingInnerSeq g := by
  refine ⟨fun hmix ↦ ?_, isUsualMixingSeq_innerBoundarySeq_of_isContracting hg hg0⟩
  by_contra hncont
  have : IsProbabilityMeasure Complex.unitCircleMeasure :=
    Complex.isProbabilityMeasure_unitCircleMeasure
  have hbdd : TauCeti.IsLocallyBoundedOn (innerCompSeq g) (ball (0 : ℂ) 1) := by
    simp only [TauCeti.isLocallyBoundedOn_def]
    exact fun _ hK_sub _ ↦
      ⟨1, fun n w hw ↦ ((isInnerFunction_innerCompSeq hg n).norm_lt_one (hK_sub hw)).le⟩
  obtain ⟨sub, H, hsub_mono, _, hH_loc⟩ := TauCeti.montel isOpen_ball
    (fun n ↦ (isInnerFunction_innerCompSeq hg n).differentiableOn) hbdd
  obtain ⟨hH_inner, _, hH_nonconst⟩ := tendsto_subseq_innerCompSeq_isInnerFunction hg hg0 hncont
    hsub_mono (fun z hz ↦ hH_loc.tendsto_at hz)
  push Not at hH_nonconst
  obtain ⟨z, hz, hHz_ne⟩ := hH_nonconst
  have : IsProbabilityMeasure (Complex.diskHarmonicMeasure z) :=
    Complex.isProbabilityMeasure_diskHarmonicMeasure hz
  have hac : Complex.diskHarmonicMeasure z ≪ Complex.unitCircleMeasure :=
    Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦
      (Complex.diskHarmonicMeasure_eq_zero_iff hz hs).mpr hs0
  have hmeas_eq : Complex.diskHarmonicMeasure (H z) = Complex.unitCircleMeasure := by
    ext B hB
    have hmix_eq : IsUsualMixingSeq Complex.unitCircleMeasure
        (nonautonomousComp (fun n ↦ Complex.innerRadialMap (g n))) :=
      (isUsualMixingSeq_congr_ae (ae_innerBoundarySeq_eq_nonautonomousComp hg)).mp hmix
    have hlem51 := tendsto_measure_preimage_of_isUsualMixingSeq hac
      (fun n ↦ (hg n).measurePreserving_innerRadialMap_of_apply_zero (hg0 n)) hmix_eq hB
    have hlim1 : Tendsto (fun k : ℕ ↦ Complex.diskHarmonicMeasure z
        (innerBoundarySeq g (sub k) ⁻¹' B)) atTop (𝓝 (Complex.unitCircleMeasure B)) := by
      refine (hlem51.comp hsub_mono.tendsto_atTop).congr fun k ↦ ?_
      refine measure_congr ?_
      filter_upwards [hac (ae_innerBoundarySeq_eq_nonautonomousComp hg (sub k))] with ξ hξ
      simp [Set.mem_preimage, hξ]
    have hlowner : ∀ k : ℕ,
        Complex.diskHarmonicMeasure z (innerBoundarySeq g (sub k) ⁻¹' B) =
          Complex.diskHarmonicMeasure (innerCompSeq g (sub k) z) B := by
      intro k
      change Complex.diskHarmonicMeasure z
        (Complex.innerRadialMap (innerCompSeq g (sub k)) ⁻¹' B) = _
      rw [← Measure.map_apply
          (isInnerFunction_innerCompSeq hg (sub k)).measurable_innerRadialMap hB,
        (isInnerFunction_innerCompSeq hg (sub k)).map_innerRadialMap_diskHarmonicMeasure hz]
    simp_rw [hlowner] at hlim1
    have hlim2 := tendsto_diskHarmonicMeasure_apply (hH_inner.mapsTo hz) (hH_loc.tendsto_at hz) hB
    exact tendsto_nhds_unique hlim2 hlim1
  have hint_id : ∫ ξ, (ξ : ℂ) ∂Complex.diskHarmonicMeasure (H z) = H z := by
    rw [Complex.integral_diskHarmonicMeasure_eq (hH_inner.mapsTo hz)]
    have hpois := Complex.eq_integral_poissonKernel_innerRadialMap_of_isBoundedHolomorphicOn
      Complex.isInnerFunction_id.isBoundedHolomorphicOn (hH_inner.mapsTo hz)
    have hae_id : (fun ξ : ℂ ↦ poissonKernel 0 (H z) ξ • Complex.innerRadialMap id ξ) =ᵐ[
        Complex.unitCircleMeasure] fun ξ : ℂ ↦ poissonKernel 0 (H z) ξ • ξ :=
      Complex.ae_mem_unitCircleSet.mono fun ξ hξ ↦ by
        dsimp only
        rw [Complex.innerRadialMap_of_continuousAt hξ continuousAt_id, id_eq]
    rw [← integral_congr_ae hae_id, ← hpois, id_eq]
  have hint_zero : ∫ ξ, (ξ : ℂ) ∂Complex.unitCircleMeasure = 0 := by
    have h1 := integral_trigMonomial_eq_zero (by decide : (1 : ℤ) ≠ 0)
    simpa [trigMonomial_def] using h1
  rw [hmeas_eq, hint_zero] at hint_id
  exact hHz_ne hint_id.symm

end UsualMixing

end Papers.arxiv_2405_06411
