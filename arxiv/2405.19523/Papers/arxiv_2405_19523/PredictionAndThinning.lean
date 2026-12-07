module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Jansson, Ottmar Cronie, "Comparison
   of Point Process Learning and its special case Takacs-Fiksel estimation", arXiv:2405.19523
   (v3), https://arxiv.org/abs/2405.19523. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19523.Defs

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Point Process Distributional Properties, Thinning, Cross-Validation, and Losses

This module proves the Section 2 structural results of Jansson and Cronie (`arXiv:2405.19523v3`),
including a concrete Poisson point process witness for `IsPapangelouGNZ`, thinning
superposition and intensity identities, cross-validation split characterizations, the bias–variance
MSE decomposition, innovation and Stoyan–Grabarnik identities, and the PPL loss inequalities.

## Main declarations

- `Papers.«arxiv-2405.19523».isPapangelouGNZ_poissonConfigMeasure`: concrete GNZ witness for
  `poissonConfigMeasure z ν` with constant Papangelou conditional intensity `(z : ℝ)`.
- `Papers.«arxiv-2405.19523».isAttractiveModel_and_isRepulsiveModel_iff`: characterization of
  simultaneously attractive and repulsive models as Poisson-type models.
- `Papers.«arxiv-2405.19523».thinTraining_union_thinValidation`,
  `Papers.«arxiv-2405.19523».disjoint_thinTraining_thinValidation`,
  `Papers.«arxiv-2405.19523».integral_thinnedTrainCondIntensity`: thinning superposition,
  disjointness, and training intensity formula $\rho_{X^T}(u) = (1 - p(u)) \rho_X(u)$.
- `Papers.«arxiv-2405.19523».isCVSplit_cvSplitOfThinning`,
  `Papers.«arxiv-2405.19523».isCVSplit_cvSplitOfMarking`,
  `Papers.«arxiv-2405.19523».isCVSplit_blockCVSplit`,
  `Papers.«arxiv-2405.19523».isGenMultinomialRetention_uniform`,
  `Papers.«arxiv-2405.19523».isGenMultinomialRetention_blockPartition`: CV splitting schemes.
- `Papers.«arxiv-2405.19523».estimatorMSE_eq_variance_add_bias_sq`,
  `Papers.«arxiv-2405.19523».predictionError_union_disjoint`,
  `Papers.«arxiv-2405.19523».integral_innovationError_eq_zero`,
  `Papers.«arxiv-2405.19523».innovationError_normGradTestFun_eq`,
  `Papers.«arxiv-2405.19523».predictionError_stoyanGrabarnikTestFun`,
  `Papers.«arxiv-2405.19523».pplLoss3_le_pplLoss1_sq`,
  `Papers.«arxiv-2405.19523».pplLoss3_le_pplLoss2`: MSE, innovation, test function, and loss
  results.

## Source correspondence

- `main.tex` (`arXiv:2405.19523v3`), Section 2
  (`\label{sec:dist_char}`, `\label{s:Marking}`, `\label{s:CV}`, `\label{sec:PredErr}`,
  `\label{s:auto_innov_TF}`, `\label{e:L1_2}`, `\label{e:L3}`).

## Formalization notes

- `main.tex:364` states $\rho_{X^T}(u) = p(u) \rho_X(u)$ in prose after `\eqref{e:ThinnedPap}`,
  whereas `\eqref{e:ThinnedPap}` yields $\rho_{X^T}(u) = (1 - p(u)) \rho_X(u)$, proved in
  `integral_thinnedTrainCondIntensity`.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2405_19523

/-! ### 1. Distributional characteristics and Poisson GNZ witness -/

section DistributionalTheorems

private lemma configWindowSum_split_pos_neg {S : Type*} [Bornology S] {A : Set S} (hA : IsBounded A)
    (z : PointConfig S) (f : S → ℝ) :
    configWindowSum A z (fun u ↦ max (f u) 0) =
      (1 / 2 : ℝ) * (configWindowSum A z f + configWindowSum A z (fun u ↦ |f u|)) ∧
    configWindowSum A z (fun u ↦ max (-f u) 0) =
      (1 / 2 : ℝ) * (configWindowSum A z (fun u ↦ |f u|) - configWindowSum A z f) := by
  constructor
  · rw [← configWindowSum_add hA, ← configWindowSum_const_mul]
    refine configWindowSum_congr fun u _ ↦ ?_
    rcases le_total 0 (f u) with hu | hu <;> simp [abs_of_nonneg, abs_of_nonpos, hu]; linarith
  · rw [← configWindowSum_sub hA, ← configWindowSum_const_mul]
    refine configWindowSum_congr fun u _ ↦ ?_
    rcases le_total 0 (f u) with hu | hu <;> simp [abs_of_nonneg, abs_of_nonpos, hu]; linarith

private lemma lintegral_configWindowSum_nonneg_poissonConfigMeasure {S : Type*}
    [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]
    (z : ℝ≥0) (ν : Measure S) [IsLocallyFiniteMeasure ν] [NullSingletonClass ν]
    {A : Set S} (hAb : IsBounded A) (hAm : MeasurableSet A)
    {g : S → PointConfig S → ℝ} (hgMeas : Measurable (Function.uncurry g))
    (hg0 : ∀ u x, 0 ≤ g u x) :
    ∫⁻ ω, ENNReal.ofReal (configWindowSum A ω (fun u ↦ g u (ω.erasePt u)))
        ∂(poissonConfigMeasure z ν) =
      (z : ℝ≥0∞) * ∫⁻ u in A, ∫⁻ ω, ENNReal.ofReal (g u ω) ∂(poissonConfigMeasure z ν) ∂ν := by
  let F : S × PointConfig S → ℝ≥0∞ := fun p ↦ A.indicator (fun u ↦ ENNReal.ofReal (g u p.2)) p.1
  have hF : Measurable F := by
    refine Measurable.indicator ?_ (measurable_fst hAm)
    exact ENNReal.measurable_ofReal.comp hgMeas
  have hmecke := lintegral_tsum_erasePt_poissonConfigMeasure z ν hF
  have hlhs : (fun ω : PointConfig S ↦
      ENNReal.ofReal (configWindowSum A ω (fun u ↦ g u (ω.erasePt u)))) =
      fun ω : PointConfig S ↦ ∑' u : ω.pts, F (u.1, ω.erasePt u.1) := by
    ext ω
    rw [configWindowSum_eq_sum_windowFinset hAb,
      ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ hg0 u _)]
    have hts : (∑' u : ω.pts, F (u.1, ω.erasePt u.1)) =
        ∑' u : ↑(ω.pts ∩ A), ENNReal.ofReal (g u.1 (ω.erasePt u.1)) := by
      rw [tsum_subtype ω.pts (fun u ↦ F (u, ω.erasePt u)),
        tsum_subtype (ω.pts ∩ A) (fun u ↦ ENNReal.ofReal (g u (ω.erasePt u)))]
      refine tsum_congr fun u ↦ ?_
      by_cases huω : u ∈ ω.pts <;> by_cases huA : u ∈ A <;> simp [F, huω, huA]
    rw [hts, PointConfig.windowFinset_def]
    have : Fintype ↑(ω.pts ∩ A) := (ω.finite_inter hAb).fintype
    rw [tsum_fintype, ← Finset.sum_coe_sort (s := (ω.finite_inter hAb).toFinset)]
    let e : ↑(ω.pts ∩ A) ≃ ↑(ω.finite_inter hAb).toFinset :=
      { toFun := fun x ↦ ⟨x.1, (ω.finite_inter hAb).mem_toFinset.mpr x.2⟩
        invFun := fun x ↦ ⟨x.1, (ω.finite_inter hAb).mem_toFinset.mp x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact (Equiv.sum_comp e (fun x ↦ ENNReal.ofReal (g x.1 (ω.erasePt x.1)))).symm
  rw [hlhs, hmecke]
  congr 1
  rw [← lintegral_indicator hAm]
  refine lintegral_congr fun u ↦ ?_
  by_cases huA : u ∈ A
  · simp [F, huA]
  · simp [F, huA]

private lemma configWindowSum_nonneg {S : Type*} [Bornology S] {A : Set S} (hA : IsBounded A)
    (z : PointConfig S) {f : S → ℝ} (hf : ∀ x ∈ z.pts ∩ A, 0 ≤ f x) :
    0 ≤ configWindowSum A z f :=
  (configWindowSum_zero A z).symm.le.trans (configWindowSum_mono hA z hf)

/-- **Non-vacuity Poisson witness for `IsPapangelouGNZ`**: for any `[MetricSpace S]` with
`[ProperSpace S]`, `[BorelSpace S]`, intensity `z : ℝ≥0`, and diffuse locally finite measure
`ν`, `poissonConfigMeasure z ν` satisfies the signed Georgii–Nguyen–Zessin equation with
constant conditional intensity `(z : ℝ)`. -/
theorem isPapangelouGNZ_poissonConfigMeasure {S : Type*}
    [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]
    (z : ℝ≥0) (ν : Measure S) [IsLocallyFiniteMeasure ν] [NullSingletonClass ν] :
    IsPapangelouGNZ (poissonConfigMeasure z ν) ν id (fun _ _ ↦ (z : ℝ)) := by
  let P := poissonConfigMeasure z ν
  rw [isPapangelouGNZ_iff]
  intro A hAb hAm h hMeas hSumInt hSumAbsInt hIntInt hIntAbsInt
  dsimp only [id] at hSumInt hSumAbsInt hIntInt hIntAbsInt ⊢
  by_cases hz : z = 0
  · subst hz
    have hP0 : P = Measure.dirac PointConfig.empty := poissonConfigMeasure_zero_left ν
    simp [P, hP0]
  have hz_pos : (0 : ℝ) < (z : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hz)
  have hz_ne0 : (z : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hz
  let hp : S → PointConfig S → ℝ := fun u x ↦ max (h u x) 0
  let hn : S → PointConfig S → ℝ := fun u x ↦ max (-h u x) 0
  have hp_meas : Measurable (Function.uncurry hp) := hMeas.max measurable_const
  have hn_meas : Measurable (Function.uncurry hn) := hMeas.neg.max measurable_const
  have hp_int : Integrable (fun ω ↦ configWindowSum A ω (fun u ↦ hp u (ω.erasePt u))) P := by
    have hfn : (fun ω ↦ configWindowSum A ω (fun u ↦ hp u (ω.erasePt u))) =
        fun ω ↦ (1 / 2 : ℝ) * (configWindowSum A ω (fun u ↦ h u (ω.erasePt u)) +
          configWindowSum A ω (fun u ↦ |h u (ω.erasePt u)|)) := by
      ext ω; exact (configWindowSum_split_pos_neg hAb ω (fun u ↦ h u (ω.erasePt u))).1
    rw [hfn]; exact (hSumInt.add hSumAbsInt).const_mul (1 / 2)
  have hn_int : Integrable (fun ω ↦ configWindowSum A ω (fun u ↦ hn u (ω.erasePt u))) P := by
    have hfn : (fun ω ↦ configWindowSum A ω (fun u ↦ hn u (ω.erasePt u))) =
        fun ω ↦ (1 / 2 : ℝ) * (configWindowSum A ω (fun u ↦ |h u (ω.erasePt u)|) -
          configWindowSum A ω (fun u ↦ h u (ω.erasePt u))) := by
      ext ω; exact (configWindowSum_split_pos_neg hAb ω (fun u ↦ h u (ω.erasePt u))).2
    rw [hfn]; exact (hSumAbsInt.sub hSumInt).const_mul (1 / 2)
  have hgnz_abs := lintegral_configWindowSum_nonneg_poissonConfigMeasure z ν hAb hAm
    (show Measurable (Function.uncurry fun u x ↦ |h u x|) from continuous_abs.measurable.comp hMeas)
    (fun _ _ ↦ abs_nonneg _)
  have hsum_abs_lt : ∫⁻ ω, ENNReal.ofReal (configWindowSum A ω (fun u ↦ |h u (ω.erasePt u)|))
      ∂P < ⊤ :=
    (ofReal_integral_eq_lintegral_ofReal hSumAbsInt
      (Eventually.of_forall fun ω ↦ configWindowSum_nonneg hAb ω (fun _ _ ↦ abs_nonneg _))
      |>.symm ▸ ENNReal.ofReal_lt_top)
  rw [hgnz_abs, ENNReal.mul_lt_top_iff] at hsum_abs_lt
  have hint_abs_lt : ∫⁻ u in A, ∫⁻ ω, ENNReal.ofReal |h u ω| ∂P ∂ν < ⊤ := by
    rcases hsum_abs_lt with ⟨_, h2⟩ | h0 | h0
    · exact h2
    · exact absurd h0 hz_ne0
    · rw [h0]; exact ENNReal.zero_lt_top
  have hjoint_int : Integrable (Function.uncurry fun u ω ↦ h u ω) ((ν.restrict A).prod P) := by
    refine ⟨hMeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def, lintegral_prod _ hMeas.aestronglyMeasurable.eNorm]
    simpa [Real.eNorm_eq_ofReal_abs] using hint_abs_lt
  have hFub_pos : (∫⁻ u in A, ∫⁻ ω, ENNReal.ofReal (hp u ω) ∂P ∂ν) =
      ∫⁻ ω, ∫⁻ u in A, ENNReal.ofReal (hp u ω) ∂ν ∂P :=
    lintegral_lintegral_swap (ENNReal.measurable_ofReal.comp hp_meas).aemeasurable
  have hFub_neg : (∫⁻ u in A, ∫⁻ ω, ENNReal.ofReal (hn u ω) ∂P ∂ν) =
      ∫⁻ ω, ∫⁻ u in A, ENNReal.ofReal (hn u ω) ∂ν ∂P :=
    lintegral_lintegral_swap (ENNReal.measurable_ofReal.comp hn_meas).aemeasurable
  have hgnz_pos := lintegral_configWindowSum_nonneg_poissonConfigMeasure z ν hAb hAm
    hp_meas (fun _ _ ↦ le_max_right _ _)
  have hgnz_neg := lintegral_configWindowSum_nonneg_poissonConfigMeasure z ν hAb hAm
    hn_meas (fun _ _ ↦ le_max_right _ _)
  rw [hFub_pos] at hgnz_pos
  rw [hFub_neg] at hgnz_neg
  have hprod_pos : Integrable (Function.uncurry hp) ((ν.restrict A).prod P) :=
    hjoint_int.sup (integrable_zero _ _ _)
  have hprod_neg : Integrable (Function.uncurry hn) ((ν.restrict A).prod P) :=
    hjoint_int.neg.sup (integrable_zero _ _ _)
  have hInt_pos_P : Integrable (fun ω ↦ ∫ u in A, hp u ω * (z : ℝ) ∂ν) P := by
    have := hprod_pos.integral_prod_right
    simpa [integral_mul_const] using this.mul_const (z : ℝ)
  have hInt_neg_P : Integrable (fun ω ↦ ∫ u in A, hn u ω * (z : ℝ) ∂ν) P := by
    have := hprod_neg.integral_prod_right
    simpa [integral_mul_const] using this.mul_const (z : ℝ)
  have hpos_eq : ∫ ω, configWindowSum A ω (fun u ↦ hp u (ω.erasePt u)) ∂P =
      ∫ ω, ∫ u in A, hp u ω * (z : ℝ) ∂ν ∂P := by
    have hL : ENNReal.ofReal (∫ ω, configWindowSum A ω (fun u ↦ hp u (ω.erasePt u)) ∂P) =
        ∫⁻ ω, ENNReal.ofReal (configWindowSum A ω (fun u ↦ hp u (ω.erasePt u))) ∂P :=
      ofReal_integral_eq_lintegral_ofReal hp_int
        (Eventually.of_forall fun ω ↦ configWindowSum_nonneg hAb ω (fun _ _ ↦ le_max_right _ _))
    have hR : ENNReal.ofReal (∫ ω, ∫ u in A, hp u ω * (z : ℝ) ∂ν ∂P) =
        (z : ℝ≥0∞) * ∫⁻ ω, ∫⁻ u in A, ENNReal.ofReal (hp u ω) ∂ν ∂P := by
      have hae_u := hprod_pos.prod_left_ae
      rw [ofReal_integral_eq_lintegral_ofReal hInt_pos_P
          (Eventually.of_forall fun ω ↦ setIntegral_nonneg hAm fun _ _ ↦
            mul_nonneg (le_max_right _ _) hz_pos.le)]
      rw [← lintegral_const_mul' (z : ℝ≥0∞) _ (by finiteness)]
      refine lintegral_congr_ae (hae_u.mono fun ω hω ↦ ?_)
      have hω' : Integrable (fun u ↦ hp u ω) (ν.restrict A) := hω
      dsimp only
      rw [← ofReal_integral_eq_lintegral_ofReal hω' (Eventually.of_forall fun _ ↦ le_max_right _ _),
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hz_pos.le,
        ← integral_const_mul (z : ℝ)]
      congr 2; ext u; exact mul_comm _ _
    have h_ofReal_eq : ENNReal.ofReal (∫ ω, configWindowSum A ω (fun u ↦ hp u (ω.erasePt u)) ∂P) =
        ENNReal.ofReal (∫ ω, ∫ u in A, hp u ω * (z : ℝ) ∂ν ∂P) :=
      hL.trans (hgnz_pos.trans hR.symm)
    have hL_nonneg : 0 ≤ ∫ ω, configWindowSum A ω (fun u ↦ hp u (ω.erasePt u)) ∂P :=
      integral_nonneg fun ω ↦ configWindowSum_nonneg hAb ω (fun _ _ ↦ le_max_right _ _)
    have hR_nonneg : 0 ≤ ∫ ω, ∫ u in A, hp u ω * (z : ℝ) ∂ν ∂P :=
      integral_nonneg fun ω ↦ setIntegral_nonneg hAm fun _ _ ↦
        mul_nonneg (le_max_right _ _) hz_pos.le
    exact (ENNReal.ofReal_eq_ofReal_iff hL_nonneg hR_nonneg).mp h_ofReal_eq
  have hneg_eq : ∫ ω, configWindowSum A ω (fun u ↦ hn u (ω.erasePt u)) ∂P =
      ∫ ω, ∫ u in A, hn u ω * (z : ℝ) ∂ν ∂P := by
    have hL : ENNReal.ofReal (∫ ω, configWindowSum A ω (fun u ↦ hn u (ω.erasePt u)) ∂P) =
        ∫⁻ ω, ENNReal.ofReal (configWindowSum A ω (fun u ↦ hn u (ω.erasePt u))) ∂P :=
      ofReal_integral_eq_lintegral_ofReal hn_int
        (Eventually.of_forall fun ω ↦ configWindowSum_nonneg hAb ω (fun _ _ ↦ le_max_right _ _))
    have hR : ENNReal.ofReal (∫ ω, ∫ u in A, hn u ω * (z : ℝ) ∂ν ∂P) =
        (z : ℝ≥0∞) * ∫⁻ ω, ∫⁻ u in A, ENNReal.ofReal (hn u ω) ∂ν ∂P := by
      have hae_u := hprod_neg.prod_left_ae
      rw [ofReal_integral_eq_lintegral_ofReal hInt_neg_P
          (Eventually.of_forall fun ω ↦ setIntegral_nonneg hAm fun _ _ ↦
            mul_nonneg (le_max_right _ _) hz_pos.le)]
      rw [← lintegral_const_mul' (z : ℝ≥0∞) _ (by finiteness)]
      refine lintegral_congr_ae (hae_u.mono fun ω hω ↦ ?_)
      have hω' : Integrable (fun u ↦ hn u ω) (ν.restrict A) := hω
      dsimp only
      rw [← ofReal_integral_eq_lintegral_ofReal hω' (Eventually.of_forall fun _ ↦ le_max_right _ _),
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hz_pos.le,
        ← integral_const_mul (z : ℝ)]
      congr 2; ext u; exact mul_comm _ _
    have h_ofReal_eq : ENNReal.ofReal (∫ ω, configWindowSum A ω (fun u ↦ hn u (ω.erasePt u)) ∂P) =
        ENNReal.ofReal (∫ ω, ∫ u in A, hn u ω * (z : ℝ) ∂ν ∂P) :=
      hL.trans (hgnz_neg.trans hR.symm)
    have hL_nonneg : 0 ≤ ∫ ω, configWindowSum A ω (fun u ↦ hn u (ω.erasePt u)) ∂P :=
      integral_nonneg fun ω ↦ configWindowSum_nonneg hAb ω (fun _ _ ↦ le_max_right _ _)
    have hR_nonneg : 0 ≤ ∫ ω, ∫ u in A, hn u ω * (z : ℝ) ∂ν ∂P :=
      integral_nonneg fun ω ↦ setIntegral_nonneg hAm fun _ _ ↦
        mul_nonneg (le_max_right _ _) hz_pos.le
    exact (ENNReal.ofReal_eq_ofReal_iff hL_nonneg hR_nonneg).mp h_ofReal_eq
  have hsum_split : (fun ω ↦ configWindowSum A ω (fun u ↦ h u (ω.erasePt u))) =
      fun ω ↦ configWindowSum A ω (fun u ↦ hp u (ω.erasePt u)) -
        configWindowSum A ω (fun u ↦ hn u (ω.erasePt u)) := by
    ext ω
    rw [← configWindowSum_sub hAb]
    exact configWindowSum_congr fun u _ ↦
      (max_zero_sub_max_neg_zero_eq_self (h u (ω.erasePt u))).symm
  have hint_split : (fun ω ↦ ∫ u in A, h u ω * (z : ℝ) ∂ν) =ᵐ[P]
      fun ω ↦ (∫ u in A, hp u ω * (z : ℝ) ∂ν) -
        ∫ u in A, hn u ω * (z : ℝ) ∂ν := by
    filter_upwards [hprod_pos.prod_left_ae, hprod_neg.prod_left_ae] with ω hωp hωn
    have hωp' : Integrable (fun u ↦ hp u ω) (ν.restrict A) := hωp
    have hωn' : Integrable (fun u ↦ hn u ω) (ν.restrict A) := hωn
    rw [← integral_sub (hωp'.mul_const (z : ℝ)) (hωn'.mul_const (z : ℝ))]
    refine setIntegral_congr_fun hAm fun u _ ↦ ?_
    dsimp only [hp, hn]
    rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  rw [hsum_split, integral_sub hp_int hn_int, hpos_eq, hneg_eq,
    ← integral_sub hInt_pos_P hInt_neg_P]
  exact (integral_congr_ae hint_split).symm

/-- A model is both attractive and repulsive iff it is configuration-independent (Poisson type). -/
theorem isAttractiveModel_and_isRepulsiveModel_iff {S : Type*} [Bornology S]
    {lam : S → PointConfig S → ℝ} :
    IsAttractiveModel lam ∧ IsRepulsiveModel lam ↔
      ∀ (u : S) (x : PointConfig S), lam u x = lam u PointConfig.empty := by
  rw [isAttractiveModel_iff, isRepulsiveModel_iff]
  refine ⟨fun ⟨hatt, hrep⟩ u x ↦ ?_, fun h ↦ ⟨fun u x y _ ↦ ?_, fun u x y _ ↦ ?_⟩⟩
  · have hsub : (PointConfig.empty : PointConfig S).pts ⊆ x.pts := by
      rw [PointConfig.pts_empty]; exact empty_subset _
    exact le_antisymm (hrep u hsub) (hatt u hsub)
  · rw [h u x, h u y]
  · rw [h u y, h u x]

/-- When $u \notin \mathbf{x}$, `condIntensityOfJanossy f u x = f (x.insertPt u) / f x`. -/
theorem condIntensityOfJanossy_of_notMem {S : Type*} [Bornology S] (f : PointConfig S → ℝ)
    {u : S} {x : PointConfig S} (hu : u ∉ x.pts) :
    condIntensityOfJanossy f u x = f (x.insertPt u) / f x := by
  rw [condIntensityOfJanossy_def, PointConfig.erasePt_of_notMem hu]

/-- When $u \in \mathbf{x}$, `condIntensityOfJanossy f u x = f x / f (x.erasePt u)`. -/
theorem condIntensityOfJanossy_of_mem {S : Type*} [Bornology S] (f : PointConfig S → ℝ)
    {u : S} {x : PointConfig S} (hu : u ∈ x.pts) :
    condIntensityOfJanossy f u x = f x / f (x.erasePt u) := by
  rw [condIntensityOfJanossy_def, PointConfig.insertPt_erasePt_of_mem hu]

/-- Factorization $\lambda_\theta(u \mid \mathbf{x}) =
\widetilde{\rho}_\theta(u) \mathrm{e}^{\Phi_2(u, \mathbf{x}; \theta)}$. -/
theorem gibbsCondIntensity_eq_mul_exp {Θ S : Type*} [Bornology S] (Φ₁ : S → Θ → ℝ)
    (Φ₂ : S → PointConfig S → Θ → ℝ) (θ : Θ) (u : S) (x : PointConfig S) :
    gibbsCondIntensity Φ₁ Φ₂ θ u x = gibbsBaseRate Φ₁ θ u * Real.exp (Φ₂ u x θ) := by
  rw [gibbsCondIntensity_def, gibbsBaseRate_def, Real.exp_add]

/-- Intensity function $\rho_X(u) = \widetilde{\rho}_{\theta_0}(u)
\mathbb{E}[\mathrm{e}^{\Phi_2(u, X; \theta_0)}]$ of a Gibbs point process. -/
theorem intensityFun_gibbsCondIntensity {Ω Θ S : Type*} [MeasurableSpace Ω] [Bornology S]
    (P : Measure Ω) (X : Ω → PointConfig S) (Φ₁ : S → Θ → ℝ)
    (Φ₂ : S → PointConfig S → Θ → ℝ) (θ₀ : Θ) (u : S) :
    intensityFun P X (gibbsCondIntensity Φ₁ Φ₂ θ₀) u =
      gibbsBaseRate Φ₁ θ₀ u * ∫ ω, Real.exp (Φ₂ u (X ω) θ₀) ∂P := by
  rw [intensityFun_def]
  simp_rw [gibbsCondIntensity_eq_mul_exp]
  exact integral_const_mul (gibbsBaseRate Φ₁ θ₀ u) _

end DistributionalTheorems

/-! ### 2. Thinning identities and cross-validation splitting properties -/

section ThinningAndCVTheorems

variable {S : Type*} [Bornology S]

/-- Superposition of $\mathbf{x}^T$ and $\mathbf{x}^V$ recovers $\mathbf{x}$. -/
@[simp, grind =]
theorem thinTraining_union_thinValidation (m : S → Bool) (x : PointConfig S) :
    (thinTraining m x).union (thinValidation m x) = x := by
  ext u
  simp only [PointConfig.pts_union, pts_thinTraining, pts_thinValidation, mem_union, mem_inter_iff,
    mem_ofPred_eq]
  cases m u <;> simp

/-- Superposition of $\mathbf{x}^V$ and $\mathbf{x}^T$ recovers $\mathbf{x}$. -/
@[simp, grind =]
theorem thinValidation_union_thinTraining (m : S → Bool) (x : PointConfig S) :
    (thinValidation m x).union (thinTraining m x) = x := by
  rw [PointConfig.union_comm, thinTraining_union_thinValidation]

/-- The training set $\mathbf{x}^T$ and validation set $\mathbf{x}^V$ are disjoint. -/
theorem disjoint_thinTraining_thinValidation (m : S → Bool) (x : PointConfig S) :
    Disjoint (thinTraining m x).pts (thinValidation m x).pts := by
  rw [Set.disjoint_left]
  simp only [pts_thinTraining, pts_thinValidation, mem_inter_iff, mem_ofPred_eq]
  rintro u ⟨_, h0⟩ ⟨_, h1⟩
  exact Bool.false_ne_true (h0.symm.trans h1)

/-- The training configuration $\mathbf{x}^T$ equals $\mathbf{x} \setminus \mathbf{x}^V$. -/
theorem thinTraining_eq_eraseSet_thinValidation (m : S → Bool) (x : PointConfig S) :
    thinTraining m x = x.eraseSet (thinValidation m x).pts := by
  ext u
  simp only [pts_thinTraining, PointConfig.pts_eraseSet, pts_thinValidation, mem_inter_iff,
    mem_ofPred_eq, Set.mem_sdiff]
  cases m u <;> simp

/-- The validation configuration $\mathbf{x}^V$ equals $\mathbf{x} \setminus \mathbf{x}^T$. -/
theorem thinValidation_eq_eraseSet_thinTraining (m : S → Bool) (x : PointConfig S) :
    thinValidation m x = x.eraseSet (thinTraining m x).pts := by
  ext u
  simp only [pts_thinValidation, PointConfig.pts_eraseSet, pts_thinTraining, mem_inter_iff,
    mem_ofPred_eq, Set.mem_sdiff]
  cases m u <;> simp

/-- Deleting $u \in \mathbf{x}^V$ from $\mathbf{x}^T$ leaves $\mathbf{x}^T$ unchanged. -/
theorem erasePt_thinTraining_of_mem_thinValidation {m : S → Bool} {x : PointConfig S} {u : S}
    (hu : u ∈ (thinValidation m x).pts) :
    (thinTraining m x).erasePt u = thinTraining m x :=
  PointConfig.erasePt_of_notMem fun hT ↦ (disjoint_thinTraining_thinValidation m x).le_bot ⟨hT, hu⟩

/-- Any measurable function of `X_T` is strongly measurable with respect to `trainSigma X_T`. -/
theorem stronglyMeasurable_trainSigma_comp {Ω : Type*} [MeasurableSpace S]
    (X_T : Ω → PointConfig S) {g : PointConfig S → ℝ} (hg : Measurable g) :
    StronglyMeasurable[trainSigma X_T] (fun ω ↦ g (X_T ω)) := by
  rw [trainSigma_def]
  exact (hg.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable

/-- Equivalence between the unmarked and marked conditional expectation forms of the thinned
Papangelou conditional intensity when
$\breve{\lambda}((u, 1) \mid \breve{X}) = p(u) \lambda_X(u \mid X)$ and $p(u) \ne 0$. -/
theorem thinnedTrainCondIntensity_eq_marked {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (lam : S → PointConfig S → ℝ) (p : S → ℝ)
    (X X_T : Ω → PointConfig S) {u : S} (hpu : p u ≠ 0) (ω : Ω) :
    (1 - p u) * P[fun ω' ↦ (p u * lam u (X ω')) / p u | trainSigma X_T] ω =
      thinnedTrainCondIntensity P lam p X X_T u ω := by
  rw [thinnedTrainCondIntensity_def]
  have hfun : (fun ω' ↦ (p u * lam u (X ω')) / p u) = fun ω' ↦ lam u (X ω') := by
    ext ω'; exact mul_div_cancel_left₀ (lam u (X ω')) hpu
  rw [hfun]

/-- By the law of total expectation,
$\mathbb{E}[\lambda_{X^T}(u \mid X^T)] = (1 - p(u)) \rho_X(u)$ (repairing the factor $p(u)$
printed in `main.tex:364`). -/
theorem integral_thinnedTrainCondIntensity {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (lam : S → PointConfig S → ℝ) (p : S → ℝ)
    (X : Ω → PointConfig S) {X_T : Ω → PointConfig S} (hXT : Measurable X_T) (u : S) :
    ∫ ω, thinnedTrainCondIntensity P lam p X X_T u ω ∂P =
      (1 - p u) * intensityFun P X lam u := by
  simp_rw [thinnedTrainCondIntensity_def]
  rw [integral_const_mul, integral_condExp (trainSigma_le hXT), intensityFun_def]

/-- `cvSplitOfThinning x z` is always a cross-validation splitting of `x`. -/
theorem isCVSplit_cvSplitOfThinning (x z : PointConfig S) :
    IsCVSplit x (cvSplitOfThinning x z) := by
  rw [isCVSplit_iff]
  refine ⟨by rw [cvSplitOfThinning_def, PointConfig.pts_window]; exact inter_subset_right, ?_⟩
  ext u
  simp only [cvSplitOfThinning_def, PointConfig.pts_eraseSet, PointConfig.pts_window, Set.mem_sdiff,
    mem_inter_iff]
  tauto

/-- `cvSplitOfMarking m x` is a cross-validation splitting of `x`. -/
theorem isCVSplit_cvSplitOfMarking (m : S → Bool) (x : PointConfig S) :
    IsCVSplit x (cvSplitOfMarking m x) := by
  rw [isCVSplit_iff, cvSplitOfMarking_def]
  exact ⟨by rw [pts_thinValidation]; exact inter_subset_left,
    thinTraining_eq_eraseSet_thinValidation m x⟩

/-- In any cross-validation splitting of `x`, `s.train.union s.val = x`. -/
theorem IsCVSplit.train_union_val {x : PointConfig S} {s : CVSplit S}
    (hs : IsCVSplit x s) : s.train.union s.val = x := by
  rw [isCVSplit_iff] at hs
  apply PointConfig.ext
  rw [hs.2, PointConfig.pts_union, PointConfig.pts_eraseSet]
  exact sdiff_union_of_subset hs.1

/-- In any cross-validation splitting of `x`, `s.val.union s.train = x`. -/
theorem IsCVSplit.val_union_train {x : PointConfig S} {s : CVSplit S}
    (hs : IsCVSplit x s) : s.val.union s.train = x := by
  rw [PointConfig.union_comm, hs.train_union_val]

/-- In any cross-validation splitting of `x`, training and validation sets are disjoint. -/
theorem IsCVSplit.disjoint_train_val {x : PointConfig S} {s : CVSplit S}
    (hs : IsCVSplit x s) : Disjoint s.train.pts s.val.pts := by
  rw [isCVSplit_iff] at hs
  rw [hs.2, PointConfig.pts_eraseSet]
  exact disjoint_sdiff_self_left

/-- Deleting a validation point $u \in \mathbf{x}^V$ from $\mathbf{x}^T$ leaves $\mathbf{x}^T$
unchanged. -/
theorem IsCVSplit.train_erasePt_of_mem_val {x : PointConfig S} {s : CVSplit S}
    (hs : IsCVSplit x s) {u : S} (hu : u ∈ s.val.pts) : s.train.erasePt u = s.train :=
  PointConfig.erasePt_of_notMem fun hT ↦ hs.disjoint_train_val.le_bot ⟨hT, hu⟩

/-- `blockCVSplit Si x` is a cross-validation splitting of `x`. -/
theorem isCVSplit_blockCVSplit (Si : Set S) (x : PointConfig S) :
    IsCVSplit x (blockCVSplit Si x) := by
  rw [isCVSplit_iff]
  refine ⟨by rw [val_blockCVSplit, PointConfig.pts_window]; exact inter_subset_left, ?_⟩
  ext u
  simp only [train_blockCVSplit, val_blockCVSplit, PointConfig.pts_window,
    PointConfig.pts_eraseSet, mem_inter_iff, mem_compl_iff, Set.mem_sdiff]
  tauto

/-- Each fold `i` of `genMultinomialCVSplit m x` is a cross-validation splitting of `x`. -/
theorem isCVSplit_genMultinomialCVSplit {k : ℕ} (m : S → Fin k) (x : PointConfig S)
    (i : Fin k) :
    IsCVSplit x (genMultinomialCVSplit m x i) := by
  rw [isCVSplit_iff]
  refine ⟨by rw [genMultinomialCVSplit_def, PointConfig.pts_window]; exact inter_subset_left, ?_⟩
  ext u
  simp only [genMultinomialCVSplit_def, PointConfig.pts_window, PointConfig.pts_eraseSet,
    mem_inter_iff, mem_ofPred_eq, Set.mem_sdiff]
  tauto

/-- Distinct validation folds of `genMultinomialCVSplit` are pairwise disjoint. -/
theorem disjoint_val_genMultinomialCVSplit {k : ℕ} (m : S → Fin k) (x : PointConfig S)
    {i j : Fin k} (hij : i ≠ j) :
    Disjoint (genMultinomialCVSplit m x i).val.pts (genMultinomialCVSplit m x j).val.pts := by
  rw [Set.disjoint_left]
  simp only [genMultinomialCVSplit_def, PointConfig.pts_window, mem_inter_iff, mem_ofPred_eq]
  rintro u ⟨_, hi⟩ ⟨_, hj⟩
  exact hij (hi.symm.trans hj)

/-- The union of all $k$ validation folds of `genMultinomialCVSplit m x` recovers `x.pts`. -/
theorem iUnion_val_genMultinomialCVSplit {k : ℕ} (m : S → Fin k) (x : PointConfig S) :
    (⋃ i : Fin k, (genMultinomialCVSplit m x i).val.pts) = x.pts := by
  ext u
  simp only [genMultinomialCVSplit_def, PointConfig.pts_window, mem_iUnion, mem_inter_iff,
    mem_ofPred_eq]
  exact ⟨fun ⟨_, hu, _⟩ ↦ hu, fun hu ↦ ⟨m u, hu, rfl⟩⟩

omit [Bornology S] in
/-- Uniform multinomial $k$-fold cross-validation ($p_i(u) = 1/k$ for $k \ge 1$) is a special case
of generalized multinomial cross-validation. -/
theorem isGenMultinomialRetention_uniform [MeasurableSpace S] {k : ℕ} (hk : 0 < k) :
    IsGenMultinomialRetention (S := S) k (fun _ _ ↦ 1 / (k : ℝ)) := by
  rw [isGenMultinomialRetention_iff]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  refine ⟨fun _ ↦ measurable_const, fun _ _ ↦ ⟨by positivity, ?_⟩, fun _ ↦ ?_⟩
  · rw [div_le_iff₀ hk_pos, one_mul]; exact Nat.one_le_cast.mpr hk
  · simp [Finset.sum_const, div_eq_inv_mul, hk_pos.ne']

omit [Bornology S] in
/-- Block cross-validation for a measurable partition $\{S_i\}_{i \in \mathrm{Fin}\ k}$ of $S$
($p_i(u) = \mathbf{1}_{S_i}(u)$) is a special case of generalized multinomial cross-validation. -/
theorem isGenMultinomialRetention_blockPartition [MeasurableSpace S] {k : ℕ}
    {Si : Fin k → Set S} (hMeas : ∀ i, MeasurableSet (Si i))
    (hDisj : Pairwise (Disjoint on Si)) (hUnion : (⋃ i : Fin k, Si i) = univ) :
    IsGenMultinomialRetention k (fun i u ↦ (Si i).indicator (fun _ ↦ (1 : ℝ)) u) := by
  rw [isGenMultinomialRetention_iff]
  refine ⟨fun i ↦ measurable_const.indicator (hMeas i), fun i u ↦ ?_, fun u ↦ ?_⟩
  · by_cases hu : u ∈ Si i <;> simp [hu]
  · have hu_mem : u ∈ ⋃ i : Fin k, Si i := by rw [hUnion]; trivial
    rcases mem_iUnion.mp hu_mem with ⟨i₀, hi₀⟩
    rw [Finset.sum_eq_single i₀]
    · simp [hi₀]
    · intro j _ hji
      have hnot : u ∉ Si j := fun hj ↦ (hDisj hji).le_bot ⟨hj, hi₀⟩
      simp [hnot]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i₀))

end ThinningAndCVTheorems

/-! ### 3. Estimation MSE, innovations, test functions, and PPL loss bounds -/

section EstimationTheorems

/-- **Bias–variance decomposition of mean square error**:
$\mathrm{MSE}(\widehat{\theta}(X)) = \mathrm{Var}(\widehat{\theta}(X)) +
\mathrm{Bias}(\widehat{\theta}(X))^2$. -/
theorem estimatorMSE_eq_variance_add_bias_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {θHat : Ω → ℝ} (hθ : MemLp θHat 2 P) (θ₀ : ℝ) :
    estimatorMSE P θHat θ₀ = Var[θHat; P] + estimatorBias P θHat θ₀ ^ 2 := by
  let μθ : ℝ := ∫ ω, θHat ω ∂P
  have hint : Integrable θHat P := hθ.integrable one_le_two
  have hsub : MemLp (fun ω ↦ θHat ω - μθ) 2 P := hθ.sub (memLp_const μθ)
  have hsq_sub : Integrable (fun ω ↦ (θHat ω - μθ) ^ 2) P := hsub.integrable_sq
  have hlin : Integrable (fun ω ↦ 2 * (μθ - θ₀) * (θHat ω - μθ)) P :=
    (hint.sub (integrable_const μθ)).const_mul (2 * (μθ - θ₀))
  have hsq_lin : Integrable (fun ω ↦ (θHat ω - μθ) ^ 2 + 2 * (μθ - θ₀) * (θHat ω - μθ)) P :=
    hsq_sub.add hlin
  have hconst : Integrable (fun _ : Ω ↦ (μθ - θ₀) ^ 2) P := integrable_const _
  have hexpand : (fun ω ↦ (θHat ω - θ₀) ^ 2) =
      fun ω ↦ ((θHat ω - μθ) ^ 2 + 2 * (μθ - θ₀) * (θHat ω - μθ)) + (μθ - θ₀) ^ 2 := by
    ext ω; ring
  have hmean_zero : ∫ ω, (θHat ω - μθ) ∂P = 0 := by
    rw [integral_sub hint (integrable_const μθ), integral_const]; simp [μθ]
  rw [estimatorMSE_def, estimatorBias_def, hexpand,
    integral_add hsq_lin hconst, integral_add hsq_sub hlin,
    integral_const_mul, hmean_zero, mul_zero, add_zero, integral_const]
  rw [variance_eq_integral hθ.aemeasurable]
  simp [μθ]

variable {S : Type*} [Bornology S] [MeasurableSpace S]

/-- When $\mathbf{z}$ and $\mathbf{y}$ are disjoint, $\mathbf{y} \setminus \{x\} = \mathbf{y}$ for
all $x \in \mathbf{z}$, so `predictionError` evaluates $h(x; \mathbf{y})$ directly. -/
theorem predictionError_of_disjoint (μ : Measure S) (ξ h : S → PointConfig S → ℝ) (A : Set S)
    {z y : PointConfig S} (hd : Disjoint z.pts y.pts) :
    predictionError μ ξ h A z y =
      configWindowSum A z (fun x ↦ h x y) - ∫ u in A, h u y * ξ u y ∂μ := by
  rw [predictionError_def]
  congr 1
  refine configWindowSum_congr fun x hx ↦ ?_
  have hx_not : x ∉ y.pts := fun hy ↦ hd.le_bot ⟨hx.1, hy⟩
  rw [PointConfig.erasePt_of_notMem hx_not]

/-- Finite-additivity of $A \mapsto \mathcal{I}_\xi^h(A; \mathbf{z}, \mathbf{y})$ across disjoint
bounded windows $A_1, A_2 \subseteq S$ with $A_2$ measurable. -/
theorem predictionError_union_disjoint (μ : Measure S) (ξ h : S → PointConfig S → ℝ)
    {A₁ A₂ : Set S} (hA₁b : IsBounded A₁) (hA₂b : IsBounded A₂)
    (hA₂m : MeasurableSet A₂) (hd : Disjoint A₁ A₂)
    (z y : PointConfig S)
    (hint₁ : IntegrableOn (fun u ↦ h u y * ξ u y) A₁ μ)
    (hint₂ : IntegrableOn (fun u ↦ h u y * ξ u y) A₂ μ) :
    predictionError μ ξ h (A₁ ∪ A₂) z y =
      predictionError μ ξ h A₁ z y + predictionError μ ξ h A₂ z y := by
  classical
  rw [predictionError_def, predictionError_def, predictionError_def,
    setIntegral_union hd hA₂m hint₁ hint₂,
    configWindowSum_eq_sum_windowFinset (hA₁b.union hA₂b),
    configWindowSum_eq_sum_windowFinset hA₁b,
    configWindowSum_eq_sum_windowFinset hA₂b]
  have hfin : z.windowFinset (hA₁b.union hA₂b) =
      z.windowFinset hA₁b ∪ z.windowFinset hA₂b := by
    ext x
    simp only [PointConfig.mem_windowFinset, Finset.mem_union, mem_union, and_or_left]
  have hdisj : Disjoint (z.windowFinset hA₁b) (z.windowFinset hA₂b) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hd.le_bot ⟨((PointConfig.mem_windowFinset z hA₁b).mp hx₁).2,
      ((PointConfig.mem_windowFinset z hA₂b).mp hx₂).2⟩
  rw [hfin, Finset.sum_union hdisj]
  ring

/-- Under `IsPapangelouGNZ P μ X lam`, the innovation $\mathcal{I}_{\lambda}^{h}(A; X, X)$ has
expectation $0$. -/
theorem integral_innovationError_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure S} {X : Ω → PointConfig S} {lam : S → PointConfig S → ℝ}
    (hGNZ : IsPapangelouGNZ P μ X lam) {A : Set S} (hAb : IsBounded A)
    (hAm : MeasurableSet A) (h : S → PointConfig S → ℝ)
    (hMeas : Measurable (Function.uncurry h))
    (hSumInt : Integrable (fun ω ↦ configWindowSum A (X ω) (fun u ↦ h u ((X ω).erasePt u))) P)
    (hSumAbsInt :
      Integrable (fun ω ↦ configWindowSum A (X ω) (fun u ↦ |h u ((X ω).erasePt u)|)) P)
    (hIntInt : Integrable (fun ω ↦ ∫ u in A, h u (X ω) * lam u (X ω) ∂μ) P)
    (hIntAbsInt : Integrable (fun ω ↦ ∫ u in A, |h u (X ω) * lam u (X ω)| ∂μ) P) :
    ∫ ω, innovationError μ lam h A (X ω) ∂P = 0 := by
  rw [isPapangelouGNZ_iff] at hGNZ
  simp_rw [innovationError_def, predictionError_def]
  rw [integral_sub hSumInt hIntInt,
    hGNZ hAb hAm hMeas hSumInt hSumAbsInt hIntInt hIntAbsInt, sub_self]

/-- When $\lambda_\theta(u \mid \mathbf{x}) \ne 0$ on $A$, the Takacs–Fiksel innovation with
`normGradTestFun lam dlam` simplifies the compensator integral to
$\int_A \partial_\theta \lambda_\theta(u \mid \mathbf{x}) \, \mathrm{d}\mu(u)$, matching the
score of `logPseudolikelihood`. -/
theorem innovationError_normGradTestFun_eq (μ : Measure S) (lam dlam : S → PointConfig S → ℝ)
    {A : Set S} (hA : MeasurableSet A) (x : PointConfig S)
    (hne : ∀ u ∈ A, lam u x ≠ 0) :
    innovationError μ lam (normGradTestFun lam dlam) A x =
      configWindowSum A x (fun u ↦ dlam u (x.erasePt u) / lam u (x.erasePt u)) -
        ∫ u in A, dlam u x ∂μ := by
  rw [innovationError_def, predictionError_def]
  simp_rw [normGradTestFun_def]
  rw [setIntegral_congr_fun hA fun u hu ↦ div_mul_cancel₀ _ (hne u hu)]

/-- **Stoyan–Grabarnik compensator identity**: on a finite-measure set $A$ ($\mu(A) \ne \infty$),
whenever $\xi(u; \mathbf{y}) \ne 0$ for $\mu$-a.e. $u \in A$, $h(u; \mathbf{y}) \xi(u; \mathbf{y})$
is Bochner-integrable on $A$ and $\int_A h(u; \mathbf{y}) \xi(u; \mathbf{y}) \, \mathrm{d}\mu(u) =
\mu.\mathrm{real}(A)$ for $h = 1 / \xi$. -/
theorem setIntegral_stoyanGrabarnikTestFun_mul_eq_measureReal (μ : Measure S)
    (ξ : S → PointConfig S → ℝ) {A : Set S} (hAfin : μ A ≠ ⊤) (y : PointConfig S)
    (hne : ∀ᵐ u ∂μ.restrict A, ξ u y ≠ 0) :
    IntegrableOn (fun u ↦ stoyanGrabarnikTestFun ξ u y * ξ u y) A μ ∧
      ∫ u in A, stoyanGrabarnikTestFun ξ u y * ξ u y ∂μ = μ.real A := by
  have hae : (fun u ↦ stoyanGrabarnikTestFun ξ u y * ξ u y) =ᵐ[μ.restrict A] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hne] with u hu
    rw [stoyanGrabarnikTestFun_def, one_div_mul_cancel hu]
  refine ⟨(integrableOn_const hAfin).congr_fun_ae hae.symm, ?_⟩
  rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one]

/-- Prediction error under the Stoyan–Grabarnik test function on a bounded finite-measure window
$A$ when $\xi(\cdot; \mathbf{y}) \ne 0$ $\mu$-a.e. on $A$:
$\mathcal{I}_\xi^{1/\xi}(A; \mathbf{z}, \mathbf{y}) =
\sum_{x \in \mathbf{z} \cap A} (1 / \xi(x; \mathbf{y} \setminus \{x\})) - |A|$. -/
theorem predictionError_stoyanGrabarnikTestFun (μ : Measure S) (ξ : S → PointConfig S → ℝ)
    {A : Set S} (hAb : IsBounded A) (hAfin : μ A ≠ ⊤) (z y : PointConfig S)
    (hne : ∀ᵐ u ∂μ.restrict A, ξ u y ≠ 0) :
    IntegrableOn (fun u ↦ stoyanGrabarnikTestFun ξ u y * ξ u y) A μ ∧
      predictionError μ ξ (stoyanGrabarnikTestFun ξ) A z y =
        (∑ x ∈ z.windowFinset hAb, 1 / ξ x (y.erasePt x)) - μ.real A := by
  obtain ⟨hint, heq⟩ := setIntegral_stoyanGrabarnikTestFun_mul_eq_measureReal μ ξ hAfin y hne
  refine ⟨hint, ?_⟩
  rw [predictionError_def, heq, configWindowSum_eq_sum_windowFinset hAb]
  simp_rw [stoyanGrabarnikTestFun_def]

/-- By the triangle inequality on $\mathcal{T}_k$,
$\mathcal{L}_3(\theta) \le \mathcal{L}_1(\theta)^2$. -/
theorem pplLoss3_le_pplLoss1_sq (μ : Measure S) {k : ℕ} (T : Finset (Fin k))
    (splits : Fin k → CVSplit S) (ξ h : S → PointConfig S → ℝ) (A : Set S) :
    pplLoss3 μ T splits ξ h A ≤ (pplLoss1 μ T splits ξ h A) ^ 2 := by
  rw [pplLoss3_def, pplLoss1_def, mul_pow, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hle : |∑ i ∈ T, predictionError μ ξ h A (splits i).val (splits i).train| ≤
      ∑ i ∈ T, |predictionError μ ξ h A (splits i).val (splits i).train| :=
    Finset.abs_sum_le_sum_abs _ _
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2

/-- By the Cauchy–Schwarz inequality, $\mathcal{L}_3(\theta) \le \mathcal{L}_2(\theta)$ for every
index set $\mathcal{T}_k$. -/
theorem pplLoss3_le_pplLoss2 (μ : Measure S) {k : ℕ} (T : Finset (Fin k))
    (splits : Fin k → CVSplit S) (ξ h : S → PointConfig S → ℝ) (A : Set S) :
    pplLoss3 μ T splits ξ h A ≤ pplLoss2 μ T splits ξ h A := by
  by_cases hT : T = ∅
  · subst hT; simp [pplLoss3_def, pplLoss2_def]
  · have hcard : (0 : ℝ) < (T.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT))
    rw [pplLoss3_def, pplLoss2_def, mul_pow, sq ((T.card : ℝ)⁻¹), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hcard.le)
    rw [inv_mul_le_iff₀ hcard]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ ↦ (1 : ℝ))
      (fun i ↦ predictionError μ ξ h A (splits i).val (splits i).train)
    simpa [Finset.sum_const] using hcs

end EstimationTheorems

end Papers.arxiv_2405_19523
