module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Zhong, Per Johansson, Junni L. Zhang,
   "A Two-stage Inference Procedure for Sample Local Average Treatment Effects in Randomized
   Experiments", arXiv:2409.13300 (v1), https://arxiv.org/abs/2409.13300. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_13300.Defs
public import Papers.arxiv_2409_13300.RegInference
public import Papers.arxiv_2409_13300.RegProcedures

import Papers.arxiv_2409_13300.FiellerEfficiency
import Papers.arxiv_2409_13300.Lemmas
import Papers.arxiv_2409_13300.RegAsymptotics
import Papers.arxiv_2409_13300.RegLeverage
import Papers.arxiv_2409_13300.RemInference
import Papers.arxiv_2409_13300.RemMoments
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Regression-Adjusted Wald CIs, FAR Sets, and Two-Stage Procedures (Section 6)

Formalizes Theorem 8, Section 6.2 FAR confidence sets, and Theorem 9 of Zhong,
Johansson, and Zhang (`arXiv:2409.13300v1`) under standard Lean axioms for all HC weights `m : ℕ`
(`m = 0` EHW, `1` HC2, `2` HC3) under both ReM and CRE:
* Theorem 8: `regWaldCI_asymptotic_conservative` and
  `cre_regWaldCI_asymptotic_conservative`.
* Section 6.2 FAR set: `regFarSet_asymptotic_conservative` and
  `cre_regFarSet_asymptotic_conservative` without `Condition1`, plus `tauHatWaldReg_mem_regFarSet`.
* Theorem 9: Part (i) `regTwoStageSet_asymptotic_conservative` and
  `cre_regTwoStageSet_asymptotic_conservative` without `Condition1`, and Part (ii)
  `regTwoStageSet_eq_regFarSet_of_not_reject`, `regTwoStageSet_eq_regWaldCI_of_reject`,
  `ediam_regTwoStageSet_le_ediam_regFarSet`, and `ediam_regTwoStageSet_lt_ediam_regFarSet_iff`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2409_13300

/-! ### 2. Theorem 8: Conservative Regression-Adjusted Wald CI -/

section Theorem8RegWald

private lemma stdNormalUpperQuantile_pos_of_lt_half_regp {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    0 < stdNormalUpperQuantile α := by
  rw [stdNormalUpperQuantile_apply, ← stdNormalQuantile_one_half]
  exact strictMonoOn_stdNormalQuantile ⟨by norm_num, by norm_num⟩
    ⟨by linarith, by linarith⟩ (by linarith)

private def remProbMeasure {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ)
    (x : ι → EuclideanSpace ℝ (Fin K)) (a : ℝ) : Measure (ι → Bool) :=
  if creSubsetMeasure ι n₁ (remEvent n₁ x a) ≠ 0 then remMeasure n₁ x a
  else creSubsetMeasure ι n₁

private lemma isProbabilityMeasure_remProbMeasure {ι : Type*} [Fintype ι] {K : ℕ} {n₁ : ℕ}
    (hle : n₁ ≤ Fintype.card ι) (x : ι → EuclideanSpace ℝ (Fin K)) (a : ℝ) :
    IsProbabilityMeasure (remProbMeasure n₁ x a) := by
  dsimp only [remProbMeasure]
  split_ifs with hne
  · rw [remMeasure_def]; exact cond_isProbabilityMeasure hne
  · exact isProbabilityMeasure_creSubsetMeasure hle

private lemma remProbMeasure_eventually_eq {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hK : 0 < K) {a : ℝ}
    (ha : 0 < a) (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) :
    ∀ᶠ n in atTop, remProbMeasure (n₁ n) (x n) a = remMeasure (n₁ n) (x n) a := by
  obtain ⟨hpa, hpa_pos⟩ := tendsto_remEvent_of_cond3 hc3 hK ha hnN hle
  refine ((tendsto_order.1 hpa).1 0 hpa_pos).mono fun n hn ↦ ?_
  have hne : creSubsetMeasure (ι n) (n₁ n) (remEvent (n₁ n) (x n) a) ≠ 0 := fun h0 ↦ by
    rw [Measure.real, h0, ENNReal.toReal_zero] at hn; exact lt_irrefl 0 hn
  exact ite_eq_left hne

private lemma reg_liminf_coverage_of_vTilde {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀)
    (hres : NonDegenerateResidualVarA n₁ x Y₁ Y₀ W₁ W₀)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (μ ν : ∀ n, Measure (ι n → Bool)) [∀ n, IsProbabilityMeasure (ν n)]
    (hμ : ∀ᶠ n in atTop, ν n = μ n)
    (hclt : TendstoInDistribution (fun n Z ↦
        let τ := complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
        regEst Z (x n) (obsValue Z (adjPot (Y₁ n) (W₁ n) τ) (adjPot (Y₀ n) (W₀ n) τ)) /
          √(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
            popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
      atTop (id : ℝ → ℝ) ν (gaussianReal 0 1))
    (Vtilde : ∀ n, (ι n → Bool) → ℝ)
    (Good : ∀ n, (ι n → Bool) → Prop)
    (S : ∀ n, (ι n → Bool) → Set ℝ)
    (hV : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (μ n).real
      {Z | ε ≤ |(Fintype.card (ι n) : ℝ) * Vtilde n Z - cond3LimPopVarAReg hc3|})
      atTop (𝓝 0))
    (hGood : Tendsto (fun n ↦ (μ n).real {Z | ¬ Good n Z}) atTop (𝓝 0))
    (hmem : ∀ n Z, Good n Z →
      regEst Z (x n) (obsValue Z
          (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
          (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) ^ 2 ≤
        stdNormalUpperQuantile (α / 2) ^ 2 * Vtilde n Z →
      complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ∈ S n Z) :
    1 - α ≤ liminf (fun n ↦ (μ n).real
      {Z | complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ∈ S n Z}) atTop := by
  classical
  let L_res : ℝ := cond3LimPopResVarA hc3
  let L_reg : ℝ := cond3LimPopVarAReg hc3
  obtain ⟨hres_lim, hres_pos⟩ := tendsto_card_mul_popResVarA_of_cond3 hc3 hres hnN hle
  change Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ) *
      (popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
        popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) atTop (𝓝 L_res) at hres_lim
  change 0 < L_res at hres_pos
  have hres_le_reg : L_res ≤ L_reg := cond3LimPopResVarA_le_cond3LimPopVarAReg hc3
  have hreg_pos : 0 < L_reg := hres_pos.trans_le hres_le_reg
  let U : ∀ n, (ι n → Bool) → ℝ := fun n Z ↦
    let τ := complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
    regEst Z (x n) (obsValue Z (adjPot (Y₁ n) (W₁ n) τ) (adjPot (Y₀ n) (W₀ n) τ)) /
      √(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
        popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
  have hsup : Tendsto (fun n ↦ sSup (Set.range fun y : ℝ ↦
      |(ν n).real {Z | U n Z ≤ y} - cdf (gaussianReal 0 1) y|)) atTop (𝓝 0) :=
    (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub one_ne_zero
      (fun _ ↦ (measurable_of_countable _).aemeasurable)
      (HasLaw.id (μ := gaussianReal 0 1))).mp hclt
  have hcdf_lim : ∀ y : ℝ,
      Tendsto (fun n ↦ (ν n).real {Z | U n Z ≤ y}) atTop (𝓝 (cdf (gaussianReal 0 1) y)) := by
    intro y; rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsup
    rw [Real.norm_eq_abs]
    have hbdd : BddAbove (Set.range fun w : ℝ ↦
        |(ν n).real {Z | U n Z ≤ w} - cdf (gaussianReal 0 1) w|) := by
      refine (bddAbove_range_abs_measureReal_le_sub (ν n) (gaussianReal 0 1) (U n) id).mono ?_
      rintro _ ⟨w, rfl⟩; refine ⟨w, ?_⟩
      simp only [id_eq, cdf_eq_real]; rfl
    exact le_csSup hbdd ⟨y, rfl⟩
  let z := stdNormalUpperQuantile (α / 2)
  have hz_pos : 0 < z := stdNormalUpperQuantile_pos_of_lt_half_regp (by linarith) (by linarith)
  have hcov_all : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      1 - α - ε ≤ (μ n).real {Z | complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ∈ S n Z} := by
    intro ε hε
    have hcont_g : Continuous (fun η : ℝ ↦
        cdf (gaussianReal 0 1) (√(1 - η) * z) - cdf (gaussianReal 0 1) (-(√(1 - η) * z))) := by
      have hcont_cdf : Continuous (cdf (gaussianReal 0 1)) :=
        have : NullSingletonClass (gaussianReal 0 1) :=
          nullSingletonClass_gaussianReal one_ne_zero
        Measure.continuous_cdf_of_noAtoms _
      fun_prop
    have hlim_g : Tendsto (fun η : ℝ ↦
        cdf (gaussianReal 0 1) (√(1 - η) * z) - cdf (gaussianReal 0 1) (-(√(1 - η) * z)))
        (𝓝 0) (𝓝 (1 - α)) := by
      have hval : cdf (gaussianReal 0 1) (√(1 - 0) * z) -
          cdf (gaussianReal 0 1) (-(√(1 - 0) * z)) = 1 - α := by
        rw [sub_zero, Real.sqrt_one, one_mul, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
        dsimp only [z]
        rw [cdf_gaussianReal_stdNormalUpperQuantile (by linarith) (by linarith)]
        ring
      simpa only [hval] using (hcont_g.continuousAt (x := 0)).tendsto
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhds_nhds.mp hlim_g (ε / 2) (half_pos hε)
    let η : ℝ := min (1 / 2) (δ / 2)
    have hη_pos : 0 < η := lt_min (by norm_num) (half_pos hδ)
    have hη_lt1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hη_dist : dist η 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    have hcdf_ge : 1 - α - ε / 2 <
        cdf (gaussianReal 0 1) (√(1 - η) * z) - cdf (gaussianReal 0 1) (-(√(1 - η) * z)) := by
      have h1 := (abs_lt.mp (Real.dist_eq _ _ ▸ hδ_lt hη_dist)).1; linarith
    let c : ℝ := √(1 - η) * z
    have hc_pos : 0 < c := mul_pos (Real.sqrt_pos.mpr (sub_pos.mpr hη_lt1)) hz_pos
    have hIoc_lim : Tendsto (fun n ↦ (ν n).real {Z | -c < U n Z ∧ U n Z ≤ c}) atTop
        (𝓝 (cdf (gaussianReal 0 1) c - cdf (gaussianReal 0 1) (-c))) := by
      have hdiff_eq : ∀ n, (ν n).real {Z | -c < U n Z ∧ U n Z ≤ c} =
          (ν n).real {Z | U n Z ≤ c} - (ν n).real {Z | U n Z ≤ -c} := fun n ↦ by
        rw [show {Z | -c < U n Z ∧ U n Z ≤ c} = {Z | U n Z ≤ c} \ {Z | U n Z ≤ -c} by
          ext Z; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_le]; exact and_comm]
        exact measureReal_sdiff
          (fun Z hZ ↦ show U n Z ≤ c by simp only [Set.mem_ofPred_eq] at hZ; linarith)
          MeasurableSet.of_discrete
      simp_rw [hdiff_eq]
      exact (hcdf_lim c).sub (hcdf_lim (-c))
    have hV_ev : ∀ᶠ n in atTop, (ν n).real
        {Z | (η / 2) * L_reg ≤ |(Fintype.card (ι n) : ℝ) * Vtilde n Z - cond3LimPopVarAReg hc3|} <
          ε / 4 :=
      (((tendsto_order.1 (hV ((η / 2) * L_reg) (by positivity))).2
        (ε / 4) (by positivity)).and hμ).mono fun _ ⟨h, hμn⟩ ↦ by rwa [hμn]
    have hG_ev : ∀ᶠ n in atTop, (ν n).real {Z | ¬ Good n Z} < ε / 4 :=
      (((tendsto_order.1 hGood).2 (ε / 4) (by positivity)).and hμ).mono fun _ ⟨h, hμn⟩ ↦ by
        rwa [hμn]
    have hres_ev : ∀ᶠ n in atTop,
        (Fintype.card (ι n) : ℝ) * (popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
          popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) ≤ (1 + η / 2) * L_res :=
      ((tendsto_order.1 hres_lim).2 ((1 + η / 2) * L_res)
        (by nlinarith [hη_pos, hres_pos])).mono fun _ h ↦ h.le
    have hres_pos_ev : ∀ᶠ n in atTop,
        0 < popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
          popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) :=
      ((tendsto_order.1 hres_lim).1 0 hres_pos).and (hnN.eventually (eventually_ge_atTop 1))
        |>.mono fun n ⟨h1, _⟩ ↦ pos_of_mul_pos_right h1 (Nat.cast_nonneg _)
    filter_upwards [hμ, hnN.eventually (eventually_ge_atTop 1), hres_pos_ev, hres_ev,
      (tendsto_order.1 hIoc_lim).1 (1 - α - ε / 2) hcdf_ge, hV_ev, hG_ev] with
      n hμn hNn hVres_pos hVres_le hIoc hVn hGn
    have hNr : (0 : ℝ) < Fintype.card (ι n) := Nat.cast_pos.mpr hNn
    have hsub : {Z | -c < U n Z ∧ U n Z ≤ c} ⊆
        {Z | complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ∈ S n Z} ∪
          {Z | (η / 2) * L_reg ≤ |(Fintype.card (ι n) : ℝ) * Vtilde n Z - L_reg|} ∪
          {Z | ¬ Good n Z} := by
      intro Z ⟨hlo, hhi⟩; by_contra hnot
      simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le, not_not] at hnot
      rcases hnot with ⟨⟨hnotS, hVlt⟩, hG⟩
      have hU_sq : U n Z ^ 2 ≤ c ^ 2 := by
        rw [sq_le_sq, abs_of_pos hc_pos, abs_le]; exact ⟨hlo.le, hhi⟩
      have hc_sq : c ^ 2 = (1 - η) * z ^ 2 := by
        dsimp only [c]; rw [mul_pow, Real.sq_sqrt (sub_pos.mpr hη_lt1).le]
      have hV_ge : (1 - η / 2) * L_reg ≤ (Fintype.card (ι n) : ℝ) * Vtilde n Z := by
        linarith [(abs_lt.mp hVlt).1]
      set regA := regEst Z (x n) (obsValue Z
        (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
        (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))))
      set vRes := popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
        popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
      have hUeq : regA ^ 2 = U n Z ^ 2 * vRes := by
        dsimp only [U, regA, vRes]; rw [div_pow, Real.sq_sqrt hVres_pos.le,
          div_mul_cancel₀ _ hVres_pos.ne']
      have hmul_le : (Fintype.card (ι n) : ℝ) * regA ^ 2 ≤
          (Fintype.card (ι n) : ℝ) * (z ^ 2 * Vtilde n Z) := by
        calc (Fintype.card (ι n) : ℝ) * regA ^ 2
            = U n Z ^ 2 * ((Fintype.card (ι n) : ℝ) * vRes) := by rw [hUeq]; ring
          _ ≤ ((1 - η) * z ^ 2) * ((1 + η / 2) * L_res) :=
              mul_le_mul (hU_sq.trans_eq hc_sq) hVres_le
                (mul_nonneg hNr.le hVres_pos.le) (by positivity)
          _ ≤ ((1 - η) * z ^ 2) * ((1 + η / 2) * L_reg) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hres_le_reg (by positivity)) (by positivity)
          _ = (1 - η / 2 - η ^ 2 / 2) * z ^ 2 * L_reg := by ring
          _ ≤ (1 - η / 2) * z ^ 2 * L_reg :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg z)) hreg_pos.le
          _ = z ^ 2 * ((1 - η / 2) * L_reg) := by ring
          _ ≤ z ^ 2 * ((Fintype.card (ι n) : ℝ) * Vtilde n Z) :=
              mul_le_mul_of_nonneg_left hV_ge (sq_nonneg z)
          _ = (Fintype.card (ι n) : ℝ) * (z ^ 2 * Vtilde n Z) := by ring
      exact hnotS (hmem n Z hG ((mul_le_mul_iff_right₀ hNr).mp hmul_le))
    have hm_le := (measureReal_mono (μ := ν n) hsub).trans
      ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
    rw [← hμn]; linarith
  refine le_of_forall_lt fun b hb ↦ ?_
  let b' : ℝ := (b + (1 - α)) / 2
  have hb' : b' < 1 - α := by dsimp only [b']; linarith
  have h_ev : ∀ᶠ n in atTop, b' ≤ (μ n).real
      {Z | complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ∈ S n Z} := by
    filter_upwards [hcov_all (1 - α - b') (sub_pos.mpr hb')] with n hn
    rwa [sub_sub_cancel] at hn
  have hlim : b' ≤ liminf (fun n ↦ (μ n).real
      {Z | complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ∈ S n Z}) atTop := by
    refine le_liminf_of_le ?_ h_ev
    refine ⟨1, fun _ hc ↦ ?_⟩
    obtain ⟨k, hk1, hk2⟩ := ((eventually_map.mp hc).and hμ).exists
    exact hk1.trans (hk2 ▸ measureReal_le_one)
  exact lt_of_lt_of_le (by dsimp only [b']; linarith) hlim

private lemma mem_regWaldCI_of_sq_le {ι : Type*} [Fintype ι] {K : ℕ} (m : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hW : regEst Z x (obsValue Z (wReal W₁) (wReal W₀)) ≠ 0)
    (hsq : regEst Z x (obsValue Z (adjPot Y₁ W₁ (complierLATE Y₁ Y₀ W₁ W₀))
        (adjPot Y₀ W₀ (complierLATE Y₁ Y₀ W₁ W₀))) ^ 2 ≤
      stdNormalUpperQuantile (α / 2) ^ 2 *
        regVarEst m Z x (obsValue Z (adjPot Y₁ W₁ (tauHatWaldReg Z x Y₁ Y₀ W₁ W₀))
          (adjPot Y₀ W₀ (tauHatWaldReg Z x Y₁ Y₀ W₁ W₀)))) :
    complierLATE Y₁ Y₀ W₁ W₀ ∈ regWaldCI m Z x Y₁ Y₀ W₁ W₀ α := by
  set τ := complierLATE Y₁ Y₀ W₁ W₀
  set τHat := tauHatWaldReg Z x Y₁ Y₀ W₁ W₀
  set Wobs := obsValue Z (wReal W₁) (wReal W₀)
  set vAHat := regVarEst m Z x (obsValue Z (adjPot Y₁ W₁ τHat) (adjPot Y₀ W₀ τHat))
  set z := stdNormalUpperQuantile (α / 2)
  have hz_pos : 0 < z := stdNormalUpperQuantile_pos_of_lt_half_regp (by linarith) (by linarith)
  have hv_nn : 0 ≤ vAHat := regVarEst_nonneg m Z x _
  have habs_W : 0 < |regEst Z x Wobs| := abs_pos.mpr hW
  have hmax_eq : max 0 (regVarEst m Z x (obsValue Z Y₁ Y₀) -
      2 * τHat * regCovEst m Z x (obsValue Z Y₁ Y₀) Wobs +
      τHat ^ 2 * regVarEst m Z x Wobs) = vAHat := by
    rw [← regVarEst_adjPot_eq, max_eq_right hv_nn]
  have habs_A : |regEst Z x (obsValue Z (adjPot Y₁ W₁ τ) (adjPot Y₀ W₀ τ))| ≤ z * √vAHat := by
    rw [← abs_of_nonneg (mul_nonneg hz_pos.le (Real.sqrt_nonneg _)), ← sq_le_sq,
      mul_pow, Real.sq_sqrt hv_nn]
    exact hsq
  have hdiff : τ - τHat =
      -(regEst Z x (obsValue Z (adjPot Y₁ W₁ τ) (adjPot Y₀ W₀ τ)) / regEst Z x Wobs) := by
    dsimp only [τHat, Wobs]
    rw [tauHatWaldReg_def, regEst_adjPot_eq, sub_div, mul_div_cancel_right₀ _ hW]
    ring
  have hrad : |τ - τHat| ≤ z * (√vAHat / |regEst Z x Wobs|) := by
    rw [hdiff, abs_neg, abs_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right habs_A habs_W.le
  rw [regWaldCI_def, mem_waldInterval]
  change τHat - z * (√(max 0 _) / |regEst Z x Wobs|) ≤ τ ∧
    τ ≤ τHat + z * (√(max 0 _) / |regEst Z x Wobs|)
  rw [hmax_eq]
  have ⟨h1, h2⟩ := abs_sub_le_iff.mp hrad
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_regEst_wReal_ne_zero {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)) (W₁ W₀ : ∀ n, ι n → Bool)
    (hc1 : Condition1 W₁ W₀) (μ : ∀ n, Measure (ι n → Bool)) [∀ n, IsFiniteMeasure (μ n)]
    (hW : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (μ n).real
      {Z | ε ≤ |regEst Z (x n) (obsValue Z (wReal (W₁ n)) (wReal (W₀ n))) -
        tauW (W₁ n) (W₀ n)|}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (μ n).real
      {Z | ¬ (regEst Z (x n) (obsValue Z (wReal (W₁ n)) (wReal (W₀ n))) ≠ 0)})
      atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hc1_ev⟩ := (Condition1_def W₁ W₀).mp hc1
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ (hW δ hδ)
  filter_upwards [hc1_ev] with n hδn
  refine measureReal_mono fun Z hZ ↦ ?_
  simp only [Set.mem_ofPred_eq, not_not] at hZ ⊢
  rw [hZ, zero_sub, abs_neg, abs_of_pos (hδ.trans_le hδn)]; exact hδn

/-- Theorem 8: asymptotic conservativeness of `regWaldCI` under ReM
for every `m : ℕ` (`m = 0` EHW, `1` HC2, `2` HC3). -/
theorem regWaldCI_asymptotic_conservative {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    (m : ℕ) {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hA : ∀ n, Assumption1 (W₁ n) (W₀ n)) (hc1 : Condition1 W₁ W₀)
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hres : NonDegenerateResidualVarA n₁ x Y₁ Y₀ W₁ W₀)
    (hcent : ∀ n, IsCenteredCovariates (x n)) (hK : 0 < K) {a : ℝ} (ha : 0 < a)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    1 - α ≤ liminf (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ∈
        regWaldCI m Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) α}) atTop := by
  have : ∀ n, IsProbabilityMeasure (remProbMeasure (n₁ n) (x n) a) := fun n ↦
    isProbabilityMeasure_remProbMeasure (hle n) (x n) a
  have : ∀ n, IsFiniteMeasure (remMeasure (n₁ n) (x n) a) := fun n ↦ by
    rw [remMeasure_def]; infer_instance
  have hμ := remProbMeasure_eventually_eq hc3 hK ha hnN hle
  obtain ⟨hpa, hpa_pos⟩ := tendsto_remEvent_of_cond3 hc3 hK ha hnN hle
  refine reg_liminf_coverage_of_vTilde hc3 hres hnN hle hα0 hα1
    (fun n ↦ remMeasure (n₁ n) (x n) a) (fun n ↦ remProbMeasure (n₁ n) (x n) a) hμ
    (tendstoInDistribution_remMeasure_regEstA hA hc3 hres hcent hK ha hnN hle _ hμ)
    (fun n Z ↦ regVarEst m Z (x n) (obsValue Z
      (adjPot (Y₁ n) (W₁ n) (tauHatWaldReg Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
      (adjPot (Y₀ n) (W₀ n) (tauHatWaldReg Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))))
    (fun n Z ↦ regEst Z (x n) (obsValue Z (wReal (W₁ n)) (wReal (W₀ n))) ≠ 0)
    (fun n Z ↦ regWaldCI m Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) α)
    (fun _ hε ↦ by
      simpa only [← regVarEst_adjPot_eq] using
        tendsto_remMeasure_card_mul_regVarEst_hat m hA hc1 hc3 hcent hK ha hnN hle hε)
    (tendsto_regEst_wReal_ne_zero x W₁ W₀ hc1 _ fun _ hε ↦
      tendsto_remMeasure_regEstW_sub n₁ x a hpa_pos hpa W₁ W₀ hnN hle hc3.prop_limit
        hc3.cov_X_limit hcent hc3.max_X_decay hε)
    fun n Z hW hsq ↦ mem_regWaldCI_of_sq_le m Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) hα0 hα1 hW hsq

/-- Theorem 8: asymptotic conservativeness of `regWaldCI` under CRE
for arbitrary covariate dimension `K : ℕ` and every `m : ℕ`. -/
theorem cre_regWaldCI_asymptotic_conservative {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    (m : ℕ) {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hA : ∀ n, Assumption1 (W₁ n) (W₀ n)) (hc1 : Condition1 W₁ W₀)
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hres : NonDegenerateResidualVarA n₁ x Y₁ Y₀ W₁ W₀)
    (hcent : ∀ n, IsCenteredCovariates (x n))
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    1 - α ≤ liminf (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ∈
        regWaldCI m Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) α}) atTop := by
  have : ∀ n, IsProbabilityMeasure (creSubsetMeasure (ι n) (n₁ n)) := fun n ↦
    isProbabilityMeasure_creSubsetMeasure (hle n)
  have hμ : ∀ᶠ n in atTop, creSubsetMeasure (ι n) (n₁ n) = creSubsetMeasure (ι n) (n₁ n) :=
    Eventually.of_forall fun _ ↦ rfl
  refine reg_liminf_coverage_of_vTilde hc3 hres hnN hle hα0 hα1
    (fun n ↦ creSubsetMeasure (ι n) (n₁ n)) (fun n ↦ creSubsetMeasure (ι n) (n₁ n)) hμ
    (tendstoInDistribution_creSubsetMeasure_regEstA hA hc3 hres hcent hnN hle _ hμ)
    (fun n Z ↦ regVarEst m Z (x n) (obsValue Z
      (adjPot (Y₁ n) (W₁ n) (tauHatWaldReg Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
      (adjPot (Y₀ n) (W₀ n) (tauHatWaldReg Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))))
    (fun n Z ↦ regEst Z (x n) (obsValue Z (wReal (W₁ n)) (wReal (W₀ n))) ≠ 0)
    (fun n Z ↦ regWaldCI m Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) α)
    (fun _ hε ↦ by
      simpa only [← regVarEst_adjPot_eq] using
        tendsto_creSubsetMeasure_card_mul_regVarEst_hat m hA hc1 hc3 hcent hnN hle hε)
    (tendsto_regEst_wReal_ne_zero x W₁ W₀ hc1 _ fun _ hε ↦
      tendsto_creSubsetMeasure_regEstW_sub n₁ x W₁ W₀ hnN hle hc3.prop_limit
        hc3.cov_X_limit hcent hc3.max_X_decay hε)
    fun n Z hW hsq ↦ mem_regWaldCI_of_sq_le m Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) hα0 hα1 hW hsq

end Theorem8RegWald

/-! ### 3. Section 6.2 Regression-Adjusted FAR Confidence Sets -/

section Section62RegFar

/-- Asymptotic conservativeness of `regFarSet` under ReM without `Condition1`. -/
theorem regFarSet_asymptotic_conservative {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    (m : ℕ) {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hA : ∀ n, Assumption1 (W₁ n) (W₀ n))
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hres : NonDegenerateResidualVarA n₁ x Y₁ Y₀ W₁ W₀)
    (hcent : ∀ n, IsCenteredCovariates (x n)) (hK : 0 < K) {a : ℝ} (ha : 0 < a)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    1 - α ≤ liminf (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ∈
        regFarSet m Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) α}) atTop := by
  have : ∀ n, IsProbabilityMeasure (remProbMeasure (n₁ n) (x n) a) := fun n ↦
    isProbabilityMeasure_remProbMeasure (hle n) (x n) a
  have : ∀ n, IsFiniteMeasure (remMeasure (n₁ n) (x n) a) := fun n ↦ by
    rw [remMeasure_def]; infer_instance
  have hμ := remProbMeasure_eventually_eq hc3 hK ha hnN hle
  refine reg_liminf_coverage_of_vTilde hc3 hres hnN hle hα0 hα1
    (fun n ↦ remMeasure (n₁ n) (x n) a) (fun n ↦ remProbMeasure (n₁ n) (x n) a) hμ
    (tendstoInDistribution_remMeasure_regEstA hA hc3 hres hcent hK ha hnN hle _ hμ)
    (fun n Z ↦ regVarEst m Z (x n) (obsValue Z
      (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
      (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))))
    (fun _ _ ↦ True) (fun n Z ↦ regFarSet m Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) α)
    (fun _ hε ↦ tendsto_remMeasure_card_mul_regVarEst_adjPot m hc3 hcent hK ha hnN hle hε)
    (by simp) fun n Z _ hsq ↦ by
      rw [regFarSet_def, mem_farSet, ← regEst_adjPot_eq, ← regVarEst_adjPot_eq]
      exact hsq

/-- Asymptotic conservativeness of `regFarSet` under CRE without `Condition1` for arbitrary `K`. -/
theorem cre_regFarSet_asymptotic_conservative {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    (m : ℕ) {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hA : ∀ n, Assumption1 (W₁ n) (W₀ n))
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hres : NonDegenerateResidualVarA n₁ x Y₁ Y₀ W₁ W₀)
    (hcent : ∀ n, IsCenteredCovariates (x n))
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    1 - α ≤ liminf (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ∈
        regFarSet m Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) α}) atTop := by
  have : ∀ n, IsProbabilityMeasure (creSubsetMeasure (ι n) (n₁ n)) := fun n ↦
    isProbabilityMeasure_creSubsetMeasure (hle n)
  have hμ : ∀ᶠ n in atTop, creSubsetMeasure (ι n) (n₁ n) = creSubsetMeasure (ι n) (n₁ n) :=
    Eventually.of_forall fun _ ↦ rfl
  refine reg_liminf_coverage_of_vTilde hc3 hres hnN hle hα0 hα1
    (fun n ↦ creSubsetMeasure (ι n) (n₁ n)) (fun n ↦ creSubsetMeasure (ι n) (n₁ n)) hμ
    (tendstoInDistribution_creSubsetMeasure_regEstA hA hc3 hres hcent hnN hle _ hμ)
    (fun n Z ↦ regVarEst m Z (x n) (obsValue Z
      (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
      (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))))
    (fun _ _ ↦ True) (fun n Z ↦ regFarSet m Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) α)
    (fun _ hε ↦ tendsto_creSubsetMeasure_card_mul_regVarEst_adjPot m hc3 hcent hnN hle hε)
    (by simp) fun n Z _ hsq ↦ by
      rw [regFarSet_def, mem_farSet, ← regEst_adjPot_eq, ← regVarEst_adjPot_eq]
      exact hsq

/-- Whenever `τ̂_{W|x} ≠ 0`, `tauHatWaldReg` lies in `regFarSet` (so `regFarSet` is nonempty). -/
theorem tauHatWaldReg_mem_regFarSet {ι : Type*} [Fintype ι] {K : ℕ} (m : ℕ) (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool) (α : ℝ)
    (hτW : regEst Z x (obsValue Z (wReal W₁) (wReal W₀)) ≠ 0) :
    tauHatWaldReg Z x Y₁ Y₀ W₁ W₀ ∈ regFarSet m Z x Y₁ Y₀ W₁ W₀ α := by
  rw [regFarSet_def, tauHatWaldReg_def]
  exact tauHatWald_mem_farSet (regVarEst_nonneg m Z x _) (regVarEst_nonneg m Z x _)
    (sq_regCovEst_le m Z x _ _) hτW

end Section62RegFar

/-! ### 4. Theorem 9: Regression-Adjusted Two-Stage Procedure -/

section Theorem9RegTwoStage

private lemma Condition3.comp_strictMono_regp {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) :
    Condition3 (n₁ ∘ φ) (fun k ↦ x (φ k)) (fun k ↦ Y₁ (φ k)) (fun k ↦ Y₀ (φ k))
      (fun k ↦ W₁ (φ k)) (fun k ↦ W₀ (φ k)) where
  prop_limit := let ⟨p₁, hp₁, hlim⟩ := hc3.prop_limit; ⟨p₁, hp₁, hlim.comp hφ.tendsto_atTop⟩
  var_A₁_limit := let ⟨s₁, hlim⟩ := hc3.var_A₁_limit; ⟨s₁, hlim.comp hφ.tendsto_atTop⟩
  var_A₀_limit := let ⟨s₀, hlim⟩ := hc3.var_A₀_limit; ⟨s₀, hlim.comp hφ.tendsto_atTop⟩
  var_Adiff_limit := let ⟨sd, hlim⟩ := hc3.var_Adiff_limit; ⟨sd, hlim.comp hφ.tendsto_atTop⟩
  cov_X_limit := let ⟨Sxx, hpd, hlim⟩ := hc3.cov_X_limit
    ⟨Sxx, hpd, hlim.comp hφ.tendsto_atTop⟩
  cov_A₁X_limit := let ⟨sx₁, hlim⟩ := hc3.cov_A₁X_limit; ⟨sx₁, hlim.comp hφ.tendsto_atTop⟩
  cov_A₀X_limit := let ⟨sx₀, hlim⟩ := hc3.cov_A₀X_limit; ⟨sx₀, hlim.comp hφ.tendsto_atTop⟩
  max_A₁_decay := hc3.max_A₁_decay.comp hφ.tendsto_atTop
  max_A₀_decay := hc3.max_A₀_decay.comp hφ.tendsto_atTop
  max_X_decay := hc3.max_X_decay.comp hφ.tendsto_atTop

private lemma NonDegenerateResidualVarA.comp_strictMono_regp {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] {K : ℕ} {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)}
    {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool}
    (hres : NonDegenerateResidualVarA n₁ x Y₁ Y₀ W₁ W₀) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    NonDegenerateResidualVarA (n₁ ∘ φ) (fun k ↦ x (φ k)) (fun k ↦ Y₁ (φ k))
      (fun k ↦ Y₀ (φ k)) (fun k ↦ W₁ (φ k)) (fun k ↦ W₀ (φ k)) := by
  rw [NonDegenerateResidualVarA_def] at hres ⊢
  obtain ⟨δ, hδ, hev⟩ := hres
  exact ⟨δ, hδ, hφ.tendsto_atTop.eventually hev⟩

private lemma regTwoStageSet_asymptotic_conservative_common {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} (m : ℕ) {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)}
    {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool}
    (μ : ∀ n, Measure (ι n → Bool)) [∀ n, IsFiniteMeasure (μ n)]
    (hfin : ∀ n, (μ n).real Set.univ ≤ 1)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    {pPlus α : ℝ} (hp0 : 0 < pPlus) (hα0 : 0 < α) (hα1 : α < 1) (γ : ℝ)
    (hfar : ∀ (φ : ℕ → ℕ), StrictMono φ → 1 - α ≤ liminf (fun k ↦ (μ (φ k)).real
      {Z | complierLATE (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k)) ∈
        regFarSet m Z (x (φ k)) (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k)) α}) atTop)
    (hW_sub : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ ε > 0, Tendsto (fun k ↦ (μ (φ k)).real
      {Z | ε ≤ |regEst Z (x (φ k)) (obsValue Z (wReal (W₁ (φ k))) (wReal (W₀ (φ k)))) -
        tauW (W₁ (φ k)) (W₀ (φ k))|}) atTop (𝓝 0))
    (hW_bd : ∀ (φ : ℕ → ℕ), StrictMono φ → ∃ C > 0, ∀ δ > 0, ∀ᶠ k in atTop,
      (μ (φ k)).real {Z | C ≤ (Fintype.card (ι (φ k)) : ℝ) *
        regVarEst m Z (x (φ k)) (obsValue Z (wReal (W₁ (φ k))) (wReal (W₀ (φ k))))} < δ)
    (hstrong : ∀ (φ : ℕ → ℕ), StrictMono φ →
      Condition1 (fun k ↦ W₁ (φ k)) (fun k ↦ W₀ (φ k)) →
      1 - α ≤ liminf (fun k ↦ (μ (φ k)).real
        {Z | complierLATE (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k)) ∈
          regTwoStageSet m Z (x (φ k)) (Y₁ (φ k)) (Y₀ (φ k))
            (W₁ (φ k)) (W₀ (φ k)) pPlus α γ}) atTop) :
    1 - α ≤ liminf (fun n ↦ (μ n).real
      {Z | complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ∈
        regTwoStageSet m Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) pPlus α γ}) atTop := by
  let prob : ℕ → ℝ := fun n ↦ (μ n).real
    {Z | complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ∈
      regTwoStageSet m Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) pPlus α γ}
  by_contra hnot
  have hlt : liminf prob atTop < 1 - α := lt_of_not_ge hnot
  let ε : ℝ := (1 - α - liminf prob atTop) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hfreq : ∃ᶠ n in atTop, prob n < 1 - α - ε := by
    by_contra hnot_freq
    have hev : ∀ᶠ n in atTop, 1 - α - ε ≤ prob n :=
      (not_frequently.mp hnot_freq).mono fun _ h ↦ not_lt.mp h
    have hle_lim : 1 - α - ε ≤ liminf prob atTop := le_liminf_of_le
      ⟨1, fun _ hc ↦ let ⟨_, hk⟩ := (eventually_map.mp hc).exists
        hk.trans ((measureReal_mono (Set.subset_univ _)).trans (hfin _))⟩
      hev
    dsimp only [ε] at hle_lim; linarith
  by_cases hweak : ∃ᶠ n in atTop, prob n < 1 - α - ε ∧ tauW (W₁ n) (W₀ n) < pPlus / 2
  · obtain ⟨φ, hφ, hφ_prop⟩ := extraction_of_frequently_atTop hweak
    obtain ⟨C, hC, hC_ev⟩ := hW_bd φ hφ
    let zGam : ℝ := stdNormalUpperQuantile γ
    let η₀ : ℝ := (pPlus / (4 * (|zGam| + 1))) ^ 2
    have hη₀ : 0 < η₀ := by positivity
    have hN_pos : ∀ᶠ k in atTop, 1 ≤ Fintype.card (ι (φ k)) :=
      (hnN.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop 1)
    have hC_lt : ∀ᶠ k in atTop, C / (Fintype.card (ι (φ k)) : ℝ) < η₀ :=
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (hnN.comp hφ.tendsto_atTop))).eventually
        (gt_mem_nhds hη₀)
    have hfar_le : ∀ᶠ k in atTop,
        (μ (φ k)).real {Z | complierLATE (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k)) ∈
          regFarSet m Z (x (φ k)) (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k)) α} ≤
          1 - α - ε / 2 := by
      filter_upwards [hN_pos, hC_lt, hC_ev (ε / 4) (by positivity),
        (tendsto_order.1 (hW_sub φ hφ (pPlus / 4) (by positivity))).2
          (ε / 4) (by positivity)] with k hNk hCk hC_meas hW_meas
      have hNr : (0 : ℝ) < Fintype.card (ι (φ k)) := Nat.cast_pos.mpr hNk
      have hsub : {Z | complierLATE (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k)) ∈
            regFarSet m Z (x (φ k)) (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k)) α} ⊆
          {Z | complierLATE (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k)) ∈
            regTwoStageSet m Z (x (φ k)) (Y₁ (φ k)) (Y₀ (φ k))
              (W₁ (φ k)) (W₀ (φ k)) pPlus α γ} ∪
            {Z | pPlus / 4 ≤ |regEst Z (x (φ k)) (obsValue Z (wReal (W₁ (φ k)))
              (wReal (W₀ (φ k)))) - tauW (W₁ (φ k)) (W₀ (φ k))|} ∪
            {Z | C ≤ (Fintype.card (ι (φ k)) : ℝ) * regVarEst m Z (x (φ k))
              (obsValue Z (wReal (W₁ (φ k))) (wReal (W₀ (φ k))))} := by
        intro Z hZ; by_contra hnot
        simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hnot
        rcases hnot with ⟨⟨hnotTS, hW_close⟩, hC_ltZ⟩
        set Wobs := obsValue Z (wReal (W₁ (φ k))) (wReal (W₀ (φ k)))
        have hvW_nn : 0 ≤ regVarEst m Z (x (φ k)) Wobs := regVarEst_nonneg m Z (x (φ k)) Wobs
        have hvW_lt : regVarEst m Z (x (φ k)) Wobs < η₀ :=
          ((lt_div_iff₀' hNr).mpr hC_ltZ).trans hCk
        have hsqrt_lt : √(regVarEst m Z (x (φ k)) Wobs) < pPlus / (4 * (|zGam| + 1)) := by
          have h1 := Real.sqrt_lt_sqrt hvW_nn hvW_lt
          rwa [Real.sqrt_sq (by positivity)] at h1
        have hq_abs : |zGam * √(regVarEst m Z (x (φ k)) Wobs)| < pPlus / 4 := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          have h1 : |zGam| * √(regVarEst m Z (x (φ k)) Wobs) ≤
              (|zGam| + 1) * √(regVarEst m Z (x (φ k)) Wobs) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
          have h2 : (|zGam| + 1) * √(regVarEst m Z (x (φ k)) Wobs) <
              (|zGam| + 1) * (pPlus / (4 * (|zGam| + 1))) :=
            mul_lt_mul_of_pos_left hsqrt_lt (by positivity)
          have h3 : (|zGam| + 1) * (pPlus / (4 * (|zGam| + 1))) = pPlus / 4 := by
            have hne : |zGam| + 1 ≠ 0 := by positivity
            field_simp [hne]
          linarith
        have hnot_rej : ¬ (pPlus + zGam * √(regVarEst m Z (x (φ k)) Wobs) <
            regEst Z (x (φ k)) Wobs) := by
          have hW_gt := (abs_lt.mp hW_close).2
          have hq_gt := (abs_lt.mp hq_abs).1
          linarith [(hφ_prop k).2]
        have heq_set : regTwoStageSet m Z (x (φ k)) (Y₁ (φ k)) (Y₀ (φ k))
            (W₁ (φ k)) (W₀ (φ k)) pPlus α γ =
            regFarSet m Z (x (φ k)) (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k)) α := by
          rw [regTwoStageSet_def]; exact ite_eq_right hnot_rej
        exact hnotTS (heq_set ▸ hZ)
      have hm := (measureReal_mono (μ := μ (φ k)) hsub).trans
        ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
      linarith [(hφ_prop k).1]
    have hlim_le : liminf (fun k ↦ (μ (φ k)).real
        {Z | complierLATE (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k)) ∈
          regFarSet m Z (x (φ k)) (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k)) α})
        atTop ≤ 1 - α - ε / 2 :=
      liminf_le_of_frequently_le hfar_le.frequently
        (isBoundedUnder_of ⟨0, fun _ ↦ measureReal_nonneg⟩)
    linarith [hfar φ hφ]
  · have hev_strong : ∀ᶠ n in atTop, prob n < 1 - α - ε → pPlus / 2 ≤ tauW (W₁ n) (W₀ n) :=
      (not_frequently.mp hweak).mono fun n hn hpn ↦ not_lt.mp fun hltW ↦ hn ⟨hpn, hltW⟩
    obtain ⟨φ, hφ, hφ_prop⟩ := extraction_of_frequently_atTop (hfreq.and_eventually hev_strong)
    have hc1' : Condition1 (fun k ↦ W₁ (φ k)) (fun k ↦ W₀ (φ k)) :=
      (Condition1_def _ _).mpr ⟨pPlus / 2, half_pos hp0, Eventually.of_forall fun k ↦
        (hφ_prop k).2 (hφ_prop k).1⟩
    have hcov_sub := hstrong φ hφ hc1'
    have hlim_le : liminf (fun k ↦ prob (φ k)) atTop ≤ 1 - α - ε :=
      liminf_le_of_frequently_le (Eventually.of_forall fun k ↦ (hφ_prop k).1.le).frequently
        (isBoundedUnder_of ⟨0, fun _ ↦ measureReal_nonneg⟩)
    change 1 - α ≤ liminf (fun k ↦ prob (φ k)) atTop at hcov_sub
    linarith

private lemma twoStage_vTilde_limit_of_measure {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    (m : ℕ) {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)}
    {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool}
    (μ : ∀ n, Measure (ι n → Bool)) [∀ n, IsFiniteMeasure (μ n)]
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (Rej : ∀ n, (ι n → Bool) → Prop)
    [∀ n Z, Decidable (Rej n Z)]
    (hhat : ∀ δ > 0, Tendsto (fun n ↦ (μ n).real
      {Z | δ ≤ |(Fintype.card (ι n) : ℝ) * regVarEst m Z (x n) (obsValue Z
        (adjPot (Y₁ n) (W₁ n) (tauHatWaldReg Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
        (adjPot (Y₀ n) (W₀ n) (tauHatWaldReg Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) -
        cond3LimPopVarAReg hc3|}) atTop (𝓝 0))
    (hadj : ∀ δ > 0, Tendsto (fun n ↦ (μ n).real
      {Z | δ ≤ |(Fintype.card (ι n) : ℝ) * regVarEst m Z (x n) (obsValue Z
        (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
        (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) -
        cond3LimPopVarAReg hc3|}) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ (μ n).real {Z | δ ≤ |(Fintype.card (ι n) : ℝ) *
      (if Rej n Z then
        regVarEst m Z (x n) (obsValue Z
          (adjPot (Y₁ n) (W₁ n) (tauHatWaldReg Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
          (adjPot (Y₀ n) (W₀ n) (tauHatWaldReg Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))))
      else
        regVarEst m Z (x n) (obsValue Z
          (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
          (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))))) -
      cond3LimPopVarAReg hc3|}) atTop (𝓝 0) := by
  classical
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ ?_)
    (by simpa only [add_zero] using (hhat δ hδ).add (hadj δ hδ))
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro Z hZ; simp only [Set.mem_union, Set.mem_ofPred_eq] at hZ ⊢
  split_ifs at hZ with hrej
  · exact Or.inl hZ
  · exact Or.inr hZ

/-- Theorem 9(i): asymptotic conservativeness of `regTwoStageSet`
under ReM without `Condition1` for all `0 < pPlus`, `0 < α < 1`, `γ : ℝ`, `m : ℕ`. -/
theorem regTwoStageSet_asymptotic_conservative {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    (m : ℕ) {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hA : ∀ n, Assumption1 (W₁ n) (W₀ n))
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hres : NonDegenerateResidualVarA n₁ x Y₁ Y₀ W₁ W₀)
    (hcent : ∀ n, IsCenteredCovariates (x n)) (hK : 0 < K) {a : ℝ} (ha : 0 < a)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n))
    {pPlus α : ℝ} (hp0 : 0 < pPlus) (hα0 : 0 < α) (hα1 : α < 1) (γ : ℝ) :
    1 - α ≤ liminf (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ∈
        regTwoStageSet m Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) pPlus α γ}) atTop := by
  have : ∀ n, IsFiniteMeasure (remMeasure (n₁ n) (x n) a) := fun n ↦ by
    rw [remMeasure_def]; infer_instance
  refine regTwoStageSet_asymptotic_conservative_common m (fun n ↦ remMeasure (n₁ n) (x n) a)
    (fun n ↦ by rw [remMeasure_def]; exact measureReal_le_one) hnN hp0 hα0 hα1 γ ?_ ?_ ?_ ?_
  · intro φ hφ
    exact regFarSet_asymptotic_conservative m (fun k ↦ hA (φ k)) (hc3.comp_strictMono_regp hφ)
      (hres.comp_strictMono_regp hφ) (fun k ↦ hcent (φ k)) hK ha
      (hnN.comp hφ.tendsto_atTop) (fun k ↦ hle (φ k)) hα0 hα1
  · intro φ hφ ε hε
    have hc3' := hc3.comp_strictMono_regp hφ
    have hnN' := hnN.comp hφ.tendsto_atTop
    have hle' : ∀ k, n₁ (φ k) ≤ Fintype.card (ι (φ k)) := fun k ↦ hle (φ k)
    obtain ⟨hpa', hpa_pos'⟩ := tendsto_remEvent_of_cond3 hc3' hK ha hnN' hle'
    exact tendsto_remMeasure_regEstW_sub (n₁ ∘ φ) (fun k ↦ x (φ k)) a hpa_pos' hpa'
      (fun k ↦ W₁ (φ k)) (fun k ↦ W₀ (φ k)) hnN' hle' hc3'.prop_limit hc3'.cov_X_limit
      (fun k ↦ hcent (φ k)) hc3'.max_X_decay hε
  · intro φ hφ
    have hc3' := hc3.comp_strictMono_regp hφ
    have hnN' := hnN.comp hφ.tendsto_atTop
    have hle' : ∀ k, n₁ (φ k) ≤ Fintype.card (ι (φ k)) := fun k ↦ hle (φ k)
    obtain ⟨hpa', hpa_pos'⟩ := tendsto_remEvent_of_cond3 hc3' hK ha hnN' hle'
    exact tendsto_remMeasure_card_mul_regVarEst_wReal_bound m (n₁ ∘ φ) (fun k ↦ x (φ k)) a
      hpa_pos' hpa' (fun k ↦ W₁ (φ k)) (fun k ↦ W₀ (φ k)) hnN' hle' hc3'.prop_limit
      hc3'.cov_X_limit (fun k ↦ hcent (φ k)) hc3'.max_X_decay
  · intro φ hφ hc1'
    have hA' : ∀ k, Assumption1 (W₁ (φ k)) (W₀ (φ k)) := fun k ↦ hA (φ k)
    have hc3' := hc3.comp_strictMono_regp hφ
    have hres' := hres.comp_strictMono_regp hφ
    have hcent' : ∀ k, IsCenteredCovariates (x (φ k)) := fun k ↦ hcent (φ k)
    have hnN' := hnN.comp hφ.tendsto_atTop
    have hle' : ∀ k, n₁ (φ k) ≤ Fintype.card (ι (φ k)) := fun k ↦ hle (φ k)
    have : ∀ k, IsProbabilityMeasure (remProbMeasure (n₁ (φ k)) (x (φ k)) a) := fun k ↦
      isProbabilityMeasure_remProbMeasure (hle' k) (x (φ k)) a
    have hμ' := remProbMeasure_eventually_eq hc3' hK ha hnN' hle'
    obtain ⟨hpa', hpa_pos'⟩ := tendsto_remEvent_of_cond3 hc3' hK ha hnN' hle'
    let Rej : ∀ k, (ι (φ k) → Bool) → Prop := fun k Z ↦
      pPlus + stdNormalUpperQuantile γ * √(regVarEst m Z (x (φ k))
          (obsValue Z (wReal (W₁ (φ k))) (wReal (W₀ (φ k))))) <
        regEst Z (x (φ k)) (obsValue Z (wReal (W₁ (φ k))) (wReal (W₀ (φ k))))
    refine reg_liminf_coverage_of_vTilde hc3' hres' hnN' hle' hα0 hα1
      (fun k ↦ remMeasure (n₁ (φ k)) (x (φ k)) a)
      (fun k ↦ remProbMeasure (n₁ (φ k)) (x (φ k)) a) hμ'
      (tendstoInDistribution_remMeasure_regEstA hA' hc3' hres' hcent' hK ha hnN' hle' _ hμ')
      (fun k Z ↦ if Rej k Z then
        regVarEst m Z (x (φ k)) (obsValue Z
          (adjPot (Y₁ (φ k)) (W₁ (φ k))
            (tauHatWaldReg Z (x (φ k)) (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k))))
          (adjPot (Y₀ (φ k)) (W₀ (φ k))
            (tauHatWaldReg Z (x (φ k)) (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k)))))
      else
        regVarEst m Z (x (φ k)) (obsValue Z
          (adjPot (Y₁ (φ k)) (W₁ (φ k))
            (complierLATE (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k))))
          (adjPot (Y₀ (φ k)) (W₀ (φ k))
            (complierLATE (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k))))))
      (fun k Z ↦ regEst Z (x (φ k)) (obsValue Z (wReal (W₁ (φ k))) (wReal (W₀ (φ k)))) ≠ 0)
      (fun k Z ↦ regTwoStageSet m Z (x (φ k)) (Y₁ (φ k)) (Y₀ (φ k))
        (W₁ (φ k)) (W₀ (φ k)) pPlus α γ)
      (fun _ hδ ↦ twoStage_vTilde_limit_of_measure m (fun k ↦ remMeasure (n₁ (φ k)) (x (φ k)) a)
        hc3' Rej
        (fun _ hδ' ↦ by simpa only [← regVarEst_adjPot_eq, Function.comp_apply] using
          tendsto_remMeasure_card_mul_regVarEst_hat m hA' hc1' hc3' hcent' hK ha hnN' hle' hδ')
        (fun _ hδ' ↦ tendsto_remMeasure_card_mul_regVarEst_adjPot m hc3' hcent' hK ha hnN' hle' hδ')
        hδ)
      (tendsto_regEst_wReal_ne_zero (fun k ↦ x (φ k)) (fun k ↦ W₁ (φ k)) (fun k ↦ W₀ (φ k))
        hc1' _ fun _ hδ ↦ tendsto_remMeasure_regEstW_sub (n₁ ∘ φ) (fun k ↦ x (φ k)) a
          hpa_pos' hpa' (fun k ↦ W₁ (φ k)) (fun k ↦ W₀ (φ k)) hnN' hle' hc3'.prop_limit
          hc3'.cov_X_limit hcent' hc3'.max_X_decay hδ)
      fun k Z hW hsq ↦ by
        rw [regTwoStageSet_def]; dsimp only [Rej] at hsq ⊢
        split_ifs with hrej
        · simp only [hrej, ↓reduceIte] at hsq
          exact mem_regWaldCI_of_sq_le m Z _ _ _ _ _ hα0 hα1 hW hsq
        · simp only [hrej, ↓reduceIte] at hsq
          rw [regFarSet_def, mem_farSet, ← regEst_adjPot_eq, ← regVarEst_adjPot_eq]
          exact hsq

/-- Theorem 9(i): asymptotic conservativeness of `regTwoStageSet`
under CRE without `Condition1` for arbitrary `K : ℕ` and all `0 < pPlus`, `0 < α < 1`, `γ : ℝ`,
`m : ℕ`. -/
theorem cre_regTwoStageSet_asymptotic_conservative {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    (m : ℕ) {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hA : ∀ n, Assumption1 (W₁ n) (W₀ n))
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hres : NonDegenerateResidualVarA n₁ x Y₁ Y₀ W₁ W₀)
    (hcent : ∀ n, IsCenteredCovariates (x n))
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n))
    {pPlus α : ℝ} (hp0 : 0 < pPlus) (hα0 : 0 < α) (hα1 : α < 1) (γ : ℝ) :
    1 - α ≤ liminf (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ∈
        regTwoStageSet m Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) pPlus α γ}) atTop := by
  have : ∀ n, IsProbabilityMeasure (creSubsetMeasure (ι n) (n₁ n)) := fun n ↦
    isProbabilityMeasure_creSubsetMeasure (hle n)
  refine regTwoStageSet_asymptotic_conservative_common m (fun n ↦ creSubsetMeasure (ι n) (n₁ n))
    (fun _ ↦ measureReal_le_one) hnN hp0 hα0 hα1 γ ?_ ?_ ?_ ?_
  · intro φ hφ
    exact cre_regFarSet_asymptotic_conservative m (fun k ↦ hA (φ k)) (hc3.comp_strictMono_regp hφ)
      (hres.comp_strictMono_regp hφ) (fun k ↦ hcent (φ k))
      (hnN.comp hφ.tendsto_atTop) (fun k ↦ hle (φ k)) hα0 hα1
  · intro φ hφ ε hε
    have hc3' := hc3.comp_strictMono_regp hφ
    exact tendsto_creSubsetMeasure_regEstW_sub (n₁ ∘ φ) (fun k ↦ x (φ k))
      (fun k ↦ W₁ (φ k)) (fun k ↦ W₀ (φ k)) (hnN.comp hφ.tendsto_atTop) (fun k ↦ hle (φ k))
      hc3'.prop_limit hc3'.cov_X_limit (fun k ↦ hcent (φ k)) hc3'.max_X_decay hε
  · intro φ hφ
    have hc3' := hc3.comp_strictMono_regp hφ
    exact tendsto_creSubsetMeasure_card_mul_regVarEst_wReal_bound m (n₁ ∘ φ) (fun k ↦ x (φ k))
      (fun k ↦ W₁ (φ k)) (fun k ↦ W₀ (φ k)) (hnN.comp hφ.tendsto_atTop) (fun k ↦ hle (φ k))
      hc3'.prop_limit hc3'.cov_X_limit (fun k ↦ hcent (φ k)) hc3'.max_X_decay
  · intro φ hφ hc1'
    have hA' : ∀ k, Assumption1 (W₁ (φ k)) (W₀ (φ k)) := fun k ↦ hA (φ k)
    have hc3' := hc3.comp_strictMono_regp hφ
    have hres' := hres.comp_strictMono_regp hφ
    have hcent' : ∀ k, IsCenteredCovariates (x (φ k)) := fun k ↦ hcent (φ k)
    have hnN' := hnN.comp hφ.tendsto_atTop
    have hle' : ∀ k, n₁ (φ k) ≤ Fintype.card (ι (φ k)) := fun k ↦ hle (φ k)
    have : ∀ k, IsProbabilityMeasure (creSubsetMeasure (ι (φ k)) (n₁ (φ k))) := fun k ↦
      isProbabilityMeasure_creSubsetMeasure (hle' k)
    have hμ' : ∀ᶠ k in atTop,
        creSubsetMeasure (ι (φ k)) (n₁ (φ k)) = creSubsetMeasure (ι (φ k)) (n₁ (φ k)) :=
      Eventually.of_forall fun _ ↦ rfl
    let Rej : ∀ k, (ι (φ k) → Bool) → Prop := fun k Z ↦
      pPlus + stdNormalUpperQuantile γ * √(regVarEst m Z (x (φ k))
          (obsValue Z (wReal (W₁ (φ k))) (wReal (W₀ (φ k))))) <
        regEst Z (x (φ k)) (obsValue Z (wReal (W₁ (φ k))) (wReal (W₀ (φ k))))
    refine reg_liminf_coverage_of_vTilde hc3' hres' hnN' hle' hα0 hα1
      (fun k ↦ creSubsetMeasure (ι (φ k)) (n₁ (φ k)))
      (fun k ↦ creSubsetMeasure (ι (φ k)) (n₁ (φ k))) hμ'
      (tendstoInDistribution_creSubsetMeasure_regEstA hA' hc3' hres' hcent' hnN' hle' _ hμ')
      (fun k Z ↦ if Rej k Z then
        regVarEst m Z (x (φ k)) (obsValue Z
          (adjPot (Y₁ (φ k)) (W₁ (φ k))
            (tauHatWaldReg Z (x (φ k)) (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k))))
          (adjPot (Y₀ (φ k)) (W₀ (φ k))
            (tauHatWaldReg Z (x (φ k)) (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k)))))
      else
        regVarEst m Z (x (φ k)) (obsValue Z
          (adjPot (Y₁ (φ k)) (W₁ (φ k))
            (complierLATE (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k))))
          (adjPot (Y₀ (φ k)) (W₀ (φ k))
            (complierLATE (Y₁ (φ k)) (Y₀ (φ k)) (W₁ (φ k)) (W₀ (φ k))))))
      (fun k Z ↦ regEst Z (x (φ k)) (obsValue Z (wReal (W₁ (φ k))) (wReal (W₀ (φ k)))) ≠ 0)
      (fun k Z ↦ regTwoStageSet m Z (x (φ k)) (Y₁ (φ k)) (Y₀ (φ k))
        (W₁ (φ k)) (W₀ (φ k)) pPlus α γ)
      (fun _ hδ ↦ twoStage_vTilde_limit_of_measure m (fun k ↦ creSubsetMeasure (ι (φ k)) (n₁ (φ k)))
        hc3' Rej
        (fun _ hδ' ↦ by simpa only [← regVarEst_adjPot_eq, Function.comp_apply] using
          tendsto_creSubsetMeasure_card_mul_regVarEst_hat m hA' hc1' hc3' hcent' hnN' hle' hδ')
        (fun _ hδ' ↦ tendsto_creSubsetMeasure_card_mul_regVarEst_adjPot m hc3' hcent' hnN' hle' hδ')
        hδ)
      (tendsto_regEst_wReal_ne_zero (fun k ↦ x (φ k)) (fun k ↦ W₁ (φ k)) (fun k ↦ W₀ (φ k))
        hc1' _ fun _ hδ ↦ tendsto_creSubsetMeasure_regEstW_sub (n₁ ∘ φ) (fun k ↦ x (φ k))
          (fun k ↦ W₁ (φ k)) (fun k ↦ W₀ (φ k)) hnN' hle' hc3'.prop_limit
          hc3'.cov_X_limit hcent' hc3'.max_X_decay hδ)
      fun k Z hW hsq ↦ by
        rw [regTwoStageSet_def]; dsimp only [Rej] at hsq ⊢
        split_ifs with hrej
        · simp only [hrej, ↓reduceIte] at hsq
          exact mem_regWaldCI_of_sq_le m Z _ _ _ _ _ hα0 hα1 hW hsq
        · simp only [hrej, ↓reduceIte] at hsq
          rw [regFarSet_def, mem_farSet, ← regEst_adjPot_eq, ← regVarEst_adjPot_eq]
          exact hsq

/-- Theorem 9(ii): on first-stage non-rejection, `regTwoStageSet` equals `regFarSet`. -/
theorem regTwoStageSet_eq_regFarSet_of_not_reject {ι : Type*} [Fintype ι] {K : ℕ} (m : ℕ)
    (Z : ι → Bool) (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool)
    (pPlus α γ : ℝ)
    (h : regEst Z x (obsValue Z (wReal W₁) (wReal W₀)) ≤
      pPlus + stdNormalUpperQuantile γ *
        √(regVarEst m Z x (obsValue Z (wReal W₁) (wReal W₀)))) :
    regTwoStageSet m Z x Y₁ Y₀ W₁ W₀ pPlus α γ = regFarSet m Z x Y₁ Y₀ W₁ W₀ α := by
  rw [regTwoStageSet_def, ite_eq_right (not_lt.mpr h)]

/-- Theorem 9(ii): on first-stage rejection, `regTwoStageSet` equals `regWaldCI`. -/
theorem regTwoStageSet_eq_regWaldCI_of_reject {ι : Type*} [Fintype ι] {K : ℕ} (m : ℕ)
    (Z : ι → Bool) (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool)
    (pPlus α γ : ℝ)
    (h : pPlus + stdNormalUpperQuantile γ *
          √(regVarEst m Z x (obsValue Z (wReal W₁) (wReal W₀))) <
        regEst Z x (obsValue Z (wReal W₁) (wReal W₀))) :
    regTwoStageSet m Z x Y₁ Y₀ W₁ W₀ pPlus α γ = regWaldCI m Z x Y₁ Y₀ W₁ W₀ α := by
  rw [regTwoStageSet_def, ite_eq_left h]

/-- Theorem 9(ii), non-strict efficiency: unconditional
`Metric.ediam regTwoStageSet ≤ Metric.ediam regFarSet`. -/
theorem ediam_regTwoStageSet_le_ediam_regFarSet {ι : Type*} [Fintype ι] {K : ℕ} (m : ℕ)
    (Z : ι → Bool) (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool)
    {pPlus α : ℝ} (hp0 : 0 < pPlus) (hα0 : 0 < α) (hα1 : α < 1) (γ : ℝ) :
    Metric.ediam (regTwoStageSet m Z x Y₁ Y₀ W₁ W₀ pPlus α γ) ≤
      Metric.ediam (regFarSet m Z x Y₁ Y₀ W₁ W₀ α) := by
  by_cases hrej : pPlus + stdNormalUpperQuantile γ *
      √(regVarEst m Z x (obsValue Z (wReal W₁) (wReal W₀))) <
      regEst Z x (obsValue Z (wReal W₁) (wReal W₀))
  · rw [regTwoStageSet_eq_regWaldCI_of_reject m Z x Y₁ Y₀ W₁ W₀ pPlus α γ hrej,
      regWaldCI_def, regFarSet_def, tauHatWaldReg_def]
    have hzStar : 0 < stdNormalUpperQuantile (α / 2) :=
      stdNormalUpperQuantile_pos_of_lt_half_regp (by linarith) (by linarith)
    have hdeg : 0 < regVarEst m Z x (obsValue Z (wReal W₁) (wReal W₀)) ∨
        regEst Z x (obsValue Z (wReal W₁) (wReal W₀)) ≠ 0 := by
      rcases eq_or_lt_of_le (regVarEst_nonneg m Z x (obsValue Z (wReal W₁) (wReal W₀))) with
        hv0 | hvpos
      · right; rw [← hv0, Real.sqrt_zero, mul_zero, add_zero] at hrej
        exact (hp0.trans hrej).ne'
      · exact Or.inl hvpos
    exact ediam_waldInterval_le_ediam_farSet (regVarEst_nonneg m Z x _)
      (regVarEst_nonneg m Z x _) (sq_regCovEst_le m Z x _ _) hzStar le_rfl hdeg
  · rw [regTwoStageSet_eq_regFarSet_of_not_reject m Z x Y₁ Y₀ W₁ W₀ pPlus α γ (not_lt.mp hrej)]

/-- Theorem 9(ii), exact characterization of strict diameter gain
`Metric.ediam regTwoStageSet < Metric.ediam regFarSet` upon first-stage rejection. -/
theorem ediam_regTwoStageSet_lt_ediam_regFarSet_iff {ι : Type*} [Fintype ι] {K : ℕ} (m : ℕ)
    (Z : ι → Bool) (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool)
    {pPlus α γ : ℝ} (hp0 : 0 < pPlus) (hα0 : 0 < α) (hα1 : α < 1)
    (h : pPlus + stdNormalUpperQuantile γ *
          √(regVarEst m Z x (obsValue Z (wReal W₁) (wReal W₀))) <
        regEst Z x (obsValue Z (wReal W₁) (wReal W₀))) :
    Metric.ediam (regTwoStageSet m Z x Y₁ Y₀ W₁ W₀ pPlus α γ) <
        Metric.ediam (regFarSet m Z x Y₁ Y₀ W₁ W₀ α) ↔
      0 < regVarEst m Z x (obsValue Z (wReal W₁) (wReal W₀)) ∧
        (regEst Z x (obsValue Z (wReal W₁) (wReal W₀)) = 0 ∨
          1 ≤ stdNormalUpperQuantile (α / 2) ^ 2 *
            regVarEst m Z x (obsValue Z (wReal W₁) (wReal W₀)) /
            regEst Z x (obsValue Z (wReal W₁) (wReal W₀)) ^ 2 ∨
          0 < regVarEst m Z x (obsValue Z
            (adjPot Y₁ W₁ (tauHatWaldReg Z x Y₁ Y₀ W₁ W₀))
            (adjPot Y₀ W₀ (tauHatWaldReg Z x Y₁ Y₀ W₁ W₀)))) := by
  rw [regTwoStageSet_eq_regWaldCI_of_reject m Z x Y₁ Y₀ W₁ W₀ pPlus α γ h,
    regWaldCI_def, regFarSet_def, tauHatWaldReg_def]
  set Yobs := obsValue Z Y₁ Y₀
  set Wobs := obsValue Z (wReal W₁) (wReal W₀)
  set τHatY := regEst Z x Yobs
  set τHatW := regEst Z x Wobs
  set vY := regVarEst m Z x Yobs
  set vW := regVarEst m Z x Wobs
  set cYW := regCovEst m Z x Yobs Wobs
  set z := stdNormalUpperQuantile (α / 2)
  have hY : 0 ≤ vY := regVarEst_nonneg m Z x Yobs
  have hW : 0 ≤ vW := regVarEst_nonneg m Z x Wobs
  have hc : cYW ^ 2 ≤ vY * vW := sq_regCovEst_le m Z x Yobs Wobs
  have hz_pos : 0 < z := stdNormalUpperQuantile_pos_of_lt_half_regp (by linarith) (by linarith)
  have hdeg : 0 < vW ∨ τHatW ≠ 0 := by
    rcases eq_or_lt_of_le hW with hv0 | hvpos
    · right; rw [← hv0, Real.sqrt_zero, mul_zero, add_zero] at h; exact (hp0.trans h).ne'
    · exact Or.inl hvpos
  rw [ediam_waldInterval_lt_ediam_farSet_iff hY hW hc hz_pos.le hz_pos le_rfl hdeg,
    regVarEst_adjPot_eq]
  set vAHat := vY - 2 * (τHatY / τHatW) * cYW + (τHatY / τHatW) ^ 2 * vW
  constructor
  · rintro (⟨hτW0, hWpos⟩ | ⟨_, hg⟩ | ⟨_, _, (⟨hvA, hWpos | hzz⟩ | hne)⟩)
    · exact ⟨hWpos, Or.inl hτW0⟩
    · have hg' : 0 < (z ^ 2 / τHatW ^ 2) * vW := by
        rw [div_mul_eq_mul_div]; exact one_pos.trans_le hg
      exact ⟨pos_of_mul_pos_right hg' (div_nonneg (sq_nonneg _) (sq_nonneg _)),
        Or.inr (Or.inl hg)⟩
    · exact ⟨hWpos, Or.inr (Or.inr hvA)⟩
    · exact absurd hzz (lt_irrefl _)
    · have hWpos : 0 < vW := lt_of_le_of_ne hW fun hv0 ↦ by
        have hc0 : cYW = 0 := by nlinarith [sq_nonneg cYW, hv0, hc]
        exact hne (by simp [← hv0, hc0])
      refine ⟨hWpos, Or.inr (Or.inr ?_)⟩
      refine pos_of_mul_pos_right (a := vW) ?_ hWpos.le
      change 0 < vW * vAHat
      rw [show vW * vAHat = (τHatY / τHatW * vW - cYW) ^ 2 + (vY * vW - cYW ^ 2) by
        dsimp only [vAHat]; ring]
      exact add_pos_of_pos_of_nonneg (sq_pos_iff.mpr (sub_ne_zero.mpr hne)) (sub_nonneg.mpr hc)
  · rintro ⟨hWpos, hτW0 | hg | hvA⟩
    · exact Or.inl ⟨hτW0, hWpos⟩
    · have hτW : τHatW ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow two_ne_zero, div_zero] at hg; exact not_lt_of_ge hg one_pos
      exact Or.inr (Or.inl ⟨hτW, hg⟩)
    · by_cases hτW : τHatW = 0
      · exact Or.inl ⟨hτW, hWpos⟩
      · rcases lt_or_ge (z ^ 2 * vW / τHatW ^ 2) 1 with hg | hg
        · exact Or.inr (Or.inr ⟨hτW, hg, Or.inl ⟨hvA, Or.inl hWpos⟩⟩)
        · exact Or.inr (Or.inl ⟨hτW, hg⟩)

end Theorem9RegTwoStage

end Papers.arxiv_2409_13300

end

end
