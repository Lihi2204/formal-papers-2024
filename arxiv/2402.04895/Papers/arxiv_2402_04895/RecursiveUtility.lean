module

public import Papers.arxiv_2402_04895.ValueODE

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Probability.StochasticCalculus.ItoProcess
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Probability.Process.TimeMeasure

/-!
# Epstein–Zin Markovian Recursive Utility and BSDE Verification (`Proposition 2.1`)

This module formalizes the Markovian recursive utility representation
(eq. (2.7)), backward stochastic differential equation (eq. (2.3)), and
CRRA specialization (eq. (2.4), eq. (2.5)) of Section 2 of
Hanxiao Wang and Chao Zhou, *Dynamic Coalition Portfolio Selection with Recursive Utility*
(`arXiv:2402.04895v1`):

1. **Markovian recursive utility process**: `recursiveUtilityProcess`
   $Y_i(s) = \frac{\theta_i(s)}{1 - \gamma} X(s)^{1 - \gamma}$, initial valuation
   `recursiveUtilityObj` $J_i(t_0, x; \pi, c) = Y_i(t_0)$ (`recursiveUtility_initial_ae`),
   positivity `one_sub_gamma_mul_recursiveUtility_pos`, and terminal condition $Y_i(T) = h_i(X(T))$
   (`recursiveUtility_terminal_ae`).
2. **BSDE verification (`Proposition 2.1`, eq. (2.7), eq. (2.3))**:
   `recursiveUtility_bsde_condExp` proves that whenever $\theta_i$ solves
   eq. (2.6), $Y_i$ satisfies the conditional expectation BSDE
   $$Y_i(t) = \mathbb{E}_t\left[\int_t^s g_i(c_i(r)X(r), Y_i(r))\,dr + Y_i(s)\right]$$
   for all $t_0 \le t \le s \le T$.
3. **CRRA specialization (eq. (2.4), eq. (2.5))**:
   when $\alpha = 1 - \gamma$, `recursiveUtility_crra_bsde` and `recursiveUtility_crra_reduction`
   establish the additively separable linear BSDE and closed-form discounted CRRA expectation
   formula.

## Main declarations

* `Papers.«arxiv-2402.04895».recursiveUtilityProcess`,
  `Papers.«arxiv-2402.04895».recursiveUtilityObj`,
  `Papers.«arxiv-2402.04895».one_sub_gamma_mul_recursiveUtility_pos`,
  `Papers.«arxiv-2402.04895».recursiveUtility_initial_ae`,
  `Papers.«arxiv-2402.04895».recursiveUtility_terminal_ae`.
* `Papers.«arxiv-2402.04895».recursiveUtility_bsde_condExp`,
  `Papers.«arxiv-2402.04895».recursiveUtility_crra_bsde`,
  `Papers.«arxiv-2402.04895».recursiveUtility_crra_reduction`.

## Source correspondence

* `ES-SP-arxiv.tex` (`arXiv:2402.04895v1`, Section 2):
  * `Proposition 2.1`, eq. (2.7), eq. (2.3):
    `recursiveUtilityProcess`, `recursiveUtility_bsde_condExp`.
  * eq. (2.4), eq. (2.5): `recursiveUtility_crra_bsde`,
    `recursiveUtility_crra_reduction`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2402_04895

/-- Markovian Epstein–Zin recursive utility process (eq. (2.7)):
`Y_i(s, ω) = (θ_i(s) / (1 - γ)) * X(s, ω)^{1 - γ}`. -/
@[expose, nolint defsWithUnderscore] def recursiveUtilityProcess {N : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (mkt : MarketParams) (pref : CoalitionParams N)
    (π c : Fin N → ℝ≥0 → ℝ) (t₀ : ℝ≥0) (x : ℝ) (θ : ℝ → ℝ) (_ : Fin N)
    (s : ℝ≥0) (ω : Ω) : ℝ :=
  (θ (s : ℝ) / (1 - pref.gamma)) * (wealthProcess hW mkt π c t₀ x s ω) ^ (1 - pref.gamma)

/-- Agent `i`'s initial utility functional `J_i(t₀, x; π, c) = (θ_i(t₀) / (1 - γ)) x^{1 - γ}`
(eq. (2.2)), matching `Y_i(t₀)` almost surely (`recursiveUtility_initial_ae`). -/
@[expose, nolint defsWithUnderscore] def recursiveUtilityObj {N : ℕ} (pref : CoalitionParams N)
    (t₀ : ℝ≥0) (x : ℝ) (θ : ℝ → ℝ) : ℝ :=
  (θ (t₀ : ℝ) / (1 - pref.gamma)) * x ^ (1 - pref.gamma)

/-- Function-level unfolding of `recursiveUtilityObj`. -/
theorem recursiveUtilityObj_def {N : ℕ} (pref : CoalitionParams N) (t₀ : ℝ≥0) (x : ℝ)
    (θ : ℝ → ℝ) :
    recursiveUtilityObj pref t₀ x θ = (θ (t₀ : ℝ) / (1 - pref.gamma)) * x ^ (1 - pref.gamma) :=
  rfl

/-- Strict positivity of `(1 - γ) Y_i(s, ω)` for positive wealth and positive `θ(s)`. -/
theorem one_sub_gamma_mul_recursiveUtility_pos {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (mkt : MarketParams) (pref : CoalitionParams N)
    (π c : Fin N → ℝ≥0 → ℝ) (t₀ : ℝ≥0) {x : ℝ} (hx : 0 < x) {θ : ℝ → ℝ} (i : Fin N)
    {s : ℝ≥0} (hθs : 0 < θ (s : ℝ)) (ω : Ω) :
    0 < (1 - pref.gamma) * recursiveUtilityProcess hW mkt pref π c t₀ x θ i s ω := by
  unfold recursiveUtilityProcess
  have h1γ : 1 - pref.gamma ≠ 0 := pref.one_sub_gamma_pos.ne'
  rw [show (1 - pref.gamma) * ((θ (s : ℝ) / (1 - pref.gamma)) *
      (wealthProcess hW mkt π c t₀ x s ω) ^ (1 - pref.gamma)) =
    θ (s : ℝ) * (wealthProcess hW mkt π c t₀ x s ω) ^ (1 - pref.gamma) by field_simp]
  exact mul_pos hθs (Real.rpow_pos_of_pos (wealthProcess_pos hW mkt π c t₀ hx s ω) _)

/-- Almost-sure initial identity `Y_i(t₀, ω) = recursiveUtilityObj pref t₀ x θ`
(eq. (2.2)). -/
theorem recursiveUtility_initial_ae {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (mkt : MarketParams) (pref : CoalitionParams N) {π c : Fin N → ℝ≥0 → ℝ}
    (hadm : IsAdmissibleStrategy N mkt.T π c) (t₀ : ℝ≥0) (x : ℝ) (θ : ℝ → ℝ) (i : Fin N) :
    recursiveUtilityProcess hW mkt pref π c t₀ x θ i t₀ =ᵐ[P]
      fun _ ↦ recursiveUtilityObj pref t₀ x θ := by
  filter_upwards [wealthProcess_initial hW hc mkt hadm t₀ x] with ω hX0
  unfold recursiveUtilityProcess
  rw [recursiveUtilityObj_def pref t₀ x θ, hX0]

/-- Almost-sure terminal condition `Y_i(T, ω) = h_i(X(T, ω))` (eq. (2.3)). -/
theorem recursiveUtility_terminal_ae {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (mkt : MarketParams) (pref : CoalitionParams N)
    (π c : Fin N → ℝ≥0 → ℝ) (t₀ : ℝ≥0) (x : ℝ) {θ : ℝ → ℝ} (hθT : θ (mkt.T : ℝ) = 1)
    (i : Fin N) :
    recursiveUtilityProcess hW mkt pref π c t₀ x θ i mkt.T =
      fun ω ↦ terminalUtility pref.gamma (wealthProcess hW mkt π c t₀ x mkt.T ω) := by
  ext ω
  have _ := pref.gamma
  unfold recursiveUtilityProcess
  rw [terminalUtility_def, hθT, one_div]
  ring

private lemma itoQuadVar_const_mul_le {Ω : Type*} {H : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {K : ℝ}
    (hHq : ∀ (u : ℝ≥0) (ω : Ω), itoQuadVar H u ω ≤ K ^ 2 * (min u T : ℝ))
    (c : ℝ) (u : ℝ≥0) (ω : Ω) :
    itoQuadVar (fun r ω' ↦ c * H r ω') u ω ≤ (c * K) ^ 2 * (T : ℝ) := by
  rw [itoQuadVar_apply]
  have heq : (∫ r in Set.Ioc 0 u, (c * H r ω) ^ 2 ∂nnvolume) =
      c ^ 2 * itoQuadVar H u ω := by
    rw [itoQuadVar_apply, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by ring
  rw [heq]
  calc c ^ 2 * itoQuadVar H u ω
      ≤ c ^ 2 * (K ^ 2 * (min u T : ℝ)) := mul_le_mul_of_nonneg_left (hHq u ω) (sq_nonneg c)
    _ ≤ c ^ 2 * (K ^ 2 * (T : ℝ)) := by
        gcongr; exact NNReal.coe_le_coe.mpr (min_le_right u T)
    _ = (c * K) ^ 2 * (T : ℝ) := by ring

private lemma continuous_integral_shiftedDriftRate {N : ℕ} (mkt : MarketParams)
    {π c : Fin N → ℝ≥0 → ℝ} (hadm : IsAdmissibleStrategy N mkt.T π c) (t₀ : ℝ≥0)
    {K₀ : ℝ} (hK₀0 : 0 ≤ K₀)
    (hK₀ : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) (mkt.T : ℝ))),
      |portfolioDrift mkt π c s.toNNReal| ≤ K₀ ∧
      |portfolioVolatility mkt π s.toNNReal| ≤ K₀) :
    Continuous (fun r : ℝ ↦ ∫ u in (0 : ℝ)..r, shiftedDriftRate mkt π c t₀ u.toNNReal) := by
  have hdr_m : Measurable (fun r : ℝ ↦ shiftedDriftRate mkt π c t₀ r.toNNReal) :=
    Measurable.ite
      (((measurableSet_Ioi (a := t₀)).inter (measurableSet_Iic (a := mkt.T))).preimage
        continuous_real_toNNReal.measurable)
      ((measurable_portfolioDrift mkt hadm).comp continuous_real_toNNReal.measurable)
      measurable_const
  have hK₀_all := (ae_restrict_iff' measurableSet_Icc).mp hK₀
  rw [continuous_iff_continuousAt]
  intro r
  have hle_r : -(|r| + 1) ≤ |r| + 1 := by linarith [abs_nonneg r]
  have hdr_int (a b : ℝ) :
      IntervalIntegrable (fun u : ℝ ↦ shiftedDriftRate mkt π c t₀ u.toNNReal) volume a b := by
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := K₀))
      hdr_m.aestronglyMeasurable (ae_restrict_of_ae (hK₀_all.mono fun u hKu ↦ ?_))
    dsimp only
    rw [Real.norm_eq_abs, shiftedDriftRate_def]
    split_ifs with h
    · have hu0 : 0 ≤ u := by
        by_contra hlt
        have h0 : u.toNNReal = 0 := Real.toNNReal_of_nonpos (not_le.mp hlt).le
        exact not_lt.mpr (h0 ▸ (by positivity : (0 : ℝ≥0) ≤ t₀)) h.1
      exact (hKu ⟨hu0, (Real.coe_toNNReal u hu0) ▸ NNReal.coe_le_coe.mpr h.2⟩).1
    · simpa using hK₀0
  have hint_on : IntegrableOn (fun u : ℝ ↦ shiftedDriftRate mkt π c t₀ u.toNNReal)
      (uIcc (-(|r| + 1)) (|r| + 1)) volume := by
    rw [Set.uIcc_of_le hle_r]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle_r).mp (hdr_int (-(|r| + 1)) (|r| + 1))
  have h_ivl := intervalIntegral.continuousOn_primitive_interval hint_on
  rw [Set.uIcc_of_le hle_r] at h_ivl
  have hcat : ContinuousAt (fun z ↦
      (∫ u in (0 : ℝ)..(-(|r| + 1)), shiftedDriftRate mkt π c t₀ u.toNNReal) +
        ∫ u in -(|r| + 1)..z, shiftedDriftRate mkt π c t₀ u.toNNReal) r :=
    continuousAt_const.add (h_ivl.continuousAt
      (Icc_mem_nhds (a := -(|r| + 1)) (b := |r| + 1) (x := r)
        (by linarith [neg_abs_le r]) (by linarith [le_abs_self r])))
  refine hcat.congr (Filter.Eventually.mono
    (Icc_mem_nhds (a := -(|r| + 1)) (b := |r| + 1) (x := r)
      (by linarith [neg_abs_le r]) (by linarith [le_abs_self r])) fun z _ ↦ ?_)
  exact intervalIntegral.integral_add_adjacent_intervals
    (hdr_int 0 (-(|r| + 1))) (hdr_int (-(|r| + 1)) z)

private lemma ac_mul {f g : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ f t * g t) a b :=
  (hf.prodMk hg).comp_of_contDiffAt (φ := fun p : ℝ × ℝ ↦ p.1 * p.2)
    (fun _ _ ↦ contDiff_mul.contDiffAt)

private lemma ac_const_mul {f : ℝ → ℝ} {a b : ℝ} (c : ℝ)
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ c * f t) a b :=
  hf.comp_of_contDiffAt (φ := fun y : ℝ ↦ c * y)
    (fun _ _ ↦ (contDiff_const.mul contDiff_id).contDiffAt)

private lemma measurable_indicator_of_continuousOn {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) : Measurable ((Icc a b).indicator f) := by
  have heq : (Icc a b).indicator f =
      fun r : ℝ ↦ if hr : r ∈ Icc a b then (Icc a b).domRestrict f ⟨r, hr⟩ else 0 := by
    ext r
    dsimp only [Set.indicator, Set.domRestrict]
    split_ifs <;> rfl
  rw [heq]
  exact Measurable.dite hf.domRestrict.measurable measurable_const measurableSet_Icc

/-- Helper: Fubini martingale identity for deterministic `L¹` weights on `[t, s]`:
for `t ≤ s`, essentially bounded measurable `w : ℝ → ℝ`, and `A ∈ ℱ t`,
`∫ ω in A, (∫ r in t..s, w r * Zp r.toNNReal ω) ∂P = (∫ r in t..s, w r) * ∫ ω in A, Zp t ω ∂P`. -/
private lemma setIntegral_intervalIntegral_mul_stochasticExp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {Hp : ℝ≥0 → Ω → ℝ} (hHp_loc : LocallyBrownianIntegrable ℱ P Hp)
    {M : ℝ} (hQM : ∀ u : ℝ≥0, ∀ᵐ ω ∂P, itoQuadVar Hp u ω ≤ M)
    {t s : ℝ≥0} (hts : t ≤ s) {w : ℝ → ℝ} (hw_meas : Measurable w)
    {Cw : ℝ} (hCw0 : 0 ≤ Cw)
    (hw_bdd : ∀ᵐ r ∂(volume.restrict (Icc (t : ℝ) (s : ℝ))), |w r| ≤ Cw)
    {A : Set Ω} (hA : MeasurableSet[ℱ t] A) :
    ∫ ω in A, (∫ r in (t : ℝ)..(s : ℝ), w r * hW.stochasticExp Hp r.toNNReal ω) ∂P =
      (∫ r in (t : ℝ)..(s : ℝ), w r) * ∫ ω in A, hW.stochasticExp Hp t ω ∂P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Zp : ℝ≥0 → Ω → ℝ := hW.stochasticExp Hp
  have hZp_mart := hW.martingale_stochasticExp_of_itoQuadVar_le hc hHp_loc hQM
  have hts_real : (t : ℝ) ≤ (s : ℝ) := NNReal.coe_le_coe.mpr hts
  obtain ⟨Zpred, hZpred, hindZ⟩ :=
    hZp_mart.1.stronglyAdapted.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
      ((hW.ae_continuous_stochasticExp hc hHp_loc).mono fun _ hω ↦ hω.isLeftContinuous)
  have hZpred_meas : Measurable (fun q : ℝ × Ω ↦ Zpred q.1.toNNReal q.2) :=
    ((hZpred.mono ℱ.predictable_le_prod).measurable.comp
      ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd))
  let μR : Measure ℝ := volume.restrict (Ioc (t : ℝ) (s : ℝ))
  let PA : Measure Ω := P.restrict A
  have hPA_fin : IsFiniteMeasure PA := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (subset_univ A)).trans_lt (measure_lt_top P univ)⟩
  have hf_meas : Measurable (fun q : ℝ × Ω ↦ w q.1 * Zpred q.1.toNNReal q.2) :=
    (hw_meas.comp measurable_fst).mul hZpred_meas
  have habs_le_sq (y : ℝ) : |y| ≤ 1 + y ^ 2 := by
    nlinarith [sq_nonneg (|y| - 1), sq_abs y]
  have hf_int : Integrable (fun q : ℝ × Ω ↦ w q.1 * Zpred q.1.toNNReal q.2) (μR.prod PA) := by
    rw [integrable_prod_iff hf_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · refine .of_forall fun r ↦ ?_
      have hZp_r_int : Integrable (fun ω ↦ w r * Zp r.toNNReal ω) PA :=
        ((hZp_mart.1.integrable r.toNNReal).restrict).const_mul (w r)
      refine hZp_r_int.congr ?_
      filter_upwards [ae_restrict_of_ae hindZ] with ω hω
      simp only [Zp, hω r.toNNReal]
    · have hdom_aem : AEStronglyMeasurable
          (fun r : ℝ ↦ ∫ ω, ‖w r * Zpred r.toNNReal ω‖ ∂PA) μR :=
        hf_meas.aestronglyMeasurable.norm.integral_prod_right'
      refine Integrable.mono' (integrable_const (Cw * (1 + Real.exp M)))
        hdom_aem ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hw_bdd] with r hwr
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hcongr_norm : (fun ω ↦ ‖w r * Zpred r.toNNReal ω‖) =ᵐ[PA]
          fun ω ↦ |w r| * |Zp r.toNNReal ω| := by
        filter_upwards [ae_restrict_of_ae hindZ] with ω hω
        simp only [Real.norm_eq_abs, Zp, hω r.toNNReal, abs_mul]
      rw [integral_congr_ae hcongr_norm, integral_const_mul]
      have h2 : ∫ ω, |Zp r.toNNReal ω| ∂PA ≤ 1 + Real.exp M := by
        have hmem2 := (hW.memLp_stochasticExp_of_itoQuadVar_le hc hHp_loc (T := r.toNNReal)
          (M := M) (hQM r.toNNReal) (by norm_num : (1 : ℝ) ≤ 2)).1
        rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num] at hmem2
        have hsqP : Integrable (fun ω ↦ Zp r.toNNReal ω ^ 2) P := hmem2.integrable_sq
        have hle_P : ∫ ω, |Zp r.toNNReal ω| ∂PA ≤ ∫ ω, (1 + Zp r.toNNReal ω ^ 2) ∂P := by
          calc ∫ ω, |Zp r.toNNReal ω| ∂PA
              ≤ ∫ ω, (1 + Zp r.toNNReal ω ^ 2) ∂PA :=
                integral_mono_ae ((hZp_mart.1.integrable r.toNNReal).norm.restrict)
                  ((integrable_const 1).add hsqP.restrict) (.of_forall fun ω ↦ habs_le_sq _)
            _ ≤ ∫ ω, (1 + Zp r.toNNReal ω ^ 2) ∂P :=
                setIntegral_le_integral ((integrable_const 1).add hsqP)
                  (.of_forall fun ω ↦ by positivity)
        rw [integral_add (integrable_const 1) hsqP, integral_const, Measure.real,
          measure_univ, ENNReal.toReal_one, one_smul] at hle_P
        linarith [hZp_mart.2.2 r.toNNReal]
      exact mul_le_mul hwr h2 (integral_nonneg fun _ ↦ abs_nonneg _) hCw0
  have h_ae_omega : ∀ᵐ ω ∂PA,
      (∫ r in (t : ℝ)..(s : ℝ), w r * Zp r.toNNReal ω) =
        ∫ r in (t : ℝ)..(s : ℝ), w r * Zpred r.toNNReal ω := by
    filter_upwards [ae_restrict_of_ae hindZ] with ω hω
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    simp only [Zp, hω r.toNNReal]
  rw [integral_congr_ae h_ae_omega]
  simp_rw [intervalIntegral.integral_of_le hts_real]
  change ∫ ω, (∫ r, w r * Zpred r.toNNReal ω ∂μR) ∂PA = _
  rw [← integral_prod_symm _ hf_int, integral_prod _ hf_int]
  have hcongr : (fun r : ℝ ↦ ∫ ω, w r * Zpred r.toNNReal ω ∂PA) =ᵐ[μR]
      fun r : ℝ ↦ w r * ∫ ω, Zp t ω ∂PA := by
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun r hr ↦ ?_)
    dsimp only
    have htr : t ≤ r.toNNReal :=
      (Real.le_toNNReal_iff_coe_le (t.coe_nonneg.trans hr.1.le)).mpr hr.1.le
    have h_r : (∫ ω, w r * Zpred r.toNNReal ω ∂PA) = w r * ∫ ω, Zp r.toNNReal ω ∂PA := by
      have hc1 : (fun ω ↦ w r * Zpred r.toNNReal ω) =ᵐ[PA] fun ω ↦ w r * Zp r.toNNReal ω := by
        filter_upwards [ae_restrict_of_ae hindZ] with ω hω
        simp only [Zp, hω r.toNNReal]
      rw [integral_congr_ae hc1, integral_const_mul]
    rw [h_r]
    congr 1
    exact (hZp_mart.1.setIntegral_eq htr hA).symm
  rw [integral_congr_ae hcongr, integral_mul_const]

/-- **BSDE conditional expectation verification (`Proposition 2.1`, eq. (2.7),
eq. (2.3))**: for `t₀ ≤ t ≤ s ≤ T`, `0 < x`, and `IsValueOdeSol mkt pref π c i t₀ θ`,
`Y_i(t) = P[∫_t^s g_i(c_i(r) X(r), Y_i(r)) dr + Y_i(s) | ℱ t]` almost surely under `P`. -/
theorem recursiveUtility_bsde_condExp {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (mkt : MarketParams) (pref : CoalitionParams N) {π c : Fin N → ℝ≥0 → ℝ}
    (hadm : IsAdmissibleStrategy N mkt.T π c) {t₀ t s : ℝ≥0} (ht₀t : t₀ ≤ t) (hts : t ≤ s)
    (hsT : s ≤ mkt.T) {x : ℝ} (hx : 0 < x) {θ : ℝ → ℝ} (i : Fin N)
    (hθ : IsValueOdeSol mkt pref π c i t₀ θ) :
    P[fun ω ↦
      (∫ r in (t : ℝ)..(s : ℝ),
        epsteinZinAggregator pref.gamma pref.alpha (pref.rho i)
          (c i r.toNNReal * wealthProcess hW mkt π c t₀ x r.toNNReal ω)
          (recursiveUtilityProcess hW mkt pref π c t₀ x θ i r.toNNReal ω)) +
      recursiveUtilityProcess hW mkt pref π c t₀ x θ i s ω | ℱ t] =ᵐ[P]
    recursiveUtilityProcess hW mkt pref π c t₀ x θ i t := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨K, hK0, _, hHq, hH_bi⟩ :=
    exists_bound_and_brownianIntegrable_shiftedVolatility (ℱ := ℱ) (P := P) mkt hadm t₀
  obtain ⟨K₀, hK₀0, hK₀⟩ := exists_bound_portfolio_coeffs mkt hadm
  have hK₀_all := (ae_restrict_iff' measurableSet_Icc).mp hK₀
  obtain ⟨K_d, K_c, hKd0, hKc0, hcoeff⟩ := exists_bound_valueOdeCoeffs mkt pref hadm i
  have hcoeff_all := (ae_restrict_iff' measurableSet_Icc).mp hcoeff
  let H : ℝ≥0 → Ω → ℝ := shiftedVolatilityProcess mkt π t₀
  let p : ℝ := 1 - pref.gamma
  have hp_pos : 0 < p := pref.one_sub_gamma_pos
  let Hp : ℝ≥0 → Ω → ℝ := fun u ω' ↦ p * H u ω'
  have hHp_bi : BrownianIntegrable ℱ P Hp := hH_bi.const_mul p
  have hHp_loc := hHp_bi.locallyBrownianIntegrable
  have hHp_qv : ∀ u : ℝ≥0, ∀ᵐ ω ∂P,
      itoQuadVar Hp u ω ≤ (p * K) ^ 2 * (mkt.T : ℝ) :=
    fun u ↦ .of_forall fun ω ↦ itoQuadVar_const_mul_le hHq p u ω
  let Zp : ℝ≥0 → Ω → ℝ := hW.stochasticExp Hp
  have hZp_mart := hW.martingale_stochasticExp_of_itoQuadVar_le hc hHp_loc hHp_qv
  let a₀ : ℝ → ℝ := fun r ↦ p * (portfolioDrift mkt π c r.toNNReal -
    (pref.gamma / 2) * (portfolioVolatility mkt π r.toNNReal) ^ 2)
  have ha₀_meas : Measurable a₀ :=
    measurable_const.mul ((measurable_portfolioDrift mkt hadm |>.comp
      continuous_real_toNNReal.measurable).sub (measurable_const.mul
      (((measurable_portfolioVolatility mkt hadm).comp
        continuous_real_toNNReal.measurable).pow_const 2)))
  have ha₀_bdd : ∀ᵐ r : ℝ, r ∈ Icc (0 : ℝ) (mkt.T : ℝ) →
      |a₀ r| ≤ p * (K₀ + (pref.gamma / 2) * K₀ ^ 2) := by
    filter_upwards [hK₀_all] with r hKr hr
    have hKr' := hKr hr
    dsimp [a₀]
    rw [abs_mul, abs_of_pos hp_pos]
    refine mul_le_mul_of_nonneg_left ?_ hp_pos.le
    calc |portfolioDrift mkt π c r.toNNReal -
            (pref.gamma / 2) * (portfolioVolatility mkt π r.toNNReal) ^ 2|
        ≤ |portfolioDrift mkt π c r.toNNReal| +
            |(pref.gamma / 2) * (portfolioVolatility mkt π r.toNNReal) ^ 2| := abs_sub _ _
      _ = |portfolioDrift mkt π c r.toNNReal| +
            (pref.gamma / 2) * (portfolioVolatility mkt π r.toNNReal) ^ 2 := by
          rw [abs_mul, abs_of_nonneg (div_nonneg pref.gamma_pos.le zero_le_two),
            abs_of_nonneg (sq_nonneg (portfolioVolatility mkt π r.toNNReal))]
      _ ≤ K₀ + (pref.gamma / 2) * K₀ ^ 2 := by
          have hσ2 : (portfolioVolatility mkt π r.toNNReal) ^ 2 ≤ K₀ ^ 2 :=
            sq_le_sq.mpr (by rw [abs_of_nonneg hK₀0]; exact hKr'.2)
          have hγ0 : 0 ≤ pref.gamma := pref.gamma_pos.le
          nlinarith [hKr'.1]
  have ht₀T : (t₀ : ℝ) ≤ (mkt.T : ℝ) := NNReal.coe_le_coe.mpr (ht₀t.trans (hts.trans hsT))
  have ha₀_int : IntegrableOn a₀ (Icc (t₀ : ℝ) (mkt.T : ℝ)) volume := by
    refine ((integrableOn_const (by simp) :
        IntegrableOn (fun _ : ℝ ↦ p * (K₀ + (pref.gamma / 2) * K₀ ^ 2))
          (Icc (t₀ : ℝ) (mkt.T : ℝ)) volume)).mono' ha₀_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae ha₀_bdd] with r hr hbr
    exact hbr ⟨t₀.coe_nonneg.trans hr.1, hr.2⟩
  let Ef : ℝ → ℝ := fun r ↦ Real.exp (∫ u in (t₀ : ℝ)..r, a₀ u)
  let Di : ℝ → ℝ := fun r ↦ (θ r / p) * x ^ p * Ef r
  have hY_fact : ∀ u ∈ Icc t₀ mkt.T,
      recursiveUtilityProcess hW mkt pref π c t₀ x θ i u =ᵐ[P] fun ω ↦ Di (u : ℝ) * Zp u ω := by
    intro u hu
    filter_upwards [wealthProcess_rpow_eq_ae hW hc mkt pref hadm hu.1 hu.2 hx] with ω hXr
    unfold recursiveUtilityProcess
    rw [hXr]
    dsimp only [Di, Ef, a₀, Zp, Hp, H, p]
    rw [intervalIntegral.integral_const_mul]
    ring
  have hts_real : (t : ℝ) ≤ (s : ℝ) := NNReal.coe_le_coe.mpr hts
  have hsT_real : (s : ℝ) ≤ (mkt.T : ℝ) := NNReal.coe_le_coe.mpr hsT
  have ht₀t_real : (t₀ : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr ht₀t
  have hsub_ts : Icc (t : ℝ) (s : ℝ) ⊆ Icc (t₀ : ℝ) (mkt.T : ℝ) :=
    Icc_subset_Icc ht₀t_real hsT_real
  let q : ℝ := valueOdeExponent pref
  obtain ⟨Mθ, hMθ⟩ := isCompact_Icc.exists_bound_of_continuousOn hθ.1
  obtain ⟨r_min, hr_min_mem, hr_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨(t₀ : ℝ), left_mem_Icc.mpr ht₀T⟩ hθ.1
  let δ₀ : ℝ := θ r_min
  have hδ₀ : 0 < δ₀ := hθ.2.2.1 r_min hr_min_mem
  let C_pow : ℝ := max ((max Mθ 0) ^ q) (δ₀ ^ q)
  have hθ_pow_le : ∀ r ∈ Icc (t₀ : ℝ) (mkt.T : ℝ), (θ r) ^ q ≤ C_pow := by
    intro r hr
    have hθpos : 0 < θ r := hθ.2.2.1 r hr
    have hθ_le_M : θ r ≤ max Mθ 0 :=
      (le_abs_self (θ r)).trans
        ((Real.norm_eq_abs (θ r)).symm ▸ (hMθ r hr).trans (le_max_left Mθ 0))
    by_cases hq0 : 0 ≤ q
    · exact (Real.rpow_le_rpow hθpos.le hθ_le_M hq0).trans (le_max_left _ _)
    · push Not at hq0
      exact (Real.rpow_le_rpow_of_nonpos hδ₀ (hr_min hr) hq0.le).trans (le_max_right _ _)
  let C_rhs : ℝ := K_d * max Mθ 0 + K_c * C_pow
  have hCrhs0 : 0 ≤ C_rhs := by
    have : 0 ≤ C_pow := (Real.rpow_nonneg hδ₀.le q).trans (le_max_right _ _)
    positivity
  have hθ_aem : AEStronglyMeasurable θ (volume.restrict (Icc (t₀ : ℝ) (mkt.T : ℝ))) :=
    hθ.1.aestronglyMeasurable measurableSet_Icc
  have hrhs_aem : AEStronglyMeasurable (fun r ↦ valueOdeRhs mkt pref π c i r (θ r))
      (volume.restrict (Icc (t₀ : ℝ) (mkt.T : ℝ))) := by
    have ha_m : Measurable (fun r : ℝ ↦ valueOdeDrift mkt pref π c i r.toNNReal) :=
      (measurable_valueOdeDrift mkt pref hadm i).comp continuous_real_toNNReal.measurable
    have hb_m : Measurable (fun r : ℝ ↦ valueOdeConsCoeff pref c i r.toNNReal) :=
      (measurable_valueOdeConsCoeff mkt pref hadm i).comp continuous_real_toNNReal.measurable
    have hpow_m : AEStronglyMeasurable (fun r : ℝ ↦ (θ r) ^ q)
        (volume.restrict (Icc (t₀ : ℝ) (mkt.T : ℝ))) :=
      (hθ.1.rpow_const fun r hr ↦ Or.inl (hθ.2.2.1 r hr).ne').aestronglyMeasurable measurableSet_Icc
    exact ((ha_m.aestronglyMeasurable.mul hθ_aem).add (hb_m.aestronglyMeasurable.mul hpow_m)).neg
  have hrhs_bdd : ∀ᵐ r ∂(volume.restrict (Icc (t₀ : ℝ) (mkt.T : ℝ))),
      |valueOdeRhs mkt pref π c i r (θ r)| ≤ C_rhs := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hcoeff_all] with r hr hcr
    have hcr' := hcr ⟨t₀.coe_nonneg.trans hr.1, hr.2⟩
    have hθpos : 0 < θ r := hθ.2.2.1 r hr
    have hθ_le_M : θ r ≤ max Mθ 0 :=
      (le_abs_self (θ r)).trans
        ((Real.norm_eq_abs (θ r)).symm ▸ (hMθ r hr).trans (le_max_left Mθ 0))
    dsimp only [C_rhs]
    rw [valueOdeRhs_def, abs_neg]
    calc |valueOdeDrift mkt pref π c i r.toNNReal * θ r +
            valueOdeConsCoeff pref c i r.toNNReal * (θ r) ^ q|
        ≤ |valueOdeDrift mkt pref π c i r.toNNReal * θ r| +
            |valueOdeConsCoeff pref c i r.toNNReal * (θ r) ^ q| := abs_add_le _ _
      _ = |valueOdeDrift mkt pref π c i r.toNNReal| * θ r +
            valueOdeConsCoeff pref c i r.toNNReal * (θ r) ^ q := by
          rw [abs_mul, abs_of_pos hθpos, abs_mul,
            abs_of_nonneg hcr'.2.1,
            abs_of_nonneg (Real.rpow_nonneg hθpos.le _)]
      _ ≤ K_d * max Mθ 0 + K_c * C_pow := by
          gcongr
          · exact hcr'.1
          · exact hcr'.2.2
          · exact hθ_pow_le r hr
  have hrhs_int_all : IntervalIntegrable (fun r ↦ valueOdeRhs mkt pref π c i r (θ r))
      volume (t₀ : ℝ) (mkt.T : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht₀T]
    exact ((integrableOn_const (by simp) :
        IntegrableOn (fun _ : ℝ ↦ C_rhs) (Icc (t₀ : ℝ) (mkt.T : ℝ)) volume)).mono'
      hrhs_aem hrhs_bdd
  have hrhs_int_on : IntegrableOn (fun r ↦ valueOdeRhs mkt pref π c i r (θ r))
      (Icc (t : ℝ) (s : ℝ)) volume :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₀T).mp hrhs_int_all).mono_set hsub_ts
  have hθ_fwd : ∀ r ∈ Icc (t : ℝ) (s : ℝ),
      θ r = θ (t : ℝ) + ∫ u in (t : ℝ)..r, valueOdeRhs mkt pref π c i u (θ u) := by
    intro r hr
    have ht_mem : (t : ℝ) ∈ Icc (t₀ : ℝ) (mkt.T : ℝ) := ⟨ht₀t_real, hts_real.trans hsT_real⟩
    have hr_mem : r ∈ Icc (t₀ : ℝ) (mkt.T : ℝ) := hsub_ts hr
    have h1 := hθ.2.2.2 (t : ℝ) ht_mem
    have h2 := hθ.2.2.2 r hr_mem
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hrhs_int_all.mono_set (by
        rw [Set.uIcc_of_le hr.1, Set.uIcc_of_le ht₀T]
        exact Icc_subset_Icc ht₀t_real (hr.2.trans hsT_real)))
      (hrhs_int_all.mono_set (by
        rw [Set.uIcc_of_le (hr.2.trans hsT_real), Set.uIcc_of_le ht₀T]
        exact Icc_subset_Icc_left (ht₀t_real.trans hr.1)))
    linarith
  obtain ⟨hθ_ac, hθ_deriv⟩ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hts_real hrhs_int_on).mpr hθ_fwd
  have ha₀_int_all : IntervalIntegrable a₀ volume (t₀ : ℝ) (mkt.T : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀T).mpr ha₀_int
  have hEf_ac : AbsolutelyContinuousOnInterval Ef (t : ℝ) (s : ℝ) := by
    have hprim :=
      IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral' ha₀_int_all
        (left_mem_uIcc (a := (t₀ : ℝ)) (b := (mkt.T : ℝ)))
    have hexp_ac := hprim.comp_of_contDiffAt (φ := Real.exp)
      fun _ _ ↦ Real.contDiff_exp.contDiffAt
    refine hexp_ac.mono ?_
    rw [Set.uIcc_of_le hts_real, Set.uIcc_of_le ht₀T]
    exact hsub_ts
  have hEf_deriv : ∀ᵐ r ∂volume.restrict (Icc (t : ℝ) (s : ℝ)), HasDerivAt Ef (a₀ r * Ef r) r := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hne1 : ∀ᵐ r : ℝ, r ≠ (t₀ : ℝ) := by simp [ae_iff, measure_singleton]
    have hne2 : ∀ᵐ r : ℝ, r ≠ (mkt.T : ℝ) := by simp [ae_iff, measure_singleton]
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral ha₀_int_all, hne1, hne2] with
      r hdr _ _ hr
    have hdr' := hdr (by rw [Set.uIcc_of_le ht₀T]; exact hsub_ts hr) (t₀ : ℝ) left_mem_uIcc
    exact (hdr'.exp).congr_deriv (by dsimp [Ef]; ring)
  let dDi : ℝ → ℝ := fun r ↦ ((valueOdeRhs mkt pref π c i r (θ r) + a₀ r * θ r) / p) * x ^ p * Ef r
  have hDi_ac : AbsolutelyContinuousOnInterval Di (t : ℝ) (s : ℝ) := by
    have hDi_eq : Di = fun r ↦ ((p⁻¹ * x ^ p) * θ r) * Ef r := by
      ext r; dsimp only [Di]; ring
    rw [hDi_eq]
    exact ((LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval.mul hθ_ac).mul
      hEf_ac
  have hDi_deriv : ∀ᵐ r ∂volume.restrict (Icc (t : ℝ) (s : ℝ)), HasDerivAt Di (dDi r) r := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hθ_deriv,
      (ae_restrict_iff' measurableSet_Icc).mp hEf_deriv] with r hdθ hdEf hr
    exact (((hdθ hr).div_const p).mul_const (x ^ p)).mul (hdEf hr) |>.congr_deriv
      (by dsimp [Di, dDi]; ring)
  have hDi_ftc : ∫ r in (t : ℝ)..(s : ℝ), dDi r = Di (s : ℝ) - Di (t : ℝ) := by
    have hsub_deriv := AbsolutelyContinuousOnInterval.integral_deriv_eq_sub hDi_ac
    rw [← hsub_deriv, intervalIntegral.integral_of_le hts_real,
      intervalIntegral.integral_of_le hts_real]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hDi_deriv] with r hdr hr
    exact (hdr (Ioc_subset_Icc_self hr)).deriv.symm
  have hdDi_eq : ∀ r ∈ Icc (t : ℝ) (s : ℝ),
      dDi r = -((pref.alpha⁻¹ *
        ((θ r) ^ q * (c i r.toNNReal) ^ pref.alpha - pref.rho i * θ r)) * x ^ p * Ef r) := by
    intro r _
    have h1γ : 1 - pref.gamma ≠ 0 := hp_pos.ne'
    have hα_ne : pref.alpha ≠ 0 := pref.alpha_pos.ne'
    have hq_eq : q = valueOdeExponent pref := rfl
    dsimp only [dDi, a₀, p]
    rw [hq_eq, valueOdeRhs_def, valueOdeDrift_def, valueOdeConsCoeff_def]
    field_simp
    ring
  let w : ℝ → ℝ := (Icc (t : ℝ) (s : ℝ)).indicator (fun r ↦ -dDi r)
  have hw_meas : Measurable w := by
    have hθ_ind : Measurable ((Icc (t : ℝ) (s : ℝ)).indicator θ) :=
      measurable_indicator_of_continuousOn (hθ.1.mono hsub_ts)
    have hEf_contOn : ContinuousOn Ef (Icc (t : ℝ) (s : ℝ)) := by
      have h1 := hEf_ac.continuousOn
      rwa [Set.uIcc_of_le hts_real] at h1
    have hEf_ind : Measurable ((Icc (t : ℝ) (s : ℝ)).indicator Ef) :=
      measurable_indicator_of_continuousOn hEf_contOn
    let hd_fn : ℝ → ℝ := fun r : ℝ ↦ valueOdeDrift mkt pref π c i r.toNNReal
    let hc_fn : ℝ → ℝ := fun r : ℝ ↦ valueOdeConsCoeff pref c i r.toNNReal
    have hd_meas : Measurable hd_fn :=
      (measurable_valueOdeDrift mkt pref hadm i).comp continuous_real_toNNReal.measurable
    have hc_meas : Measurable hc_fn :=
      (measurable_valueOdeConsCoeff mkt pref hadm i).comp continuous_real_toNNReal.measurable
    let w₀ : ℝ → ℝ := fun r ↦
      -((( -(hd_fn r * (Icc (t : ℝ) (s : ℝ)).indicator θ r +
            hc_fn r * ((Icc (t : ℝ) (s : ℝ)).indicator θ r) ^ q) +
          a₀ r * (Icc (t : ℝ) (s : ℝ)).indicator θ r) / p) * x ^ p *
        (Icc (t : ℝ) (s : ℝ)).indicator Ef r)
    have hw₀_meas : Measurable w₀ :=
      ((((((hd_meas.mul hθ_ind).add (hc_meas.mul (hθ_ind.pow_const q))).neg.add
        (ha₀_meas.mul hθ_ind)).div_const p).mul_const (x ^ p)).mul hEf_ind).neg
    have heq : w = (Icc (t : ℝ) (s : ℝ)).indicator w₀ := by
      ext r
      by_cases hr : r ∈ Icc (t : ℝ) (s : ℝ)
      · simp only [w, w₀, dDi, hd_fn, hc_fn, q, Set.indicator_of_mem hr, valueOdeRhs_def]
      · simp [w, hr]
    rw [heq]
    exact hw₀_meas.indicator measurableSet_Icc
  have hEf_contOn : ContinuousOn Ef (Icc (t : ℝ) (s : ℝ)) := by
    have h1 := hEf_ac.continuousOn
    rwa [Set.uIcc_of_le hts_real] at h1
  obtain ⟨MEf, hMEf⟩ := isCompact_Icc.exists_bound_of_continuousOn hEf_contOn
  let Cw : ℝ := ((C_rhs + (p * (K₀ + (pref.gamma / 2) * K₀ ^ 2)) * max Mθ 0) / p) *
    (x ^ p) * max MEf 0
  have hCw0 : 0 ≤ Cw := by
    have : 0 ≤ x ^ p := Real.rpow_nonneg hx.le p
    have : 0 ≤ max MEf 0 := le_max_right MEf 0
    have : 0 ≤ pref.gamma := pref.gamma_pos.le
    positivity
  have hw_bdd : ∀ᵐ r ∂(volume.restrict (Icc (t : ℝ) (s : ℝ))), |w r| ≤ Cw := by
    have hrhs_all := (ae_restrict_iff' measurableSet_Icc).mp hrhs_bdd
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hrhs_all,
      ae_restrict_of_ae ha₀_bdd] with r hr hrb hab
    simp only [w, Set.indicator_of_mem hr, abs_neg]
    dsimp only [dDi, Cw]
    rw [abs_mul, abs_mul, abs_div, abs_of_pos hp_pos,
      abs_of_nonneg (Real.rpow_nonneg hx.le p),
      abs_of_nonneg (Real.exp_pos _).le]
    have hxp0 : 0 ≤ x ^ p := Real.rpow_nonneg hx.le p
    have hMEf0 : 0 ≤ max MEf 0 := le_max_right MEf 0
    have hγ0 : 0 ≤ pref.gamma := pref.gamma_pos.le
    refine mul_le_mul (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right ?_ hp_pos.le) hxp0)
      ((le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ (hMEf r hr).trans (le_max_left MEf 0)))
      (Real.exp_pos _).le (by positivity)
    have hθ_le_M : θ r ≤ max Mθ 0 :=
      (le_abs_self (θ r)).trans
        ((Real.norm_eq_abs (θ r)).symm ▸ (hMθ r (hsub_ts hr)).trans (le_max_left Mθ 0))
    calc |valueOdeRhs mkt pref π c i r (θ r) + a₀ r * θ r|
        ≤ |valueOdeRhs mkt pref π c i r (θ r)| + |a₀ r * θ r| := abs_add_le _ _
      _ = |valueOdeRhs mkt pref π c i r (θ r)| + |a₀ r| * θ r := by
          rw [abs_mul, abs_of_pos (hθ.2.2.1 r (hsub_ts hr))]
      _ ≤ C_rhs + (p * (K₀ + (pref.gamma / 2) * K₀ ^ 2)) * max Mθ 0 :=
          add_le_add (hrb (hsub_ts hr))
            (mul_le_mul (hab ⟨t₀.coe_nonneg.trans (hsub_ts hr).1, (hsub_ts hr).2⟩)
              hθ_le_M (hθ.2.2.1 r (hsub_ts hr)).le (by positivity))
  have hg_id : ∀ r ∈ Icc (t : ℝ) (s : ℝ),
      (fun ω ↦ epsteinZinAggregator pref.gamma pref.alpha (pref.rho i)
        (c i r.toNNReal * wealthProcess hW mkt π c t₀ x r.toNNReal ω)
        (recursiveUtilityProcess hW mkt pref π c t₀ x θ i r.toNNReal ω)) =ᵐ[P]
      fun ω ↦ w r * Zp r.toNNReal ω := by
    intro r hr
    have hr_mem : r.toNNReal ∈ Icc t₀ mkt.T :=
      ⟨(Real.le_toNNReal_iff_coe_le (t.coe_nonneg.trans hr.1)).mpr (ht₀t_real.trans hr.1),
       Real.toNNReal_le_iff_le_coe.mpr (hr.2.trans hsT_real)⟩
    have hr_nn : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r (t.coe_nonneg.trans hr.1)
    filter_upwards [wealthProcess_rpow_eq_ae hW hc mkt pref hadm hr_mem.1 hr_mem.2 hx,
      (hY_fact r.toNNReal hr_mem).mono fun ω h ↦ by simpa [hr_nn] using h] with ω hXr hYr
    have hXpos : 0 < wealthProcess hW mkt π c t₀ x r.toNNReal ω :=
      wealthProcess_pos hW mkt π c t₀ hx r.toNNReal ω
    have hθr_pos : 0 < θ r := hθ.2.2.1 r (hsub_ts hr)
    have h1γY : (1 - pref.gamma) *
        recursiveUtilityProcess hW mkt pref π c t₀ x θ i r.toNNReal ω =
        θ r * (wealthProcess hW mkt π c t₀ x r.toNNReal ω) ^ p := by
      have hp_ne : 1 - pref.gamma ≠ 0 := hp_pos.ne'
      dsimp only [recursiveUtilityProcess, p]
      rw [hr_nn]
      field_simp
    have hexp_q : 1 - pref.alpha / (1 - pref.gamma) = valueOdeExponent pref := by
      have h1γ : 1 - pref.gamma ≠ 0 := hp_pos.ne'
      rw [valueOdeExponent_def]
      field_simp
    have hpow1 : ((1 - pref.gamma) *
        recursiveUtilityProcess hW mkt pref π c t₀ x θ i r.toNNReal ω) ^ (1 - pref.alpha / p) =
        (θ r) ^ q * ((wealthProcess hW mkt π c t₀ x r.toNNReal ω) ^ p) ^ (1 - pref.alpha / p) := by
      rw [h1γY, Real.mul_rpow hθr_pos.le (Real.rpow_nonneg hXpos.le _)]
      dsimp only [q, p]
      rw [hexp_q]
    have hpow2 : ((1 - pref.gamma) *
        recursiveUtilityProcess hW mkt pref π c t₀ x θ i r.toNNReal ω) ^ (pref.alpha / p) =
        (θ r) ^ (pref.alpha / p) *
          ((wealthProcess hW mkt π c t₀ x r.toNNReal ω) ^ p) ^ (pref.alpha / p) := by
      rw [h1γY, Real.mul_rpow hθr_pos.le (Real.rpow_nonneg hXpos.le _)]
    have hpowc : (c i r.toNNReal * wealthProcess hW mkt π c t₀ x r.toNNReal ω) ^ pref.alpha =
        (c i r.toNNReal) ^ pref.alpha *
          ((wealthProcess hW mkt π c t₀ x r.toNNReal ω) ^ p) ^ (pref.alpha / p) := by
      have hp_ne : p ≠ 0 := hp_pos.ne'
      rw [Real.mul_rpow ((hadm.2 i).2.1 r.toNNReal hr_mem.2) hXpos.le,
        ← Real.rpow_mul hXpos.le, mul_div_cancel₀ _ hp_ne]
    have hq_add : q + pref.alpha / p = 1 := by
      have hp_ne : 1 - pref.gamma ≠ 0 := hp_pos.ne'
      dsimp only [q, p]
      rw [valueOdeExponent_def]
      field_simp
      ring
    have hθ_prod : (θ r) ^ q * (θ r) ^ (pref.alpha / p) = θ r := by
      rw [← Real.rpow_add hθr_pos, hq_add, Real.rpow_one]
    have hX_prod : ((wealthProcess hW mkt π c t₀ x r.toNNReal ω) ^ p) ^ (1 - pref.alpha / p) *
        ((wealthProcess hW mkt π c t₀ x r.toNNReal ω) ^ p) ^ (pref.alpha / p) =
        (wealthProcess hW mkt π c t₀ x r.toNNReal ω) ^ p := by
      rw [← Real.rpow_add (Real.rpow_pos_of_pos hXpos _), sub_add_cancel, Real.rpow_one]
    have hXr_eq : (wealthProcess hW mkt π c t₀ x r.toNNReal ω) ^ p =
        x ^ p * Ef r * Zp r.toNNReal ω := by
      simpa only [Ef, a₀, Zp, Hp, H, p, hr_nn, intervalIntegral.integral_const_mul] using hXr
    have hagg : epsteinZinAggregator pref.gamma pref.alpha (pref.rho i)
        (c i r.toNNReal * wealthProcess hW mkt π c t₀ x r.toNNReal ω)
        (recursiveUtilityProcess hW mkt pref π c t₀ x θ i r.toNNReal ω) =
        (pref.alpha⁻¹ * ((θ r) ^ q * (c i r.toNNReal) ^ pref.alpha - pref.rho i * θ r)) *
          (wealthProcess hW mkt π c t₀ x r.toNNReal ω) ^ p := by
      rw [epsteinZinAggregator_def]
      change pref.alpha⁻¹ *
        ((1 - pref.gamma) *
          recursiveUtilityProcess hW mkt pref π c t₀ x θ i r.toNNReal ω) ^ (1 - pref.alpha / p) *
        ((c i r.toNNReal * wealthProcess hW mkt π c t₀ x r.toNNReal ω) ^ pref.alpha -
          pref.rho i * ((1 - pref.gamma) *
            recursiveUtilityProcess hW mkt pref π c t₀ x θ i r.toNNReal ω) ^ (pref.alpha / p)) = _
      rw [hpow1, hpow2, hpowc]
      calc pref.alpha⁻¹ *
            ((θ r) ^ q *
              ((wealthProcess hW mkt π c t₀ x r.toNNReal ω) ^ p) ^ (1 - pref.alpha / p)) *
            ((c i r.toNNReal) ^ pref.alpha *
              ((wealthProcess hW mkt π c t₀ x r.toNNReal ω) ^ p) ^ (pref.alpha / p) -
              pref.rho i * ((θ r) ^ (pref.alpha / p) *
                ((wealthProcess hW mkt π c t₀ x r.toNNReal ω) ^ p) ^ (pref.alpha / p)))
          = pref.alpha⁻¹ *
              ((θ r) ^ q * (c i r.toNNReal) ^ pref.alpha -
                pref.rho i * ((θ r) ^ q * (θ r) ^ (pref.alpha / p))) *
              (((wealthProcess hW mkt π c t₀ x r.toNNReal ω) ^ p) ^ (1 - pref.alpha / p) *
                ((wealthProcess hW mkt π c t₀ x r.toNNReal ω) ^ p) ^ (pref.alpha / p)) := by ring
        _ = (pref.alpha⁻¹ * ((θ r) ^ q * (c i r.toNNReal) ^ pref.alpha - pref.rho i * θ r)) *
              (wealthProcess hW mkt π c t₀ x r.toNNReal ω) ^ p := by
            rw [hθ_prod, hX_prod]
    rw [hagg, hXr_eq]
    simp only [w, Set.indicator_of_mem hr, hdDi_eq r hr, neg_neg]
    ring
  have hH_loc := hH_bi.locallyBrownianIntegrable
  have hY_sm : StronglyMeasurable[ℱ t] (recursiveUtilityProcess hW mkt pref π c t₀ x θ i t) := by
    unfold recursiveUtilityProcess
    have hXt : StronglyMeasurable[ℱ t] (wealthProcess hW mkt π c t₀ x t) := by
      have heq : wealthProcess hW mkt π c t₀ x t =
          fun ω ↦ x * Real.exp (∫ r in (0 : ℝ)..(t : ℝ), shiftedDriftRate mkt π c t₀ r.toNNReal) *
            hW.stochasticExp (shiftedVolatilityProcess mkt π t₀) t ω :=
        funext fun ω ↦ wealthProcess_def hW mkt π c t₀ x t ω
      rw [heq]
      exact stronglyMeasurable_const.mul
        (hW.stronglyAdapted_stochasticExp hH_loc.isStronglyPredictable t)
    exact stronglyMeasurable_const.mul
      ((continuous_id.rpow_const fun _ ↦ Or.inr pref.one_sub_gamma_pos.le).comp_stronglyMeasurable
        hXt)
  have hZH_mart := hW.martingale_stochasticExp_of_itoQuadVar_le hc hH_loc
    (M := K ^ 2 * (mkt.T : ℝ)) fun u ↦ .of_forall fun ω ↦
      (hHq u ω).trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (min_le_right u mkt.T))
        (sq_nonneg K))
  obtain ⟨ZH_pred, hZH_pred, hind_ZH⟩ :=
    hZH_mart.1.stronglyAdapted.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
      ((hW.ae_continuous_stochasticExp hc hH_loc).mono fun _ hω ↦ hω.isLeftContinuous)
  obtain ⟨Zp_pred, hZp_pred, hind_Zp⟩ :=
    hZp_mart.1.stronglyAdapted.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
      ((hW.ae_continuous_stochasticExp hc hHp_loc).mono fun _ hω ↦ hω.isLeftContinuous)
  let X_pred : ℝ → Ω → ℝ := fun r ω ↦
    x * Real.exp (∫ u in (0 : ℝ)..r, shiftedDriftRate mkt π c t₀ u.toNNReal) *
      ZH_pred r.toNNReal ω
  let Y_pred : ℝ → Ω → ℝ := fun r ω ↦
    ((Icc (t : ℝ) (s : ℝ)).indicator θ r / (1 - pref.gamma)) * (X_pred r ω) ^ (1 - pref.gamma)
  have hX_pred_meas : Measurable (Function.uncurry X_pred) :=
    ((measurable_const.mul (Real.continuous_exp.measurable.comp
      ((continuous_integral_shiftedDriftRate mkt hadm t₀ hK₀0 hK₀).measurable.comp
        measurable_fst)))).mul
      ((hZH_pred.mono ℱ.predictable_le_prod).measurable.comp
        ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd))
  have hθ_ind : Measurable ((Icc (t : ℝ) (s : ℝ)).indicator θ) := by
    have heq_ind : (Icc (t : ℝ) (s : ℝ)).indicator θ =
        fun r : ℝ ↦ if hr : r ∈ Icc (t : ℝ) (s : ℝ) then
          (Icc (t : ℝ) (s : ℝ)).domRestrict θ ⟨r, hr⟩ else 0 := by
      ext r
      dsimp only [Set.indicator, Set.domRestrict]
      split_ifs <;> rfl
    rw [heq_ind]
    exact Measurable.dite (hθ.1.mono hsub_ts).domRestrict.measurable measurable_const
      measurableSet_Icc
  have hY_pred_meas : Measurable (Function.uncurry Y_pred) :=
    ((hθ_ind.comp measurable_fst).div_const (1 - pref.gamma)).mul (hX_pred_meas.pow_const _)
  have hc_m : Measurable (fun q : ℝ × Ω ↦ c i q.1.toNNReal) :=
    ((hadm.2 i).1.comp continuous_real_toNNReal.measurable).comp measurable_fst
  have hL_meas : Measurable (fun q : ℝ × Ω ↦
      epsteinZinAggregator pref.gamma pref.alpha (pref.rho i)
        (c i q.1.toNNReal * X_pred q.1 q.2) (Y_pred q.1 q.2)) :=
    (measurable_const.mul
      ((measurable_const.mul hY_pred_meas).pow_const (1 - pref.alpha / (1 - pref.gamma)))).mul
      (((hc_m.mul hX_pred_meas).pow_const pref.alpha).sub
        (measurable_const.mul ((measurable_const.mul hY_pred_meas).pow_const
          (pref.alpha / (1 - pref.gamma)))))
  have hR_meas : Measurable (fun q : ℝ × Ω ↦ w q.1 * Zp_pred q.1.toNNReal q.2) :=
    (hw_meas.comp measurable_fst).mul
      ((hZp_pred.mono ℱ.predictable_le_prod).measurable.comp
        ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd))
  let μR : Measure ℝ := volume.restrict (Ioc (t : ℝ) (s : ℝ))
  have h_pair : ∀ᵐ q : ℝ × Ω ∂μR.prod P,
      epsteinZinAggregator pref.gamma pref.alpha (pref.rho i)
        (c i q.1.toNNReal * X_pred q.1 q.2) (Y_pred q.1 q.2) =
      w q.1 * Zp_pred q.1.toNNReal q.2 := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hL_meas hR_meas)]
    dsimp only [μR]
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine .of_forall fun r hr ↦ ?_
    have hr_mem : r ∈ Icc (t : ℝ) (s : ℝ) := Ioc_subset_Icc_self hr
    filter_upwards [hg_id r hr_mem, hind_ZH, hind_Zp] with ω hg hZH hZp
    have hX_eq : X_pred r ω = wealthProcess hW mkt π c t₀ x r.toNNReal ω := by
      dsimp only [X_pred]
      rw [wealthProcess_def, Real.coe_toNNReal r (t.coe_nonneg.trans hr.1.le), hZH r.toNNReal]
    have hY_eq : Y_pred r ω =
        recursiveUtilityProcess hW mkt pref π c t₀ x θ i r.toNNReal ω := by
      simp only [Y_pred, recursiveUtilityProcess, Set.indicator_of_mem hr_mem,
        Real.coe_toNNReal r (t.coe_nonneg.trans hr.1.le), hX_eq]
    rw [hX_eq, hY_eq, hZp r.toNNReal]
    exact hg
  have h_pair_swap : ∀ᵐ ω ∂P, ∀ᵐ r ∂μR,
      epsteinZinAggregator pref.gamma pref.alpha (pref.rho i)
        (c i r.toNNReal * X_pred r ω) (Y_pred r ω) =
      w r * Zp_pred r.toNNReal ω := by
    have hswap : ∀ᵐ q : Ω × ℝ ∂P.prod μR,
        epsteinZinAggregator pref.gamma pref.alpha (pref.rho i)
          (c i q.2.toNNReal * X_pred q.2 q.1) (Y_pred q.2 q.1) =
        w q.2 * Zp_pred q.2.toNNReal q.1 := by
      rw [← Measure.prod_swap]
      exact (ae_map_iff measurable_swap.aemeasurable
        (measurableSet_eq_fun (hL_meas.comp measurable_swap) (hR_meas.comp measurable_swap))).mpr
        h_pair
    exact (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (hL_meas.comp measurable_swap) (hR_meas.comp measurable_swap))).mp hswap
  have hint_prod_ae : ∀ᵐ ω ∂P,
      (∫ r in (t : ℝ)..(s : ℝ),
        epsteinZinAggregator pref.gamma pref.alpha (pref.rho i)
          (c i r.toNNReal * wealthProcess hW mkt π c t₀ x r.toNNReal ω)
          (recursiveUtilityProcess hW mkt pref π c t₀ x θ i r.toNNReal ω)) =
      ∫ r in (t : ℝ)..(s : ℝ), w r * Zp r.toNNReal ω := by
    filter_upwards [h_pair_swap, hind_ZH, hind_Zp] with ω hω hZH hZp
    rw [intervalIntegral.integral_of_le hts_real, intervalIntegral.integral_of_le hts_real]
    refine setIntegral_congr_ae measurableSet_Ioc
      (((ae_restrict_iff' measurableSet_Ioc).mp hω).mono fun r hr_eq hr ↦ ?_)
    have hr_mem : r ∈ Icc (t : ℝ) (s : ℝ) := Ioc_subset_Icc_self hr
    have hX_eq : X_pred r ω = wealthProcess hW mkt π c t₀ x r.toNNReal ω := by
      dsimp only [X_pred]
      rw [wealthProcess_def, Real.coe_toNNReal r (t.coe_nonneg.trans hr.1.le), hZH r.toNNReal]
    have hY_eq : Y_pred r ω =
        recursiveUtilityProcess hW mkt pref π c t₀ x θ i r.toNNReal ω := by
      simp only [Y_pred, recursiveUtilityProcess, Set.indicator_of_mem hr_mem,
        Real.coe_toNNReal r (t.coe_nonneg.trans hr.1.le), hX_eq]
    dsimp only [Zp]
    rw [← hX_eq, ← hY_eq, ← hZp r.toNNReal]
    exact hr_eq hr
  have hY_int (u : ℝ≥0) (hu : u ∈ Icc t₀ mkt.T) :
      Integrable (recursiveUtilityProcess hW mkt pref π c t₀ x θ i u) P :=
    ((hZp_mart.1.integrable u).const_mul (Di (u : ℝ))).congr (hY_fact u hu).symm
  have h_ivl_int : Integrable (fun ω ↦ ∫ r in (t : ℝ)..(s : ℝ), w r * Zp r.toNNReal ω) P := by
    have hf_int : Integrable (fun q : ℝ × Ω ↦ w q.1 * Zp_pred q.1.toNNReal q.2) (μR.prod P) := by
      rw [integrable_prod_iff hR_meas.aestronglyMeasurable]
      refine ⟨?_, ?_⟩
      · refine .of_forall fun r ↦ ?_
        have h1 : Integrable (fun ω ↦ w r * Zp r.toNNReal ω) P :=
          (hZp_mart.1.integrable r.toNNReal).const_mul (w r)
        refine h1.congr ?_
        filter_upwards [hind_Zp] with ω hω
        simp only [Zp, hω r.toNNReal]
      · have hdom_aem : AEStronglyMeasurable
            (fun r : ℝ ↦ ∫ ω, ‖w r * Zp_pred r.toNNReal ω‖ ∂P) μR :=
          hR_meas.aestronglyMeasurable.norm.integral_prod_right'
        refine Integrable.mono'
          (integrable_const (Cw * (1 + Real.exp ((p * K) ^ 2 * (mkt.T : ℝ))))) hdom_aem ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hw_bdd] with r hwr
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        have hcongr_norm : (fun ω ↦ ‖w r * Zp_pred r.toNNReal ω‖) =ᵐ[P]
            fun ω ↦ |w r| * |Zp r.toNNReal ω| := by
          filter_upwards [hind_Zp] with ω hω
          simp only [Real.norm_eq_abs, abs_mul, Zp, hω r.toNNReal]
        rw [integral_congr_ae hcongr_norm, integral_const_mul]
        have hmem2 := (hW.memLp_stochasticExp_of_itoQuadVar_le hc hHp_loc (T := r.toNNReal)
          (M := (p * K) ^ 2 * (mkt.T : ℝ)) (hHp_qv r.toNNReal) (by norm_num : (1 : ℝ) ≤ 2)).1
        rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num] at hmem2
        have hsqP : Integrable (fun ω ↦ Zp r.toNNReal ω ^ 2) P := hmem2.integrable_sq
        have habs_le_sq (y : ℝ) : |y| ≤ 1 + y ^ 2 := by
          nlinarith [sq_nonneg (|y| - 1), sq_abs y]
        have h2 : ∫ ω, |Zp r.toNNReal ω| ∂P ≤ 1 + Real.exp ((p * K) ^ 2 * (mkt.T : ℝ)) := by
          have hle_P : ∫ ω, |Zp r.toNNReal ω| ∂P ≤ ∫ ω, (1 + Zp r.toNNReal ω ^ 2) ∂P :=
            integral_mono_ae (hZp_mart.1.integrable r.toNNReal).norm
              ((integrable_const 1).add hsqP) (.of_forall fun ω ↦ habs_le_sq _)
          rw [integral_add (integrable_const 1) hsqP, integral_const, Measure.real,
            measure_univ, ENNReal.toReal_one, one_smul] at hle_P
          linarith [hZp_mart.2.2 r.toNNReal]
        exact mul_le_mul hwr h2 (integral_nonneg fun _ ↦ abs_nonneg _) hCw0
    have h_pred_int :
        Integrable (fun ω ↦ ∫ r in (t : ℝ)..(s : ℝ), w r * Zp_pred r.toNNReal ω) P := by
      simpa only [μR, intervalIntegral.integral_of_le hts_real] using hf_int.integral_prod_right
    refine h_pred_int.congr ?_
    filter_upwards [hind_Zp] with ω hω
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    dsimp only [Zp]
    rw [hω r.toNNReal]
  have hLHS_int : Integrable (fun ω ↦
      (∫ r in (t : ℝ)..(s : ℝ),
        epsteinZinAggregator pref.gamma pref.alpha (pref.rho i)
          (c i r.toNNReal * wealthProcess hW mkt π c t₀ x r.toNNReal ω)
          (recursiveUtilityProcess hW mkt pref π c t₀ x θ i r.toNNReal ω)) +
      recursiveUtilityProcess hW mkt pref π c t₀ x θ i s ω) P :=
    (h_ivl_int.congr (Filter.EventuallyEq.symm hint_prod_ae)).add (hY_int s ⟨ht₀t.trans hts, hsT⟩)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le t) hLHS_int
    (fun A _ _ ↦ (hY_int t ⟨ht₀t, hts.trans hsT⟩).integrableOn) ?_
    hY_sm.aestronglyMeasurable).symm
  intro A hA _
  have hcongr_A : (∫ ω in A,
      ((∫ r in (t : ℝ)..(s : ℝ),
        epsteinZinAggregator pref.gamma pref.alpha (pref.rho i)
          (c i r.toNNReal * wealthProcess hW mkt π c t₀ x r.toNNReal ω)
          (recursiveUtilityProcess hW mkt pref π c t₀ x θ i r.toNNReal ω)) +
      recursiveUtilityProcess hW mkt pref π c t₀ x θ i s ω) ∂P) =
      ∫ ω in A, ((∫ r in (t : ℝ)..(s : ℝ), w r * Zp r.toNNReal ω) + Di (s : ℝ) * Zp s ω) ∂P := by
    refine setIntegral_congr_ae (ℱ.le t A hA) ?_
    filter_upwards [hint_prod_ae, hY_fact s ⟨ht₀t.trans hts, hsT⟩] with ω h1 h2 _
    rw [h1, h2]
  rw [hcongr_A, integral_add h_ivl_int.integrableOn
    ((hZp_mart.1.integrable s).const_mul (Di (s : ℝ))).integrableOn]
  have h1 := setIntegral_intervalIntegral_mul_stochasticExp hW hc hHp_loc hHp_qv
    hts hw_meas hCw0 hw_bdd hA
  have hw_int_eq : (∫ r in (t : ℝ)..(s : ℝ), w r) = Di (t : ℝ) - Di (s : ℝ) := by
    rw [intervalIntegral.integral_of_le hts_real]
    have hcongr_w : (∫ r in Ioc (t : ℝ) (s : ℝ), w r) = ∫ r in Ioc (t : ℝ) (s : ℝ), -dDi r :=
      setIntegral_congr_fun measurableSet_Ioc fun r hr ↦
        Set.indicator_of_mem (Ioc_subset_Icc_self hr) _
    rw [hcongr_w, integral_neg, ← intervalIntegral.integral_of_le hts_real, hDi_ftc]
    ring
  rw [h1, hw_int_eq, integral_const_mul, ← hZp_mart.1.setIntegral_eq hts hA]
  have hYt_eq : (∫ ω in A, recursiveUtilityProcess hW mkt pref π c t₀ x θ i t ω ∂P) =
      Di (t : ℝ) * ∫ ω in A, Zp t ω ∂P := by
    rw [setIntegral_congr_ae (ℱ.le t A hA)
      ((hY_fact t ⟨ht₀t, hts.trans hsT⟩).mono fun _ h _ ↦ h), integral_const_mul]
  rw [hYt_eq]
  ring

/-- **CRRA linear BSDE specialization (eq. (2.4))**: when `α = 1 - γ`, `Y_i` satisfies the
additively separable linear conditional expectation BSDE
`Y_i(t) = P[∫_t^s α⁻¹ ((c_i(r) X(r))^α - ρ_i (1 - γ) Y_i(r)) dr + Y_i(s) | ℱ t]`. -/
theorem recursiveUtility_crra_bsde {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (mkt : MarketParams) (pref : CoalitionParams N) (hcrra : pref.alpha = 1 - pref.gamma)
    {π c : Fin N → ℝ≥0 → ℝ} (hadm : IsAdmissibleStrategy N mkt.T π c) {t₀ t s : ℝ≥0}
    (ht₀t : t₀ ≤ t) (hts : t ≤ s) (hsT : s ≤ mkt.T) {x : ℝ} (hx : 0 < x) {θ : ℝ → ℝ}
    (i : Fin N) (hθ : IsValueOdeSol mkt pref π c i t₀ θ) :
    P[fun ω ↦
      (∫ r in (t : ℝ)..(s : ℝ),
        pref.alpha⁻¹ *
          ((c i r.toNNReal * wealthProcess hW mkt π c t₀ x r.toNNReal ω) ^ pref.alpha -
            pref.rho i * ((1 - pref.gamma) *
              recursiveUtilityProcess hW mkt pref π c t₀ x θ i r.toNNReal ω))) +
      recursiveUtilityProcess hW mkt pref π c t₀ x θ i s ω | ℱ t] =ᵐ[P]
    recursiveUtilityProcess hW mkt pref π c t₀ x θ i t := by
  have hbsde := recursiveUtility_bsde_condExp hW hc mkt pref hadm ht₀t hts hsT hx i hθ
  refine (condExp_congr_ae ?_).trans hbsde
  refine .of_forall fun ω ↦ ?_
  refine congr_arg (· + recursiveUtilityProcess hW mkt pref π c t₀ x θ i s ω) ?_
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  exact (epsteinZinAggregator_crra hcrra pref.gamma_lt_one).symm

/-- **CRRA discounted expected utility reduction (eq. (2.5))**: when `α = 1 - γ`,
the value function `Y_i(t)` equals the standard time-separable discounted CRRA conditional
expectation
`α⁻¹ P[(∫_t^T exp(-ρ_i (r - t)) (c_i(r) X(r))^α dr) + exp(-ρ_i (T - t)) X(T)^α | ℱ t]`. -/
theorem recursiveUtility_crra_reduction {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (mkt : MarketParams) (pref : CoalitionParams N) (hcrra : pref.alpha = 1 - pref.gamma)
    {π c : Fin N → ℝ≥0 → ℝ} (hadm : IsAdmissibleStrategy N mkt.T π c) {t₀ t : ℝ≥0}
    (ht₀t : t₀ ≤ t) (htT : t ≤ mkt.T) {x : ℝ} (hx : 0 < x) {θ : ℝ → ℝ}
    (i : Fin N) (hθ : IsValueOdeSol mkt pref π c i t₀ θ) :
    P[fun ω ↦
      pref.alpha⁻¹ *
        ((∫ r in (t : ℝ)..(mkt.T : ℝ),
          Real.exp (-pref.rho i * (r - (t : ℝ))) *
            (c i r.toNNReal * wealthProcess hW mkt π c t₀ x r.toNNReal ω) ^ pref.alpha) +
        Real.exp (-pref.rho i * ((mkt.T : ℝ) - (t : ℝ))) *
          (wealthProcess hW mkt π c t₀ x mkt.T ω) ^ pref.alpha) | ℱ t] =ᵐ[P]
    recursiveUtilityProcess hW mkt pref π c t₀ x θ i t := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨K, hK0, _, hHq, hH_bi⟩ :=
    exists_bound_and_brownianIntegrable_shiftedVolatility (ℱ := ℱ) (P := P) mkt hadm t₀
  obtain ⟨K₀, hK₀0, hK₀⟩ := exists_bound_portfolio_coeffs mkt hadm
  have hK₀_all := (ae_restrict_iff' measurableSet_Icc).mp hK₀
  obtain ⟨B_c, hBc0, hB⟩ := hadm.exists_uniform_bound
  have hB_all := (ae_restrict_iff' measurableSet_Icc).mp hB
  let H : ℝ≥0 → Ω → ℝ := shiftedVolatilityProcess mkt π t₀
  let p : ℝ := 1 - pref.gamma
  have hp_pos : 0 < p := pref.one_sub_gamma_pos
  have hp_eq : p = pref.alpha := hcrra.symm
  let Hp : ℝ≥0 → Ω → ℝ := fun u ω' ↦ p * H u ω'
  have hHp_bi : BrownianIntegrable ℱ P Hp := hH_bi.const_mul p
  have hHp_loc := hHp_bi.locallyBrownianIntegrable
  have hHp_qv : ∀ u : ℝ≥0, ∀ᵐ ω ∂P,
      itoQuadVar Hp u ω ≤ (p * K) ^ 2 * (mkt.T : ℝ) :=
    fun u ↦ .of_forall fun ω ↦ itoQuadVar_const_mul_le hHq p u ω
  let Zp : ℝ≥0 → Ω → ℝ := hW.stochasticExp Hp
  have hZp_mart := hW.martingale_stochasticExp_of_itoQuadVar_le hc hHp_loc hHp_qv
  let a₀ : ℝ → ℝ := fun r ↦ p * (portfolioDrift mkt π c r.toNNReal -
    (pref.gamma / 2) * (portfolioVolatility mkt π r.toNNReal) ^ 2)
  have ha₀_meas : Measurable a₀ :=
    measurable_const.mul ((measurable_portfolioDrift mkt hadm |>.comp
      continuous_real_toNNReal.measurable).sub (measurable_const.mul
      (((measurable_portfolioVolatility mkt hadm).comp
        continuous_real_toNNReal.measurable).pow_const 2)))
  have ht₀T : (t₀ : ℝ) ≤ (mkt.T : ℝ) := NNReal.coe_le_coe.mpr (ht₀t.trans htT)
  have ha₀_bdd : ∀ᵐ r : ℝ, r ∈ Icc (0 : ℝ) (mkt.T : ℝ) →
      |a₀ r| ≤ p * (K₀ + (pref.gamma / 2) * K₀ ^ 2) := by
    filter_upwards [hK₀_all] with r hKr hr
    have hKr' := hKr hr
    dsimp [a₀]
    rw [abs_mul, abs_of_pos hp_pos]
    refine mul_le_mul_of_nonneg_left ?_ hp_pos.le
    calc |portfolioDrift mkt π c r.toNNReal -
            (pref.gamma / 2) * (portfolioVolatility mkt π r.toNNReal) ^ 2|
        ≤ |portfolioDrift mkt π c r.toNNReal| +
            |(pref.gamma / 2) * (portfolioVolatility mkt π r.toNNReal) ^ 2| := abs_sub _ _
      _ = |portfolioDrift mkt π c r.toNNReal| +
            (pref.gamma / 2) * (portfolioVolatility mkt π r.toNNReal) ^ 2 := by
          rw [abs_mul, abs_of_nonneg (div_nonneg pref.gamma_pos.le zero_le_two),
            abs_of_nonneg (sq_nonneg (portfolioVolatility mkt π r.toNNReal))]
      _ ≤ K₀ + (pref.gamma / 2) * K₀ ^ 2 := by
          have hσ2 : (portfolioVolatility mkt π r.toNNReal) ^ 2 ≤ K₀ ^ 2 :=
            sq_le_sq.mpr (by rw [abs_of_nonneg hK₀0]; exact hKr'.2)
          nlinarith [hKr'.1, hσ2, pref.gamma_pos]
  have ha₀_int : IntegrableOn a₀ (Icc (t₀ : ℝ) (mkt.T : ℝ)) volume := by
    refine ((integrableOn_const (by simp) :
        IntegrableOn (fun _ : ℝ ↦ p * (K₀ + (pref.gamma / 2) * K₀ ^ 2))
          (Icc (t₀ : ℝ) (mkt.T : ℝ)) volume)).mono' ha₀_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae ha₀_bdd] with r hr hbr
    exact hbr ⟨t₀.coe_nonneg.trans hr.1, hr.2⟩
  let Ef : ℝ → ℝ := fun r ↦ Real.exp (∫ u in (t₀ : ℝ)..r, a₀ u)
  let Eρ : ℝ → ℝ := fun r ↦ Real.exp (-pref.rho i * (r - (t : ℝ)))
  let Φ : ℝ → ℝ := fun r ↦ Eρ r * θ r * Ef r
  have htT_real : (t : ℝ) ≤ (mkt.T : ℝ) := NNReal.coe_le_coe.mpr htT
  have ht₀t_real : (t₀ : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr ht₀t
  have hsub_tT : Icc (t : ℝ) (mkt.T : ℝ) ⊆ Icc (t₀ : ℝ) (mkt.T : ℝ) :=
    Icc_subset_Icc_left ht₀t_real
  obtain ⟨K_d, K_c, hKd0, hKc0, hcoeff⟩ := exists_bound_valueOdeCoeffs mkt pref hadm i
  have hcoeff_all := (ae_restrict_iff' measurableSet_Icc).mp hcoeff
  obtain ⟨Mθ, hMθ⟩ := isCompact_Icc.exists_bound_of_continuousOn hθ.1
  have hq0 : valueOdeExponent pref = 0 := by
    have hp_ne : 1 - pref.gamma ≠ 0 := hp_pos.ne'
    rw [valueOdeExponent_def, hcrra]
    field_simp
    ring
  have hrhs_lin : ∀ r ∈ Icc (t₀ : ℝ) (mkt.T : ℝ),
      valueOdeRhs mkt pref π c i r (θ r) =
        -((a₀ r - pref.rho i) * θ r + (c i r.toNNReal) ^ pref.alpha) := by
    intro r _
    have hp_ne : p ≠ 0 := hp_pos.ne'
    have hα_ne : pref.alpha ≠ 0 := pref.alpha_pos.ne'
    have h1γ : 1 - pref.gamma ≠ 0 := pref.one_sub_gamma_pos.ne'
    have hp_val : p = 1 - pref.gamma := rfl
    dsimp only [a₀]
    rw [valueOdeRhs_def, valueOdeDrift_def, valueOdeConsCoeff_def, hq0, Real.rpow_zero, mul_one,
      ← hp_eq, hp_val]
    field_simp
  have hrhs_int_all : IntervalIntegrable (fun r ↦ valueOdeRhs mkt pref π c i r (θ r))
      volume (t₀ : ℝ) (mkt.T : ℝ) := by
    have hsub_uIoc : uIoc (t₀ : ℝ) (mkt.T : ℝ) ⊆ Icc (t₀ : ℝ) (mkt.T : ℝ) :=
      uIoc_subset_uIcc.trans (uIcc_of_le ht₀T).subset
    have hθ_uIoc : ContinuousOn θ (uIoc (t₀ : ℝ) (mkt.T : ℝ)) := hθ.1.mono hsub_uIoc
    simp only [valueOdeRhs_def]
    refine IntervalIntegrable.mono_fun'
      (intervalIntegrable_const (c := K_d * max Mθ 0 + K_c))
      ((((measurable_valueOdeDrift mkt pref hadm i).comp continuous_real_toNNReal.measurable)
        |>.aestronglyMeasurable.mul (hθ_uIoc.aestronglyMeasurable measurableSet_uIoc)).add
        (((measurable_valueOdeConsCoeff mkt pref hadm i).comp continuous_real_toNNReal.measurable)
          |>.aestronglyMeasurable.mul
          ((hθ_uIoc.rpow_const (p := valueOdeExponent pref)
            fun r hr ↦ Or.inl (hθ.2.2.1 r (hsub_uIoc hr)).ne').aestronglyMeasurable
            measurableSet_uIoc))).neg
      ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hcoeff_all] with r hr hcr
    rw [uIoc_of_le ht₀T] at hr
    have hrI : r ∈ Icc (t₀ : ℝ) (mkt.T : ℝ) := ⟨hr.1.le, hr.2⟩
    have hcr' := hcr ⟨t₀.coe_nonneg.trans hr.1.le, hr.2⟩
    have hθpos : 0 < θ r := hθ.2.2.1 r hrI
    rw [Real.norm_eq_abs, abs_neg, hq0, Real.rpow_zero, mul_one]
    calc |valueOdeDrift mkt pref π c i r.toNNReal * θ r +
            valueOdeConsCoeff pref c i r.toNNReal|
        ≤ |valueOdeDrift mkt pref π c i r.toNNReal * θ r| +
            |valueOdeConsCoeff pref c i r.toNNReal| := abs_add_le _ _
      _ = |valueOdeDrift mkt pref π c i r.toNNReal| * θ r +
            valueOdeConsCoeff pref c i r.toNNReal := by
          rw [abs_mul, abs_of_pos hθpos, abs_of_nonneg hcr'.2.1]
      _ ≤ K_d * max Mθ 0 + K_c := by
          gcongr
          · exact hcr'.1
          · exact (le_abs_self (θ r)).trans
              ((Real.norm_eq_abs (θ r)).symm ▸ (hMθ r hrI).trans (le_max_left Mθ 0))
          · exact hcr'.2.2
  have hθ_fwd : ∀ r ∈ Icc (t : ℝ) (mkt.T : ℝ),
      θ r = θ (t : ℝ) + ∫ u in (t : ℝ)..r, valueOdeRhs mkt pref π c i u (θ u) := by
    intro r hr
    have ht_mem : (t : ℝ) ∈ Icc (t₀ : ℝ) (mkt.T : ℝ) := ⟨ht₀t_real, htT_real⟩
    have hr_mem : r ∈ Icc (t₀ : ℝ) (mkt.T : ℝ) := hsub_tT hr
    have h1 := hθ.2.2.2 (t : ℝ) ht_mem
    have h2 := hθ.2.2.2 r hr_mem
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (a := (t : ℝ)) (b := r) (c := (mkt.T : ℝ))
      (hrhs_int_all.mono_set (by
        rw [Set.uIcc_of_le ht₀T, Set.uIcc_of_le hr.1]
        exact Icc_subset_Icc ht₀t_real hr.2))
      (hrhs_int_all.mono_set (by
        rw [Set.uIcc_of_le ht₀T, Set.uIcc_of_le hr.2]
        exact Icc_subset_Icc_left (ht₀t_real.trans hr.1)))
    linarith
  have hrhs_int_on : IntegrableOn (fun r ↦ valueOdeRhs mkt pref π c i r (θ r))
      (Icc (t : ℝ) (mkt.T : ℝ)) volume :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₀T).mp hrhs_int_all).mono_set hsub_tT
  obtain ⟨hθ_ac, hθ_deriv⟩ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      htT_real hrhs_int_on).mpr hθ_fwd
  have ha₀_int_all : IntervalIntegrable a₀ volume (t₀ : ℝ) (mkt.T : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀T).mpr ha₀_int
  have hEf_ac : AbsolutelyContinuousOnInterval Ef (t : ℝ) (mkt.T : ℝ) := by
    have hprim :=
      IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral' ha₀_int_all
        (left_mem_uIcc (a := (t₀ : ℝ)) (b := (mkt.T : ℝ)))
    have hexp_ac := hprim.comp_of_contDiffAt (φ := Real.exp)
      fun _ _ ↦ Real.contDiff_exp.contDiffAt
    refine hexp_ac.mono ?_
    rw [Set.uIcc_of_le htT_real, Set.uIcc_of_le ht₀T]
    exact hsub_tT
  have hEf_deriv : ∀ᵐ r ∂volume.restrict (Icc (t : ℝ) (mkt.T : ℝ)),
      HasDerivAt Ef (a₀ r * Ef r) r := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hne1 : ∀ᵐ r : ℝ, r ≠ (t₀ : ℝ) := by simp [ae_iff, measure_singleton]
    have hne2 : ∀ᵐ r : ℝ, r ≠ (mkt.T : ℝ) := by simp [ae_iff, measure_singleton]
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral ha₀_int_all, hne1, hne2] with
      r hdr _ _ hr
    have hdr' := hdr (by rw [Set.uIcc_of_le ht₀T]; exact hsub_tT hr) (t₀ : ℝ) left_mem_uIcc
    exact (hdr'.exp).congr_deriv (by dsimp [Ef]; ring)
  have hEρ_ac : AbsolutelyContinuousOnInterval Eρ (t : ℝ) (mkt.T : ℝ) :=
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).exp).contDiffOn
      |>.absolutelyContinuousOnInterval
  have hEρ_deriv : ∀ r : ℝ, HasDerivAt Eρ (-pref.rho i * Eρ r) r := fun r ↦ by
    have h1 : HasDerivAt (fun u ↦ -pref.rho i * (u - (t : ℝ))) (-pref.rho i) r := by
      simpa using ((hasDerivAt_id r).sub_const (t : ℝ)).const_mul (-pref.rho i)
    exact (h1.exp).congr_deriv (by dsimp [Eρ]; ring)
  let dΦ : ℝ → ℝ := fun r ↦ -(Eρ r * (c i r.toNNReal) ^ pref.alpha * Ef r)
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ (t : ℝ) (mkt.T : ℝ) :=
    (hEρ_ac.mul hθ_ac).mul hEf_ac
  have hΦ_deriv : ∀ᵐ r ∂volume.restrict (Icc (t : ℝ) (mkt.T : ℝ)), HasDerivAt Φ (dΦ r) r := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hθ_deriv,
      (ae_restrict_iff' measurableSet_Icc).mp hEf_deriv] with r hdθ hdEf hr
    have hprod := ((hEρ_deriv r).mul (hdθ hr)).mul (hdEf hr)
    refine hprod.congr_deriv ?_
    rw [hrhs_lin r (hsub_tT hr)]
    simp only [Pi.mul_apply]
    dsimp only [Φ, dΦ]
    ring
  have hΦ_ftc : ∫ r in (t : ℝ)..(mkt.T : ℝ), dΦ r = Φ (mkt.T : ℝ) - Φ (t : ℝ) := by
    have hsub_deriv := AbsolutelyContinuousOnInterval.integral_deriv_eq_sub hΦ_ac
    rw [← hsub_deriv, intervalIntegral.integral_of_le htT_real,
      intervalIntegral.integral_of_le htT_real]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hΦ_deriv] with r hdr hr
    exact (hdr (Ioc_subset_Icc_self hr)).deriv.symm
  let w : ℝ → ℝ := (Icc (t : ℝ) (mkt.T : ℝ)).indicator (fun r ↦ pref.alpha⁻¹ * x ^ p * (-dΦ r))
  have hEf_contOn : ContinuousOn Ef (Icc (t : ℝ) (mkt.T : ℝ)) := by
    have h1 := hEf_ac.continuousOn
    rwa [Set.uIcc_of_le htT_real] at h1
  have hw_meas : Measurable w := by
    have hEρ_m : Measurable Eρ :=
      Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_id.sub measurable_const))
    have hc_m : Measurable (fun r : ℝ ↦ (c i r.toNNReal) ^ pref.alpha) :=
      ((hadm.2 i).1.comp continuous_real_toNNReal.measurable).pow_const pref.alpha
    have hEf_ind : Measurable ((Icc (t : ℝ) (mkt.T : ℝ)).indicator Ef) := by
      have heq_ind : (Icc (t : ℝ) (mkt.T : ℝ)).indicator Ef =
          fun r : ℝ ↦ if hr : r ∈ Icc (t : ℝ) (mkt.T : ℝ) then
            (Icc (t : ℝ) (mkt.T : ℝ)).domRestrict Ef ⟨r, hr⟩ else 0 := by
        ext r
        dsimp only [Set.indicator, Set.domRestrict]
        split_ifs <;> rfl
      rw [heq_ind]
      exact Measurable.dite hEf_contOn.domRestrict.measurable measurable_const measurableSet_Icc
    have heq : w = (Icc (t : ℝ) (mkt.T : ℝ)).indicator
        (fun r ↦ pref.alpha⁻¹ * x ^ p * (Eρ r * (c i r.toNNReal) ^ pref.alpha *
          (Icc (t : ℝ) (mkt.T : ℝ)).indicator Ef r)) := by
      ext r
      by_cases hr : r ∈ Icc (t : ℝ) (mkt.T : ℝ)
      · simp [w, hr, dΦ]
      · simp [w, hr]
    rw [heq]
    exact ((measurable_const.mul ((hEρ_m.mul hc_m).mul hEf_ind)).indicator measurableSet_Icc)
  have hEρ_contOn : ContinuousOn Eρ (Icc (t : ℝ) (mkt.T : ℝ)) := by
    have h1 := hEρ_ac.continuousOn
    rwa [Set.uIcc_of_le htT_real] at h1
  obtain ⟨MEρ, hMEρ⟩ := isCompact_Icc.exists_bound_of_continuousOn hEρ_contOn
  obtain ⟨MEf, hMEf⟩ := isCompact_Icc.exists_bound_of_continuousOn hEf_contOn
  let Cw : ℝ := pref.alpha⁻¹ * (x ^ p) * (max MEρ 0 * B_c ^ pref.alpha * max MEf 0)
  have hCw0 : 0 ≤ Cw := by
    have : 0 ≤ x ^ p := Real.rpow_nonneg hx.le p
    have : 0 ≤ B_c ^ pref.alpha := Real.rpow_nonneg hBc0 pref.alpha
    have : 0 ≤ pref.alpha⁻¹ := inv_nonneg.mpr pref.alpha_pos.le
    positivity
  have hw_bdd : ∀ᵐ r ∂(volume.restrict (Icc (t : ℝ) (mkt.T : ℝ))), |w r| ≤ Cw := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hB_all] with r hr hBr
    have hr0T : r ∈ Icc (0 : ℝ) (mkt.T : ℝ) := ⟨t.coe_nonneg.trans hr.1, hr.2⟩
    have hrT : r.toNNReal ≤ mkt.T := Real.toNNReal_le_iff_le_coe.mpr hr.2
    simp only [w, Set.indicator_of_mem hr, dΦ, neg_neg]
    dsimp only [Cw]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr pref.alpha_pos.le),
      abs_of_nonneg (Real.rpow_nonneg hx.le p), abs_of_nonneg (Real.exp_pos _).le,
      abs_of_nonneg (Real.rpow_nonneg ((hadm.2 i).2.1 r.toNNReal hrT) _),
      abs_of_nonneg (Real.exp_pos _).le]
    have h1 : Real.exp (-pref.rho i * (r - (t : ℝ))) ≤ max MEρ 0 :=
      (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ (hMEρ r hr).trans (le_max_left MEρ 0))
    have h2 : (c i r.toNNReal) ^ pref.alpha ≤ B_c ^ pref.alpha :=
      Real.rpow_le_rpow ((hadm.2 i).2.1 r.toNNReal hrT) (hBr hr0T i).2.2.2 pref.alpha_pos.le
    have h3 : Real.exp (∫ u in (t₀ : ℝ)..r, a₀ u) ≤ max MEf 0 :=
      (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ (hMEf r hr).trans (le_max_left MEf 0))
    refine mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul h1 h2 (Real.rpow_nonneg ((hadm.2 i).2.1 r.toNNReal hrT) _)
        (le_max_right MEρ 0)) h3 (Real.exp_pos _).le
        (mul_nonneg (le_max_right MEρ 0) (Real.rpow_nonneg hBc0 pref.alpha)))
      (mul_nonneg (inv_nonneg.mpr pref.alpha_pos.le) (Real.rpow_nonneg hx.le p))
  have hterm_id : ∀ r ∈ Icc (t : ℝ) (mkt.T : ℝ),
      (fun ω ↦ pref.alpha⁻¹ *
        (Real.exp (-pref.rho i * (r - (t : ℝ))) *
          (c i r.toNNReal * wealthProcess hW mkt π c t₀ x r.toNNReal ω) ^ pref.alpha)) =ᵐ[P]
      fun ω ↦ w r * Zp r.toNNReal ω := by
    intro r hr
    have hr_mem : r.toNNReal ∈ Icc t₀ mkt.T :=
      ⟨(Real.le_toNNReal_iff_coe_le (t.coe_nonneg.trans hr.1)).mpr (ht₀t_real.trans hr.1),
       Real.toNNReal_le_iff_le_coe.mpr hr.2⟩
    filter_upwards [wealthProcess_rpow_eq_ae hW hc mkt pref hadm hr_mem.1 hr_mem.2 hx] with ω hXr
    have hXpos : 0 < wealthProcess hW mkt π c t₀ x r.toNNReal ω :=
      wealthProcess_pos hW mkt π c t₀ hx r.toNNReal ω
    have hXr_eq : (wealthProcess hW mkt π c t₀ x r.toNNReal ω) ^ pref.alpha =
        x ^ p * Ef r * Zp r.toNNReal ω := by
      simpa [Ef, a₀, Zp, Hp, H, p, hp_eq, Real.coe_toNNReal r (t.coe_nonneg.trans hr.1)] using hXr
    rw [Real.mul_rpow ((hadm.2 i).2.1 r.toNNReal hr_mem.2) hXpos.le, hXr_eq]
    simp only [w, Set.indicator_of_mem hr, dΦ, neg_neg, Eρ]
    ring
  have hH_loc := hH_bi.locallyBrownianIntegrable
  have hY_sm : StronglyMeasurable[ℱ t] (recursiveUtilityProcess hW mkt pref π c t₀ x θ i t) := by
    unfold recursiveUtilityProcess
    have hXt : StronglyMeasurable[ℱ t] (wealthProcess hW mkt π c t₀ x t) := by
      have heq : wealthProcess hW mkt π c t₀ x t =
          fun ω ↦ x * Real.exp (∫ r in (0 : ℝ)..(t : ℝ), shiftedDriftRate mkt π c t₀ r.toNNReal) *
            hW.stochasticExp (shiftedVolatilityProcess mkt π t₀) t ω :=
        funext fun ω ↦ wealthProcess_def hW mkt π c t₀ x t ω
      rw [heq]
      exact stronglyMeasurable_const.mul
        (hW.stronglyAdapted_stochasticExp hH_loc.isStronglyPredictable t)
    exact stronglyMeasurable_const.mul
      ((continuous_id.rpow_const fun _ ↦ Or.inr pref.one_sub_gamma_pos.le).comp_stronglyMeasurable
        hXt)
  have hZH_mart := hW.martingale_stochasticExp_of_itoQuadVar_le hc hH_loc
    (M := K ^ 2 * (mkt.T : ℝ)) fun u ↦ .of_forall fun ω ↦
      (hHq u ω).trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (min_le_right u mkt.T))
        (sq_nonneg K))
  obtain ⟨ZH_pred, hZH_pred, hind_ZH⟩ :=
    hZH_mart.1.stronglyAdapted.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
      ((hW.ae_continuous_stochasticExp hc hH_loc).mono fun _ hω ↦ hω.isLeftContinuous)
  obtain ⟨Zp_pred, hZp_pred, hind_Zp⟩ :=
    hZp_mart.1.stronglyAdapted.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
      ((hW.ae_continuous_stochasticExp hc hHp_loc).mono fun _ hω ↦ hω.isLeftContinuous)
  let X_pred : ℝ → Ω → ℝ := fun r ω ↦
    x * Real.exp (∫ u in (0 : ℝ)..r, shiftedDriftRate mkt π c t₀ u.toNNReal) *
      ZH_pred r.toNNReal ω
  have hX_pred_meas : Measurable (Function.uncurry X_pred) :=
    ((measurable_const.mul (Real.continuous_exp.measurable.comp
      ((continuous_integral_shiftedDriftRate mkt hadm t₀ hK₀0 hK₀).measurable.comp
        measurable_fst)))).mul
      ((hZH_pred.mono ℱ.predictable_le_prod).measurable.comp
        ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd))
  let μR : Measure ℝ := volume.restrict (Ioc (t : ℝ) (mkt.T : ℝ))
  have hL_meas : Measurable (fun q : ℝ × Ω ↦
      pref.alpha⁻¹ * (Real.exp (-pref.rho i * (q.1 - (t : ℝ))) *
        (c i q.1.toNNReal * X_pred q.1 q.2) ^ pref.alpha)) :=
    measurable_const.mul ((Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_fst.sub measurable_const))).mul
      ((((hadm.2 i).1.comp continuous_real_toNNReal.measurable).comp measurable_fst |>.mul
        hX_pred_meas).pow_const pref.alpha))
  have hR_meas : Measurable (fun q : ℝ × Ω ↦ w q.1 * Zp_pred q.1.toNNReal q.2) :=
    (hw_meas.comp measurable_fst).mul
      ((hZp_pred.mono ℱ.predictable_le_prod).measurable.comp
        ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd))
  have h_pair : ∀ᵐ q : ℝ × Ω ∂μR.prod P,
      pref.alpha⁻¹ * (Real.exp (-pref.rho i * (q.1 - (t : ℝ))) *
        (c i q.1.toNNReal * X_pred q.1 q.2) ^ pref.alpha) =
      w q.1 * Zp_pred q.1.toNNReal q.2 := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hL_meas hR_meas)]
    dsimp only [μR]
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine .of_forall fun r hr ↦ ?_
    have hr_mem : r ∈ Icc (t : ℝ) (mkt.T : ℝ) := Ioc_subset_Icc_self hr
    filter_upwards [hterm_id r hr_mem, hind_ZH, hind_Zp] with ω hg hZH hZp
    have hX_eq : X_pred r ω = wealthProcess hW mkt π c t₀ x r.toNNReal ω := by
      dsimp only [X_pred]
      rw [wealthProcess_def, Real.coe_toNNReal r (t.coe_nonneg.trans hr.1.le), hZH r.toNNReal]
    rw [hX_eq, hZp r.toNNReal]
    exact hg
  have h_pair_swap : ∀ᵐ ω ∂P, ∀ᵐ r ∂μR,
      pref.alpha⁻¹ * (Real.exp (-pref.rho i * (r - (t : ℝ))) *
        (c i r.toNNReal * X_pred r ω) ^ pref.alpha) =
      w r * Zp_pred r.toNNReal ω := by
    have hswap : ∀ᵐ q : Ω × ℝ ∂P.prod μR,
        pref.alpha⁻¹ * (Real.exp (-pref.rho i * (q.2 - (t : ℝ))) *
          (c i q.2.toNNReal * X_pred q.2 q.1) ^ pref.alpha) =
        w q.2 * Zp_pred q.2.toNNReal q.1 := by
      rw [← Measure.prod_swap]
      exact (ae_map_iff measurable_swap.aemeasurable
        (measurableSet_eq_fun (hL_meas.comp measurable_swap) (hR_meas.comp measurable_swap))).mpr
        h_pair
    exact (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (hL_meas.comp measurable_swap) (hR_meas.comp measurable_swap))).mp hswap
  have hint_prod_ae : ∀ᵐ ω ∂P,
      (∫ r in (t : ℝ)..(mkt.T : ℝ),
        pref.alpha⁻¹ * (Real.exp (-pref.rho i * (r - (t : ℝ))) *
          (c i r.toNNReal * wealthProcess hW mkt π c t₀ x r.toNNReal ω) ^ pref.alpha)) =
      ∫ r in (t : ℝ)..(mkt.T : ℝ), w r * Zp r.toNNReal ω := by
    filter_upwards [h_pair_swap, hind_ZH, hind_Zp] with ω hω hZH hZp
    rw [intervalIntegral.integral_of_le htT_real, intervalIntegral.integral_of_le htT_real]
    refine setIntegral_congr_ae measurableSet_Ioc
      (((ae_restrict_iff' measurableSet_Ioc).mp hω).mono fun r hr_eq hr ↦ ?_)
    have hX_eq : X_pred r ω = wealthProcess hW mkt π c t₀ x r.toNNReal ω := by
      dsimp only [X_pred]
      rw [wealthProcess_def, Real.coe_toNNReal r (t.coe_nonneg.trans hr.1.le), hZH r.toNNReal]
    dsimp only [Zp]
    rw [← hX_eq, ← hZp r.toNNReal]
    exact hr_eq hr
  have h_ivl_int : Integrable (fun ω ↦ ∫ r in (t : ℝ)..(mkt.T : ℝ), w r * Zp r.toNNReal ω) P := by
    have hf_int : Integrable (fun q : ℝ × Ω ↦ w q.1 * Zp_pred q.1.toNNReal q.2) (μR.prod P) := by
      rw [integrable_prod_iff hR_meas.aestronglyMeasurable]
      refine ⟨?_, ?_⟩
      · refine .of_forall fun r ↦ ?_
        have h1 : Integrable (fun ω ↦ w r * Zp r.toNNReal ω) P :=
          (hZp_mart.1.integrable r.toNNReal).const_mul (w r)
        refine h1.congr ?_
        filter_upwards [hind_Zp] with ω hω
        simp only [Zp, hω r.toNNReal]
      · have hdom_aem : AEStronglyMeasurable
            (fun r : ℝ ↦ ∫ ω, ‖w r * Zp_pred r.toNNReal ω‖ ∂P) μR :=
          hR_meas.aestronglyMeasurable.norm.integral_prod_right'
        refine Integrable.mono'
          (integrable_const (Cw * (1 + Real.exp ((p * K) ^ 2 * (mkt.T : ℝ))))) hdom_aem ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hw_bdd] with r hwr
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        have hcongr_norm : (fun ω ↦ ‖w r * Zp_pred r.toNNReal ω‖) =ᵐ[P]
            fun ω ↦ |w r| * |Zp r.toNNReal ω| := by
          filter_upwards [hind_Zp] with ω hω
          simp only [Real.norm_eq_abs, abs_mul, Zp, hω r.toNNReal]
        rw [integral_congr_ae hcongr_norm, integral_const_mul]
        have hmem2 := (hW.memLp_stochasticExp_of_itoQuadVar_le hc hHp_loc (T := r.toNNReal)
          (M := (p * K) ^ 2 * (mkt.T : ℝ)) (hHp_qv r.toNNReal) (by norm_num : (1 : ℝ) ≤ 2)).1
        rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num] at hmem2
        have hsqP : Integrable (fun ω ↦ Zp r.toNNReal ω ^ 2) P := hmem2.integrable_sq
        have habs_le_sq (y : ℝ) : |y| ≤ 1 + y ^ 2 := by
          nlinarith [sq_nonneg (|y| - 1), sq_abs y]
        have h2 : ∫ ω, |Zp r.toNNReal ω| ∂P ≤ 1 + Real.exp ((p * K) ^ 2 * (mkt.T : ℝ)) := by
          have hle_P : ∫ ω, |Zp r.toNNReal ω| ∂P ≤ ∫ ω, (1 + Zp r.toNNReal ω ^ 2) ∂P :=
            integral_mono_ae (hZp_mart.1.integrable r.toNNReal).norm
              ((integrable_const 1).add hsqP) (.of_forall fun ω ↦ habs_le_sq _)
          rw [integral_add (integrable_const 1) hsqP, integral_const, Measure.real,
            measure_univ, ENNReal.toReal_one, one_smul] at hle_P
          linarith [hZp_mart.2.2 r.toNNReal]
        exact mul_le_mul hwr h2 (integral_nonneg fun _ ↦ abs_nonneg _) hCw0
    have h_pred_int :
        Integrable (fun ω ↦ ∫ r in (t : ℝ)..(mkt.T : ℝ), w r * Zp_pred r.toNNReal ω) P := by
      simpa only [μR, intervalIntegral.integral_of_le htT_real] using hf_int.integral_prod_right
    refine h_pred_int.congr ?_
    filter_upwards [hind_Zp] with ω hω
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    simp only [Zp, hω r.toNNReal]
  let cT : ℝ := pref.alpha⁻¹ * Eρ (mkt.T : ℝ) * x ^ p * Ef (mkt.T : ℝ)
  have hterm_ae :
      (fun ω ↦ pref.alpha⁻¹ *
        (Real.exp (-pref.rho i * ((mkt.T : ℝ) - (t : ℝ))) *
          (wealthProcess hW mkt π c t₀ x mkt.T ω) ^ pref.alpha)) =ᵐ[P]
      fun ω ↦ cT * Zp mkt.T ω := by
    filter_upwards [wealthProcess_rpow_eq_ae hW hc mkt pref hadm (ht₀t.trans htT) le_rfl hx]
      with ω hXT
    have hXT_eq : (wealthProcess hW mkt π c t₀ x mkt.T ω) ^ pref.alpha =
        x ^ p * Ef (mkt.T : ℝ) * Zp mkt.T ω := by
      simpa [Ef, a₀, Zp, Hp, H, p, hp_eq] using hXT
    rw [hXT_eq]
    dsimp only [cT, Eρ]
    ring
  have hY_fact_t : recursiveUtilityProcess hW mkt pref π c t₀ x θ i t =ᵐ[P]
      fun ω ↦ (pref.alpha⁻¹ * x ^ p * Φ (t : ℝ)) * Zp t ω := by
    filter_upwards [wealthProcess_rpow_eq_ae hW hc mkt pref hadm ht₀t htT hx] with ω hXt
    unfold recursiveUtilityProcess
    rw [hXt]
    dsimp only [Φ, Eρ, Ef, Zp, H]
    have hEρ0 : Real.exp (-pref.rho i * ((t : ℝ) - (t : ℝ))) = 1 := by simp
    have h1 : (fun u ω' ↦ (1 - pref.gamma) * shiftedVolatilityProcess mkt π t₀ u ω') = Hp := by
      ext u ω'; simp only [Hp, p, H]
    have h2 : (1 - pref.gamma) *
        ∫ r in (t₀ : ℝ)..(t : ℝ),
          (portfolioDrift mkt π c r.toNNReal -
            pref.gamma / 2 * portfolioVolatility mkt π r.toNNReal ^ 2) =
        ∫ u in (t₀ : ℝ)..(t : ℝ), a₀ u := by
      rw [← intervalIntegral.integral_const_mul]
    rw [hEρ0, h1, h2, ← hp_eq]
    dsimp only [p]
    ring
  have hLHS_eq_ae :
      (fun ω ↦ pref.alpha⁻¹ *
        ((∫ r in (t : ℝ)..(mkt.T : ℝ),
          Real.exp (-pref.rho i * (r - (t : ℝ))) *
            (c i r.toNNReal * wealthProcess hW mkt π c t₀ x r.toNNReal ω) ^ pref.alpha) +
        Real.exp (-pref.rho i * ((mkt.T : ℝ) - (t : ℝ))) *
          (wealthProcess hW mkt π c t₀ x mkt.T ω) ^ pref.alpha)) =ᵐ[P]
      fun ω ↦ (∫ r in (t : ℝ)..(mkt.T : ℝ), w r * Zp r.toNNReal ω) + cT * Zp mkt.T ω := by
    filter_upwards [hint_prod_ae, hterm_ae] with ω h1 h2
    rw [mul_add, ← intervalIntegral.integral_const_mul, h1, h2]
  have hLHS_int : Integrable (fun ω ↦
      pref.alpha⁻¹ *
        ((∫ r in (t : ℝ)..(mkt.T : ℝ),
          Real.exp (-pref.rho i * (r - (t : ℝ))) *
            (c i r.toNNReal * wealthProcess hW mkt π c t₀ x r.toNNReal ω) ^ pref.alpha) +
        Real.exp (-pref.rho i * ((mkt.T : ℝ) - (t : ℝ))) *
          (wealthProcess hW mkt π c t₀ x mkt.T ω) ^ pref.alpha)) P :=
    (h_ivl_int.add ((hZp_mart.1.integrable mkt.T).const_mul cT)).congr hLHS_eq_ae.symm
  have hYt_int : Integrable (recursiveUtilityProcess hW mkt pref π c t₀ x θ i t) P :=
    ((hZp_mart.1.integrable t).const_mul (pref.alpha⁻¹ * x ^ p * Φ (t : ℝ))).congr hY_fact_t.symm
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le t) hLHS_int
    (fun A _ _ ↦ hYt_int.integrableOn) ?_ hY_sm.aestronglyMeasurable).symm
  intro A hA _
  rw [setIntegral_congr_ae (ℱ.le t A hA) (hLHS_eq_ae.mono fun _ h _ ↦ h),
    integral_add h_ivl_int.integrableOn ((hZp_mart.1.integrable mkt.T).const_mul cT).integrableOn]
  have h1 := setIntegral_intervalIntegral_mul_stochasticExp hW hc hHp_loc hHp_qv
    htT hw_meas hCw0 hw_bdd hA
  have hw_int_eq : (∫ r in (t : ℝ)..(mkt.T : ℝ), w r) =
      pref.alpha⁻¹ * x ^ p * (Φ (t : ℝ) - Φ (mkt.T : ℝ)) := by
    rw [intervalIntegral.integral_of_le htT_real]
    have hcongr_w : (∫ r in Ioc (t : ℝ) (mkt.T : ℝ), w r) =
        ∫ r in Ioc (t : ℝ) (mkt.T : ℝ), pref.alpha⁻¹ * x ^ p * (-dΦ r) :=
      setIntegral_congr_fun measurableSet_Ioc fun r hr ↦
        Set.indicator_of_mem (Ioc_subset_Icc_self hr) _
    rw [hcongr_w, integral_const_mul, integral_neg,
      ← intervalIntegral.integral_of_le htT_real, hΦ_ftc]
    ring
  rw [h1, hw_int_eq, integral_const_mul, ← hZp_mart.1.setIntegral_eq htT hA]
  have hYt_eq : (∫ ω in A, recursiveUtilityProcess hW mkt pref π c t₀ x θ i t ω ∂P) =
      (pref.alpha⁻¹ * x ^ p * Φ (t : ℝ)) * ∫ ω in A, Zp t ω ∂P := by
    rw [setIntegral_congr_ae (ℱ.le t A hA) (hY_fact_t.mono fun _ h _ ↦ h), integral_const_mul]
  rw [hYt_eq]
  have hΦT : Φ (mkt.T : ℝ) = Eρ (mkt.T : ℝ) * Ef (mkt.T : ℝ) := by
    dsimp only [Φ]
    rw [hθ.2.1, mul_one]
  dsimp only [cT]
  rw [hΦT]
  ring

end Papers.arxiv_2402_04895
