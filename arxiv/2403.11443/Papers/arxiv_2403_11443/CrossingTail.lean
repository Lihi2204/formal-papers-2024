module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipayan Banerjee, Alan Erera, Alejandro
   Toriello, "On Linear Threshold Policies for Continuous-Time Dynamic Yield Management",
   arXiv:2403.11443, https://arxiv.org/abs/2403.11443. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11443.Errata
public import Papers.arxiv_2403_11443.MarkovChain
public import Papers.arxiv_2403_11443.QueueComparison
public import Papers.arxiv_2403_11443.SamplePath

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.List.Sort
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Floor Decomposition and Stopping-Time Conditional Regret Bounds

This module formalizes the fractional-horizon conditioning expansions, floor-horizon subadditivity
(`expectedFinalAbsPos_floor_le_add`), below-line first-hitting conditional regret bound
(`regret_below_le_mul_prob_hit`), and above-line first-crossing conditional regret bound
(`regret_above_le_mul_prob_cross`) for Banerjee, Erera, and Toriello (`arXiv:2403.11443v2`,
Sections 2.3–2.4 and Appendix `\ref{proof:unif_floor_bound}`).

## Main declarations

- `Papers.«arxiv-2403.11443».expectedFinalAbsPos_add_eq_tsum`,
  `Papers.«arxiv-2403.11443».expectedFinalAbsPos_floor_eq_tsum`,
  `Papers.«arxiv-2403.11443».expectedFinalAbsPos_succ_eq_tsum`,
  `Papers.«arxiv-2403.11443».expectedFinalAbsPos_ceil_eq_tsum`,
  `Papers.«arxiv-2403.11443».expectedFinalAbsPos_floor_le_add`.
- `Papers.«arxiv-2403.11443».regret_below_le_mul_prob_hit`,
  `Papers.«arxiv-2403.11443».regret_above_le_mul_prob_cross`.

## Source correspondence

- `_main.tex` (`arXiv:2403.11443v2`):
  - Section 2.3 (`\label{unif_floor_bound}`) and Appendix `\label{proof:unif_floor_bound}`
    (`\eqref{floor_lemma_step0}`–`\eqref{floor_lemma_step3}`, line 814):
    `expectedFinalAbsPos_add_eq_tsum`, `expectedFinalAbsPos_floor_eq_tsum`,
    `expectedFinalAbsPos_succ_eq_tsum`, `expectedFinalAbsPos_ceil_eq_tsum`,
    `expectedFinalAbsPos_floor_le_add`.
  - Sections 2.3–2.4 (`\label{above_opt}`, `\label{below_opt}`):
    `regret_below_le_mul_prob_hit`, `regret_above_le_mul_prob_cross`.
  - See `Papers/arxiv-2403.11443/Errata.lean` for the compiled-text discrepancy at `_main.tex`
    line 845 (`erratum_line845_repaired`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2403_11443

/-! ### Shared Pathwise Shift, Measurability, and Conditional-Expectation Helpers -/

private theorem ltEvalList_fst_eq_toNat (β : ℝ) (T : ℝ≥0) (z₀ : ℤ) (events : List (ℝ≥0 × Bool)) :
    (ltEvalList β T z₀ events).1 = (ltEvalList β T z₀ events).2.1.toNat := by
  induction events using List.reverseRecOn with
  | nil => simp [ltEvalList_def]
  | append_singleton xs ev ih =>
    rw [ltEvalList_def, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ltEvalList_def] at ih
    generalize xs.foldl (ltStep β T) (z₀.toNat, z₀, 0, 0) = st at ih ⊢
    rcases st with ⟨p, z, a₁, a₂⟩; rcases ev with ⟨u, b⟩; dsimp only at ih; rw [ltStep_def]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> (split_ifs <;> dsimp only <;> omega)

private theorem foldl_ltStep_shift_inv (β : ℝ) {a T : ℝ≥0} (haT : a ≤ T)
    (events : List (ℝ≥0 × Bool)) (st₁ st₂ : ℕ × ℤ × ℕ × ℕ) (hp : st₁.1 = st₂.1)
    (hz : st₁.2.1 = st₂.2.1) :
    (events.foldl (fun s ev ↦ ltStep β T s (ev.1 + a, ev.2)) st₁).1 =
      (events.foldl (ltStep β (T - a)) st₂).1 ∧
    (events.foldl (fun s ev ↦ ltStep β T s (ev.1 + a, ev.2)) st₁).2.1 =
      (events.foldl (ltStep β (T - a)) st₂).2.1 := by
  induction events generalizing st₁ st₂ with
  | nil => exact ⟨hp, hz⟩
  | cons ev rest ih =>
    rcases ev with ⟨v, b⟩; rw [List.foldl_cons, List.foldl_cons]
    have hrem : (T : ℝ) - ((v + a : ℝ≥0) : ℝ) = ((T - a : ℝ≥0) : ℝ) - (v : ℝ) := by
      rw [NNReal.coe_add, NNReal.coe_sub haT]; ring
    refine ih (ltStep β T st₁ (v + a, b)) (ltStep β (T - a) st₂ (v, b)) ?_ ?_
    · rw [ltStep_def, ltStep_def, hp, hz]; dsimp only; rw [hrem]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        split_ifs <;> first | rfl | exact hp
    · rw [ltStep_def, ltStep_def, hp, hz]; dsimp only; rw [hrem]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        split_ifs <;> first | rfl | exact hz

private theorem finalExtInv_eq_shift {μ₁ μ₂ : Measure ℝ≥0} (hcfg : IsSimpleDisjointConfig μ₁ μ₂)
    (β : ℝ) {a T : ℝ≥0} (haT : a ≤ T) (z₀ : ℤ) :
    finalExtInv β μ₁ μ₂ T z₀ = finalExtInv β (shiftMeasure μ₁ a) (shiftMeasure μ₂ a) (T - a)
      (ltEvalList β T z₀ (arrivalEvents μ₁ μ₂ a)).2.1 := by
  set st := ltEvalList β T z₀ (arrivalEvents μ₁ μ₂ a)
  have h1 : (ltEvalList β T z₀ (arrivalEvents μ₁ μ₂ T)).2.1 =
      ((arrivalEvents (shiftMeasure μ₁ a) (shiftMeasure μ₂ a) (T - a)).foldl
        (fun s ev ↦ ltStep β T s (ev.1 + a, ev.2)) st).2.1 := by
    rw [arrivalEvents_split hcfg haT, ltEvalList_def, List.foldl_append, List.foldl_map,
      ← ltEvalList_def]
  rw [finalExtInv_def, h1, finalExtInv_def, ltEvalList_def]
  exact (foldl_ltStep_shift_inv β haT _ st (st.2.1.toNat, st.2.1, 0, 0)
    (ltEvalList_fst_eq_toNat β T z₀ _) rfl).2

/-- Shifts `finalExtInv β μ₁ μ₂ T n` to `(shiftMeasure μ₁ a, shiftMeasure μ₂ a)` at time
`T - a` starting from `samplePath β n μ₁ μ₂ T (T - a)`. -/
theorem finalExtInv_eq_shift_samplePath {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) (β : ℝ) {a T : ℝ≥0} (haT : a ≤ T) (n : ℕ) :
    finalExtInv β μ₁ μ₂ T n = finalExtInv β (shiftMeasure μ₁ a) (shiftMeasure μ₂ a) (T - a)
      (samplePath β n μ₁ μ₂ T (T - a)) := by
  rw [finalExtInv_eq_shift hcfg β haT n, samplePath_def, tsub_tsub_cancel_of_le haT]

private theorem measurable_arrivalCount_at (u : ℝ≥0) :
    Measurable (fun μ : Measure ℝ≥0 ↦ arrivalCount μ u) := by
  have h : (fun μ : Measure ℝ≥0 ↦ arrivalCount μ u) = fun μ ↦ ⌊(μ (Set.Ioc 0 u)).toNNReal⌋₊ := by
    ext μ; rw [arrivalCount_def]
  rw [h]; exact (Measure.measurable_coe measurableSet_Ioc).ennreal_toNNReal.nat_floor

private theorem measurable_restrict_set {s : Set ℝ≥0} (hs : MeasurableSet s) :
    Measurable (fun μ : Measure ℝ≥0 ↦ μ.restrict s) :=
  Measure.measurable_measure.mpr fun A hA ↦ by
    simpa only [Measure.restrict_apply hA] using Measure.measurable_coe (hA.inter hs)

private theorem measurable_shift_at (a : ℝ≥0) :
    Measurable (fun μ : Measure ℝ≥0 ↦ shiftMeasure μ a) := by
  have h : (fun μ : Measure ℝ≥0 ↦ shiftMeasure μ a) =
      fun μ ↦ (μ.restrict (Set.Ioi a)).map (fun x : ℝ≥0 ↦ x - a) := by ext μ; rw [shiftMeasure_def]
  rw [h]; exact (Measure.measurable_map _ (measurable_id.sub_const a)).comp
    (measurable_restrict_set measurableSet_Ioi)

private theorem hasLaw_shiftPair (lam₁ lam₂ : ℝ≥0) (a : ℝ≥0) :
    HasLaw (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ (shiftMeasure ω.1 a, shiftMeasure ω.2 a))
      (canonicalTwoClassMeasure lam₁ lam₂) (canonicalTwoClassMeasure lam₁ lam₂) :=
  hasLaw_pair_canonicalTwoClass
    (isPoissonRandomMeasure_shiftMeasure (isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂) a)
    (isPoissonRandomMeasure_shiftMeasure (isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂) a)
    ((indepFun_canonicalTwoClass lam₁ lam₂).comp (measurable_shift_at a) (measurable_shift_at a))

/-- Almost surely under a Poisson random measure with continuous intensity `r • nnvolume`, any
fixed singleton `{x}` carries zero mass. -/
theorem ae_singleton_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℝ≥0} {r : ℝ≥0}
    (hM : IsPoissonRandomMeasure P M ((r : ℝ≥0∞) • nnvolume)) (x : ℝ≥0) :
    ∀ᵐ ω ∂P, M ω {x} = 0 := by
  have hlaw := hM.hasLaw (measurableSet_singleton x) (by simp)
  have hz : (((r : ℝ≥0∞) • nnvolume) {x}).toNNReal = 0 := by simp
  rw [hz, poissonMeasure_zero, Measure.map_dirac] at hlaw
  simp only [Nat.cast_zero] at hlaw; exact HasLaw.ae_eq_of_dirac hlaw

private theorem setLIntegral_abs_finalExtInv_eq_mul (lam₁ lam₂ : ℝ≥0) (β : ℝ) (a T : ℝ≥0)
    (z₀ z : ℤ) {U : Set (Measure ℝ≥0 × Measure ℝ≥0)} (hU : MeasurableSet U)
    (hae : ∀ᵐ ω ∂canonicalTwoClassMeasure lam₁ lam₂,
      (ω.1.restrict (Set.Ioc 0 a), ω.2.restrict (Set.Ioc 0 a)) ∈ U →
      finalExtInv β ω.1 ω.2 T z₀ =
        finalExtInv β (shiftMeasure ω.1 a) (shiftMeasure ω.2 a) (T - a) z) :
    ∫⁻ ω in {ω | (ω.1.restrict (Set.Ioc 0 a), ω.2.restrict (Set.Ioc 0 a)) ∈ U},
        ENNReal.ofReal |(finalExtInv β ω.1 ω.2 T z₀ : ℝ)| ∂canonicalTwoClassMeasure lam₁ lam₂ =
      canonicalTwoClassMeasure lam₁ lam₂
          {ω | (ω.1.restrict (Set.Ioc 0 a), ω.2.restrict (Set.Ioc 0 a)) ∈ U} *
        ENNReal.ofReal (expectedFinalAbsPos lam₁ lam₂ β z (T - a)) := by
  let P := canonicalTwoClassMeasure lam₁ lam₂
  have hM₁ := isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂
  have hM₂ := isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂
  have hind := indepFun_canonicalTwoClass lam₁ lam₂
  let R : Measure ℝ≥0 × Measure ℝ≥0 → Measure ℝ≥0 × Measure ℝ≥0 :=
    fun ω ↦ (ω.1.restrict (Set.Ioc 0 a), ω.2.restrict (Set.Ioc 0 a))
  let S : Measure ℝ≥0 × Measure ℝ≥0 → Measure ℝ≥0 × Measure ℝ≥0 :=
    fun ω ↦ (shiftMeasure ω.1 a, shiftMeasure ω.2 a)
  have hR_meas : Measurable R := ((measurable_restrict_set measurableSet_Ioc).comp
    measurable_fst).prodMk ((measurable_restrict_set measurableSet_Ioc).comp measurable_snd)
  have hS_meas : Measurable S := ((measurable_shift_at a).comp measurable_fst).prodMk
    ((measurable_shift_at a).comp measurable_snd)
  have hS_law := hasLaw_shiftPair lam₁ lam₂ a
  have hE : MeasurableSet (R ⁻¹' U) := hU.preimage hR_meas
  let f : Measure ℝ≥0 × Measure ℝ≥0 → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal |(finalExtInv β p.1 p.2 (T - a) z : ℝ)|
  have hf_aem : AEMeasurable f P := by
    have hlt := aemeasurable_ltEvalList hM₁ hM₂ hind β (T - a) z
    rw [show f = fun p ↦
        ENNReal.ofReal |((ltEvalList β (T - a) z (arrivalEvents p.1 p.2 (T - a))).2.1 : ℝ)|
      from funext fun p ↦ by simp only [f, finalExtInv_def]]
    exact (ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp (Measurable.of_discrete : Measurable (Int.cast : ℤ → ℝ))))
      |>.comp_aemeasurable (measurable_fst.comp measurable_snd |>.comp_aemeasurable hlt)
  let gApprox := hf_aem.mk f
  have hg_meas : Measurable gApprox := hf_aem.measurable_mk
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hf_aem.ae_eq_mk)
  have hSN_ae : ∀ᵐ ω ∂P, S ω ∉ N := by
    rw [ae_iff, show {ω | ¬ S ω ∉ N} = S ⁻¹' N from by ext ω; simp,
      ← Measure.map_apply hS_meas hN_meas, hS_law.map_eq]; exact hN_zero
  change ∫⁻ ω in R ⁻¹' U, ENNReal.ofReal |(finalExtInv β ω.1 ω.2 T z₀ : ℝ)| ∂P =
    P (R ⁻¹' U) * ENNReal.ofReal (expectedFinalAbsPos lam₁ lam₂ β z (T - a))
  rw [← lintegral_indicator hE]
  let oneU : Measure ℝ≥0 × Measure ℝ≥0 → ℝ≥0∞ := U.indicator 1
  have honeU : Measurable oneU := measurable_one.indicator hU
  have hcongr : (R ⁻¹' U).indicator
      (fun ω ↦ ENNReal.ofReal |(finalExtInv β ω.1 ω.2 T z₀ : ℝ)|) =ᵐ[P]
      fun ω ↦ oneU (R ω) * gApprox (S ω) := by
    filter_upwards [hae, hSN_ae] with ω hω hSN
    by_cases hmem : R ω ∈ U
    · have hfg : f (S ω) = gApprox (S ω) := by by_contra hne; exact hSN (hN_sub hne)
      dsimp only [oneU]
      rw [Set.indicator_of_mem (s := U) hmem, Pi.one_apply, one_mul,
        Set.indicator_of_mem (s := R ⁻¹' U) hmem, hω hmem]
      exact hfg
    · dsimp only [oneU]
      rw [Set.indicator_of_notMem (s := U) hmem, zero_mul,
        Set.indicator_of_notMem (s := R ⁻¹' U) hmem]
  rw [lintegral_congr_ae hcongr]
  have hmap_RS : P.map (fun ω ↦ (R ω, S ω)) = (P.map R).prod P := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hR_meas.aemeasurable hS_meas.aemeasurable).mp
      (indepFun_restrict_Ioc_shiftMeasure hM₁ hM₂ hind a), hS_law.map_eq]
  have hprod_meas : Measurable
      (fun q : (Measure ℝ≥0 × Measure ℝ≥0) × (Measure ℝ≥0 × Measure ℝ≥0) ↦
        oneU q.1 * gApprox q.2) := (honeU.comp measurable_fst).mul (hg_meas.comp measurable_snd)
  rw [show ∫⁻ ω, oneU (R ω) * gApprox (S ω) ∂P =
      ∫⁻ q, oneU q.1 * gApprox q.2 ∂((P.map R).prod P) from by
        rw [← hmap_RS, lintegral_map hprod_meas (hR_meas.prodMk hS_meas)],
    lintegral_prod_mul honeU.aemeasurable hg_meas.aemeasurable]
  have h1 : ∫⁻ x, oneU x ∂(P.map R) = P (R ⁻¹' U) := by
    rw [lintegral_map honeU hR_meas]; exact lintegral_indicator_one hE
  have h2 : ∫⁻ y, gApprox y ∂P = ENNReal.ofReal (expectedFinalAbsPos lam₁ lam₂ β z (T - a)) := by
    rw [lintegral_congr_ae hf_aem.ae_eq_mk.symm, expectedFinalAbsPos_def,
      ofReal_integral_eq_lintegral_ofReal (integrable_abs_finalExtInv hM₁ hM₂ hind β (T - a) z)
        (ae_of_all P fun _ ↦ abs_nonneg _)]
  rw [h1, h2]

/-- Product-factorization of `∫ ω in {ω | R ω ∈ U}, |finalExtInv β ω.1 ω.2 T z₀| ∂P` when
`finalExtInv β ω.1 ω.2 T z₀ = finalExtInv β (shiftMeasure ω.1 a) (shiftMeasure ω.2 a) (T - a) z`
holds a.e. on `R ⁻¹' U`. -/
theorem setIntegral_abs_finalExtInv_eq_mul (lam₁ lam₂ : ℝ≥0) (β : ℝ) (a T : ℝ≥0)
    (z₀ z : ℤ) {U : Set (Measure ℝ≥0 × Measure ℝ≥0)} (hU : MeasurableSet U)
    (hae : ∀ᵐ ω ∂canonicalTwoClassMeasure lam₁ lam₂,
      (ω.1.restrict (Set.Ioc 0 a), ω.2.restrict (Set.Ioc 0 a)) ∈ U →
      finalExtInv β ω.1 ω.2 T z₀ =
        finalExtInv β (shiftMeasure ω.1 a) (shiftMeasure ω.2 a) (T - a) z) :
    ∫ ω in {ω | (ω.1.restrict (Set.Ioc 0 a), ω.2.restrict (Set.Ioc 0 a)) ∈ U},
        |(finalExtInv β ω.1 ω.2 T z₀ : ℝ)| ∂canonicalTwoClassMeasure lam₁ lam₂ =
      (canonicalTwoClassMeasure lam₁ lam₂).real
        {ω | (ω.1.restrict (Set.Ioc 0 a), ω.2.restrict (Set.Ioc 0 a)) ∈ U} *
      expectedFinalAbsPos lam₁ lam₂ β z (T - a) := by
  let P := canonicalTwoClassMeasure lam₁ lam₂
  have hM₁ := isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂
  have hM₂ := isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂
  have hind := indepFun_canonicalTwoClass lam₁ lam₂
  let E : Set (Measure ℝ≥0 × Measure ℝ≥0) :=
    {ω | (ω.1.restrict (Set.Ioc 0 a), ω.2.restrict (Set.Ioc 0 a)) ∈ U}
  have hint := (integrable_abs_finalExtInv hM₁ hM₂ hind β T z₀).integrableOn (s := E)
  have hnn_int : 0 ≤ ∫ ω in E, |(finalExtInv β ω.1 ω.2 T z₀ : ℝ)| ∂P :=
    integral_nonneg fun _ ↦ abs_nonneg _
  have hnn_exp : 0 ≤ expectedFinalAbsPos lam₁ lam₂ β z (T - a) := by
    rw [expectedFinalAbsPos_def]; exact integral_nonneg fun _ ↦ abs_nonneg _
  have hlin := setLIntegral_abs_finalExtInv_eq_mul lam₁ lam₂ β a T z₀ z hU hae
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ abs_nonneg _)] at hlin
  have htoReal := congrArg ENNReal.toReal hlin
  rwa [ENNReal.toReal_ofReal hnn_int, ENNReal.toReal_mul, ← measureReal_def,
    ENNReal.toReal_ofReal hnn_exp] at htoReal

/-! ### 1. Floor Decomposition and Subadditivity (`\eqref{floor_lemma_step0}`–`\eqref{814}`) -/

private theorem length_filter_offline_events (μ₁ μ₂ : Measure ℝ≥0) (T : ℝ≥0) :
    ((arrivalEvents μ₁ μ₂ T).filter (fun ev ↦ ev.2)).length = arrivalCount μ₁ T := by
  have hperm := (List.mergeSort_perm (offlineEvents μ₁ T ++ onlineEvents μ₂ T)
    (fun a b ↦ decide (a.1 ≤ b.1))).filter (fun ev ↦ ev.2)
  rw [arrivalEvents_def, hperm.length_eq, List.filter_append]
  have hf1 : (offlineEvents μ₁ T).filter (fun ev ↦ ev.2) = offlineEvents μ₁ T := by
    rw [List.filter_eq_self]; rintro ev hev
    rw [offlineEvents_def, List.mem_map] at hev; rcases hev with ⟨_, _, rfl⟩; rfl
  have hf2 : (onlineEvents μ₂ T).filter (fun ev ↦ ev.2) = [] := by
    rw [List.filter_eq_nil_iff]; rintro ev hev
    rw [onlineEvents_def, List.mem_map] at hev; rcases hev with ⟨_, _, rfl⟩; simp
  rw [hf1, hf2, List.append_nil, offlineEvents_def, List.length_map, List.length_range]

private theorem ltEvalList_below_one_init {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) (m : ℕ) (δ : ℝ≥0) (hδ₂ : μ₂ {δ} = 0) :
    (ltEvalList 1 ((m : ℝ≥0) + δ) (m : ℤ) (arrivalEvents μ₁ μ₂ δ)).2.1 =
      (m : ℤ) - (arrivalCount μ₁ δ : ℤ) := by
  have honline_lt : ∀ ev ∈ arrivalEvents μ₁ μ₂ δ, ev.2 = false → ev.1 < δ := by
    rintro ⟨u, b⟩ hev hb; subst hb
    obtain ⟨⟨_, huδ⟩, hmu₂⟩ := (mem_arrivalEvents_iff hcfg δ (u, false)).mp hev
    refine lt_of_le_of_ne huδ fun h ↦ ?_
    subst h; simp only [Bool.cond_false, hδ₂] at hmu₂; exact zero_ne_one hmu₂
  have hfold : ∀ events : List (ℝ≥0 × Bool), (∀ ev ∈ events, ev.2 = false → ev.1 < δ) →
      (events.foldl (ltStep 1 ((m : ℝ≥0) + δ)) (m, (m : ℤ), 0, 0)).2.1 =
        (m : ℤ) - ((events.filter (fun ev ↦ ev.2)).length : ℤ) := by
    intro events hev
    induction events using List.reverseRecOn with
    | nil => simp
    | append_singleton xs ev ih =>
      have ihxs := ih fun x hx ↦ hev x (List.mem_append_left [ev] hx)
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.filter_append,
        List.length_append]
      generalize xs.foldl (ltStep 1 ((m : ℝ≥0) + δ)) (m, (m : ℤ), 0, 0) = st at ihxs ⊢
      rcases st with ⟨p, z, a₁, a₂⟩; dsimp only at ihxs; rcases ev with ⟨u, b⟩
      cases b
      · have hu_lt : u < δ := hev (u, false) (List.mem_append_right xs List.mem_cons_self) rfl
        have hnot : ¬ (0 < p ∧ 1 * ((((m : ℝ≥0) + δ : ℝ≥0) : ℝ) - (u : ℝ)) ≤ (z : ℝ)) := by
          rintro ⟨_, hle⟩
          have hz_le : (z : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : z ≤ (m : ℤ))
          push_cast at hle; linarith [show (u : ℝ) < δ from hu_lt]
        rw [ltStep_def]; simp only [Bool.false_eq_true, ↓reduceIte, hnot]
        simpa using ihxs
      · rw [ltStep_def]; simp only [↓reduceIte, List.filter_cons_of_pos, List.filter_nil,
          List.length_singleton]
        split_ifs <;> dsimp only <;> omega
  rw [ltEvalList_def]; simpa [length_filter_offline_events] using hfold _ honline_lt

private theorem ofReal_expectedFinalAbsPos_add_eq_tsum (lam₁ lam₂ : ℝ≥0) (m : ℕ) (δ : ℝ≥0) :
    ENNReal.ofReal (expectedFinalAbsPos lam₁ lam₂ 1 (m : ℤ) ((m : ℝ≥0) + δ)) =
      ∑' k : ℕ, poissonMeasure (δ * lam₁) {k} *
        ENNReal.ofReal (expectedFinalAbsPos lam₁ lam₂ 1 ((m : ℤ) - (k : ℤ)) (m : ℝ≥0)) := by
  let P := canonicalTwoClassMeasure lam₁ lam₂
  let s : ℝ≥0 := (m : ℝ≥0) + δ
  have hM₁ := isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂
  have hM₂ := isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂
  have hind := indepFun_canonicalTwoClass lam₁ lam₂
  let R : Measure ℝ≥0 × Measure ℝ≥0 → Measure ℝ≥0 × Measure ℝ≥0 :=
    fun ω ↦ (ω.1.restrict (Set.Ioc 0 δ), ω.2.restrict (Set.Ioc 0 δ))
  have hR_meas : Measurable R := ((measurable_restrict_set measurableSet_Ioc).comp
    measurable_fst).prodMk ((measurable_restrict_set measurableSet_Ioc).comp measurable_snd)
  let U : ℕ → Set (Measure ℝ≥0 × Measure ℝ≥0) := fun k ↦ {p | arrivalCount p.1 δ = k}
  have hU_meas (k : ℕ) : MeasurableSet (U k) :=
    (measurableSet_singleton k).preimage ((measurable_arrivalCount_at δ).comp measurable_fst)
  let A : ℕ → Set (Measure ℝ≥0 × Measure ℝ≥0) := fun k ↦ R ⁻¹' U k
  have hA_eq (k : ℕ) : A k = {ω | arrivalCount ω.1 δ = k} := by
    ext ω; simp only [A, U, R, Set.mem_preimage, Set.mem_ofPred_eq, arrivalCount_def,
      Measure.restrict_apply measurableSet_Ioc, Set.inter_self]
  have hA_disj : Pairwise fun i j ↦ Disjoint (A i) (A j) := fun i j hij ↦
    Set.disjoint_left.mpr fun ω hi hj ↦ by
      have hi' : arrivalCount ω.1 δ = i := by rwa [hA_eq] at hi
      have hj' : arrivalCount ω.1 δ = j := by rwa [hA_eq] at hj
      exact hij (hi'.symm.trans hj')
  have hA_univ : (⋃ k : ℕ, A k) = Set.univ := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, hA_eq]; exact ⟨_, rfl⟩
  rw [expectedFinalAbsPos_def, ofReal_integral_eq_lintegral_ofReal
      (integrable_abs_finalExtInv hM₁ hM₂ hind 1 s (m : ℤ)) (ae_of_all P fun _ ↦ abs_nonneg _)]
  change ∫⁻ ω, ENNReal.ofReal |(finalExtInv 1 ω.1 ω.2 s (m : ℤ) : ℝ)| ∂P = _
  rw [← Measure.restrict_univ (μ := P), ← hA_univ,
    lintegral_iUnion (fun k ↦ (hU_meas k).preimage hR_meas) hA_disj]
  have hsub : s - δ = (m : ℝ≥0) := add_tsub_cancel_right (m : ℝ≥0) δ
  have hlaw_cnt : HasLaw (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ arrivalCount ω.1 δ)
      (poissonMeasure (δ * lam₁)) P := by simpa [mul_comm] using hasLaw_arrivalCount hM₁ δ
  refine tsum_congr fun k ↦ ?_
  have hterm := setLIntegral_abs_finalExtInv_eq_mul lam₁ lam₂ 1 δ s (m : ℤ) ((m : ℤ) - (k : ℤ))
    (hU_meas k) (by
      filter_upwards [ae_isSimpleDisjointConfig hM₁ hM₂ hind, ae_singleton_zero hM₂ δ]
        with ω hcfg hδ₂ hmem
      have hk : arrivalCount ω.1 δ = k := by have : ω ∈ A k := hmem; rwa [hA_eq] at this
      rw [finalExtInv_eq_shift hcfg 1 le_add_self (m : ℤ),
        ltEvalList_below_one_init hcfg m δ hδ₂, hk, hsub])
  have hprob : P (A k) = poissonMeasure (δ * lam₁) {k} := by
    rw [hA_eq, ← hlaw_cnt.map_eq]
    exact (Measure.map_apply ((measurable_arrivalCount_at δ).comp measurable_fst)
      (measurableSet_singleton k)).symm
  change ∫⁻ ω in A k, ENNReal.ofReal |(finalExtInv 1 ω.1 ω.2 s (m : ℤ) : ℝ)| ∂P =
    P (A k) * ENNReal.ofReal (expectedFinalAbsPos lam₁ lam₂ 1 ((m : ℤ) - (k : ℤ)) (s - δ)) at hterm
  rwa [hprob, hsub] at hterm

/-- Exact conditioning expansion of `expectedFinalAbsPos lam₁ lam₂ 1 (m : ℤ) ((m : ℝ≥0) + δ)`
with respect to the Poisson(`δ * lam₁`) number of offline arrivals over the initial interval of
length `δ`. -/
theorem expectedFinalAbsPos_add_eq_tsum (lam₁ lam₂ : ℝ≥0) (m : ℕ) (δ : ℝ≥0) :
    expectedFinalAbsPos lam₁ lam₂ 1 (m : ℤ) ((m : ℝ≥0) + δ) =
      ∑' k : ℕ, (poissonMeasure (δ * lam₁)).real {k} *
        expectedFinalAbsPos lam₁ lam₂ 1 ((m : ℤ) - (k : ℤ)) (m : ℝ≥0) := by
  have hnn : 0 ≤ expectedFinalAbsPos lam₁ lam₂ 1 (m : ℤ) ((m : ℝ≥0) + δ) := by
    rw [expectedFinalAbsPos_def]; exact integral_nonneg fun _ ↦ abs_nonneg _
  have hne_top : ∀ k : ℕ, poissonMeasure (δ * lam₁) {k} *
      ENNReal.ofReal (expectedFinalAbsPos lam₁ lam₂ 1 ((m : ℤ) - (k : ℤ)) (m : ℝ≥0)) ≠ ∞ :=
    fun _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top
  have hto := congrArg ENNReal.toReal (ofReal_expectedFinalAbsPos_add_eq_tsum lam₁ lam₂ m δ)
  rw [ENNReal.toReal_ofReal hnn, ENNReal.tsum_toReal_eq hne_top] at hto; rw [hto]
  refine tsum_congr fun k ↦ ?_
  have hnn_k : 0 ≤ expectedFinalAbsPos lam₁ lam₂ 1 ((m : ℤ) - (k : ℤ)) (m : ℝ≥0) := by
    rw [expectedFinalAbsPos_def]; exact integral_nonneg fun _ ↦ abs_nonneg _
  rw [ENNReal.toReal_mul, ← measureReal_def, ENNReal.toReal_ofReal hnn_k]

private theorem summable_poisson_mul_expectedFinalAbsPos (lam₁ lam₂ : ℝ≥0) (m : ℕ) (δ : ℝ≥0) :
    Summable (fun k : ℕ ↦ (poissonMeasure (δ * lam₁)).real {k} *
      expectedFinalAbsPos lam₁ lam₂ 1 ((m : ℤ) - (k : ℤ)) (m : ℝ≥0)) := by
  have htsum_ne : (∑' k : ℕ, poissonMeasure (δ * lam₁) {k} *
      ENNReal.ofReal (expectedFinalAbsPos lam₁ lam₂ 1 ((m : ℤ) - (k : ℤ)) (m : ℝ≥0))) ≠ ∞ := by
    rw [← ofReal_expectedFinalAbsPos_add_eq_tsum lam₁ lam₂ m δ]; exact ENNReal.ofReal_ne_top
  refine (ENNReal.summable_toReal htsum_ne).congr fun k ↦ ?_
  have hnn_k : 0 ≤ expectedFinalAbsPos lam₁ lam₂ 1 ((m : ℤ) - (k : ℤ)) (m : ℝ≥0) := by
    rw [expectedFinalAbsPos_def]; exact integral_nonneg fun _ ↦ abs_nonneg _
  rw [ENNReal.toReal_mul, ← measureReal_def, ENNReal.toReal_ofReal hnn_k]

/-- Conditioning expansion of `expectedFinalAbsPos lam₁ lam₂ 1 ⌊s⌋₊ s` over the fractional
initial interval of length `s - ⌊s⌋₊` for any `s : ℝ≥0`. -/
theorem expectedFinalAbsPos_floor_eq_tsum (lam₁ lam₂ : ℝ≥0) (s : ℝ≥0) :
    expectedFinalAbsPos lam₁ lam₂ 1 (⌊(s : ℝ)⌋₊ : ℤ) s =
      ∑' k : ℕ, (poissonMeasure ((s - (⌊(s : ℝ)⌋₊ : ℝ≥0)) * lam₁)).real {k} *
        expectedFinalAbsPos lam₁ lam₂ 1 ((⌊(s : ℝ)⌋₊ : ℤ) - (k : ℤ)) (⌊(s : ℝ)⌋₊ : ℝ≥0) := by
  have hle : (⌊(s : ℝ)⌋₊ : ℝ≥0) ≤ s := NNReal.coe_le_coe.mp (Nat.floor_le s.coe_nonneg)
  simpa only [add_tsub_cancel_of_le hle] using
    expectedFinalAbsPos_add_eq_tsum lam₁ lam₂ ⌊(s : ℝ)⌋₊ (s - (⌊(s : ℝ)⌋₊ : ℝ≥0))

/-- Conditioning expansion of `expectedFinalAbsPos lam₁ lam₂ 1 (m : ℤ) (m + 1)` over one unit of
elapsed time starting one unit below the `1`-line. -/
theorem expectedFinalAbsPos_succ_eq_tsum (lam₁ lam₂ : ℝ≥0) (m : ℕ) :
    expectedFinalAbsPos lam₁ lam₂ 1 (m : ℤ) ((m + 1 : ℕ) : ℝ≥0) =
      ∑' k : ℕ, (poissonMeasure lam₁).real {k} *
        expectedFinalAbsPos lam₁ lam₂ 1 ((m : ℤ) - (k : ℤ)) (m : ℝ≥0) := by
  simpa only [Nat.cast_add, Nat.cast_one, one_mul] using
    expectedFinalAbsPos_add_eq_tsum lam₁ lam₂ m 1

/-- Conditioning expansion of `expectedFinalAbsPos lam₁ lam₂ 1 ⌊s⌋₊ ⌈s⌉₊` over the interval of
length `⌈s⌉₊ - ⌊s⌋₊` for any `s : ℝ≥0`. -/
theorem expectedFinalAbsPos_ceil_eq_tsum (lam₁ lam₂ : ℝ≥0) (s : ℝ≥0) :
    expectedFinalAbsPos lam₁ lam₂ 1 (⌊(s : ℝ)⌋₊ : ℤ) (⌈(s : ℝ)⌉₊ : ℝ≥0) =
      ∑' k : ℕ, (poissonMeasure (((⌈(s : ℝ)⌉₊ : ℝ≥0) - (⌊(s : ℝ)⌋₊ : ℝ≥0)) * lam₁)).real {k} *
        expectedFinalAbsPos lam₁ lam₂ 1 ((⌊(s : ℝ)⌋₊ : ℤ) - (k : ℤ)) (⌊(s : ℝ)⌋₊ : ℝ≥0) := by
  have hle : (⌊(s : ℝ)⌋₊ : ℝ≥0) ≤ (⌈(s : ℝ)⌉₊ : ℝ≥0) := Nat.cast_le.mpr (Nat.floor_le_ceil (s : ℝ))
  simpa only [add_tsub_cancel_of_le hle] using expectedFinalAbsPos_add_eq_tsum lam₁ lam₂ ⌊(s : ℝ)⌋₊
    ((⌈(s : ℝ)⌉₊ : ℝ≥0) - (⌊(s : ℝ)⌋₊ : ℝ≥0))

/-- Floor-horizon subadditivity: when `(lam₁ : ℝ) < 1`, for every `s : ℝ≥0`,
`expectedFinalAbsPos lam₁ lam₂ 1 ⌊s⌋₊ s` is bounded above by the sum of its values at integer
horizons `⌊s⌋₊` and `⌈s⌉₊`. -/
theorem expectedFinalAbsPos_floor_le_add {lam₁ : ℝ≥0} (hlam₁ : (lam₁ : ℝ) < 1)
    (lam₂ : ℝ≥0) (s : ℝ≥0) :
    expectedFinalAbsPos lam₁ lam₂ 1 (⌊(s : ℝ)⌋₊ : ℤ) s ≤
      expectedFinalAbsPos lam₁ lam₂ 1 (⌊(s : ℝ)⌋₊ : ℤ) (⌊(s : ℝ)⌋₊ : ℝ≥0) +
        expectedFinalAbsPos lam₁ lam₂ 1 (⌊(s : ℝ)⌋₊ : ℤ) (⌈(s : ℝ)⌉₊ : ℝ≥0) := by
  let m : ℕ := ⌊(s : ℝ)⌋₊
  have hm_le : (m : ℝ≥0) ≤ s := NNReal.coe_le_coe.mp (Nat.floor_le s.coe_nonneg)
  rcases eq_or_lt_of_le hm_le with heq | hlt
  · change expectedFinalAbsPos lam₁ lam₂ 1 (m : ℤ) s ≤
      expectedFinalAbsPos lam₁ lam₂ 1 (m : ℤ) (m : ℝ≥0) +
        expectedFinalAbsPos lam₁ lam₂ 1 (m : ℤ) (⌈(s : ℝ)⌉₊ : ℝ≥0)
    rw [heq]
    have hnn : 0 ≤ expectedFinalAbsPos lam₁ lam₂ 1 (m : ℤ) (⌈(s : ℝ)⌉₊ : ℝ≥0) := by
      rw [expectedFinalAbsPos_def]; exact integral_nonneg fun _ ↦ abs_nonneg _
    linarith
  · let δ : ℝ≥0 := s - (m : ℝ≥0)
    have h1 : (s : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one (s : ℝ)
    have hδ_lt1 : (δ : ℝ) < 1 := by rw [NNReal.coe_sub hm_le, NNReal.coe_natCast]; linarith
    have hceil : ⌈(s : ℝ)⌉₊ = m + 1 := by
      rw [Nat.ceil_eq_iff (by omega : m + 1 ≠ 0)]
      exact ⟨by simpa using (NNReal.coe_lt_coe.mpr hlt), by push_cast; exact h1.le⟩
    rw [hceil, expectedFinalAbsPos_floor_eq_tsum, expectedFinalAbsPos_succ_eq_tsum]
    have hs1 := summable_poisson_mul_expectedFinalAbsPos lam₁ lam₂ m δ
    have hs2 := summable_poisson_mul_expectedFinalAbsPos lam₁ lam₂ m 1
    simp only [one_mul] at hs2
    rw [hs1.tsum_eq_zero_add, hs2.tsum_eq_zero_add]
    have h0_le1 : (poissonMeasure (δ * lam₁)).real {0} ≤ 1 := by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    have hΔ0_nn : 0 ≤ expectedFinalAbsPos lam₁ lam₂ 1 (m : ℤ) (m : ℝ≥0) := by
      rw [expectedFinalAbsPos_def]; exact integral_nonneg fun _ ↦ abs_nonneg _
    have hterm0_le : (poissonMeasure (δ * lam₁)).real {0} *
        expectedFinalAbsPos lam₁ lam₂ 1 ((m : ℤ) - (0 : ℕ)) (m : ℝ≥0) ≤
        expectedFinalAbsPos lam₁ lam₂ 1 (m : ℤ) (m : ℝ≥0) := by
      simpa using mul_le_of_le_one_left hΔ0_nn h0_le1
    have hterm0_nn : 0 ≤ (poissonMeasure lam₁).real {0} *
        expectedFinalAbsPos lam₁ lam₂ 1 ((m : ℤ) - (0 : ℕ)) (m : ℝ≥0) :=
      mul_nonneg measureReal_nonneg (by simpa using hΔ0_nn)
    have htail_le :
        (∑' k : ℕ, (poissonMeasure (δ * lam₁)).real {k + 1} *
          expectedFinalAbsPos lam₁ lam₂ 1 ((m : ℤ) - ((k + 1 : ℕ) : ℤ)) (m : ℝ≥0)) ≤
        ∑' k : ℕ, (poissonMeasure lam₁).real {k + 1} *
          expectedFinalAbsPos lam₁ lam₂ 1 ((m : ℤ) - ((k + 1 : ℕ) : ℤ)) (m : ℝ≥0) := by
      refine Summable.tsum_le_tsum (fun k ↦ ?_)
        ((summable_nat_add_iff 1).mpr hs1) ((summable_nat_add_iff 1).mpr hs2)
      have hnn_k : 0 ≤ expectedFinalAbsPos lam₁ lam₂ 1 ((m : ℤ) - ((k + 1 : ℕ) : ℤ)) (m : ℝ≥0) := by
        rw [expectedFinalAbsPos_def]; exact integral_nonneg fun _ ↦ abs_nonneg _
      refine mul_le_mul_of_nonneg_right ?_ hnn_k
      rcases eq_or_ne lam₁ 0 with rfl | hlam_ne
      · simp
      · refine (poissonMeasure_real_lt_of_lt ?_ hlam₁.le (by omega : 1 ≤ k + 1)).le
        rw [← NNReal.coe_lt_coe, NNReal.coe_mul]
        exact mul_lt_of_lt_one_left (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hlam_ne)) hδ_lt1
    change (poissonMeasure (δ * lam₁)).real {0} * _ + _ ≤ _; linarith

/-! ### 2. Conditional Regret Bounds via Stopping at First Crossing and Hitting -/

private noncomputable def hitGridRem (β : ℝ) (m : ℕ) : ℝ≥0 := (m : ℝ≥0) / Real.toNNReal β

private noncomputable def hitGridElapsed (β : ℝ) (T : ℝ≥0) (m : ℕ) : ℝ≥0 := T - hitGridRem β m

private theorem hitGridRem_props {β : ℝ} (hβ : 0 < β) {n : ℕ} (m : ℕ) {T : ℝ≥0}
    (hn : (n : ℝ) < β * (T : ℝ)) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    0 < hitGridRem β m ∧ hitGridRem β m < T ∧
      β * (hitGridRem β m : ℝ) = (m : ℝ) ∧ T - hitGridElapsed β T m = hitGridRem β m := by
  have hpos : 0 < hitGridRem β m := div_pos (Nat.cast_pos.mpr (by omega)) (Real.toNNReal_pos.mpr hβ)
  have hmul : β * (hitGridRem β m : ℝ) = (m : ℝ) := by
    rw [hitGridRem, NNReal.coe_div, Real.coe_toNNReal β hβ.le, NNReal.coe_natCast,
      mul_div_cancel₀ _ hβ.ne']
  have hlt : hitGridRem β m < T := NNReal.coe_lt_coe.mp
    (lt_of_mul_lt_mul_left (by linarith [Nat.cast_le (α := ℝ).mpr hmn]) hβ.le)
  exact ⟨hpos, hlt, hmul, tsub_tsub_cancel_of_le hlt.le⟩

private theorem prefix_append_singleton_eq_arrivalEvents {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {u : ℝ≥0} (xs suf : List (ℝ≥0 × Bool))
    (ev : ℝ≥0 × Bool) (heq : arrivalEvents μ₁ μ₂ u = xs ++ ev :: suf) :
    xs ++ [ev] = arrivalEvents μ₁ μ₂ ev.1 := by
  have hmem : ev ∈ arrivalEvents μ₁ μ₂ u := heq ▸ List.mem_append_right xs List.mem_cons_self
  have hvu : ev.1 ≤ u := ((mem_arrivalEvents_iff hcfg u ev).mp hmem).1.2
  have hp := pairwise_lt_arrivalEvents hcfg u; rw [heq] at hp
  rw [← filter_le_arrivalEvents hcfg hvu, heq, List.filter_append, List.filter_cons]
  have hf_xs : xs.filter (fun x ↦ decide (x.1 ≤ ev.1)) = xs := List.filter_eq_self.mpr fun x hx ↦
    decide_eq_true ((List.pairwise_append.mp hp).2.2 x hx ev List.mem_cons_self).le
  have hf_suf : suf.filter (fun x ↦ decide (x.1 ≤ ev.1)) = [] := List.filter_eq_nil_iff.mpr
    fun y hy ↦ by
      simp only [decide_eq_true_eq, not_le]
      exact (List.pairwise_cons.mp (List.pairwise_append.mp hp).2.1).1 y hy
  simp [hf_xs, hf_suf]

private theorem prefix_offline_eq_arrivalCount_of_online {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {u v : ℝ≥0} (xs suf : List (ℝ≥0 × Bool))
    (heq : arrivalEvents μ₁ μ₂ u = xs ++ (v, false) :: suf) :
    (xs.filter (fun ev ↦ ev.2)).length = arrivalCount μ₁ v := by
  have hlen := congrArg (fun L ↦ (L.filter (fun ev ↦ ev.2)).length)
    (prefix_append_singleton_eq_arrivalEvents hcfg xs suf (v, false) heq)
  simpa [List.filter_append, length_filter_offline_events] using hlen

private theorem ltEvalList_no_online_of_below {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) (β : ℝ) (n : ℕ) (T u : ℝ≥0)
    (hbelow : ∀ v : ℝ≥0, (v, false) ∈ arrivalEvents μ₁ μ₂ u →
      (n : ℝ) - (arrivalCount μ₁ v : ℝ) < β * ((T : ℝ) - (v : ℝ))) :
    (ltEvalList β T n (arrivalEvents μ₁ μ₂ u)).2.1 = (n : ℤ) - (arrivalCount μ₁ u : ℤ) := by
  have hpref : ∀ pref suf : List (ℝ≥0 × Bool), arrivalEvents μ₁ μ₂ u = pref ++ suf →
      (pref.foldl (ltStep β T) (n, (n : ℤ), 0, 0)).2.1 =
        (n : ℤ) - ((pref.filter (fun ev ↦ ev.2)).length : ℤ) := by
    intro pref
    induction pref using List.reverseRecOn with
    | nil => intro _ _; simp
    | append_singleton xs ev ih =>
      intro suf heq
      have heq' : arrivalEvents μ₁ μ₂ u = xs ++ ev :: suf := by simpa [List.append_assoc] using heq
      have ihxs := ih (ev :: suf) heq'
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.filter_append,
        List.length_append]
      generalize xs.foldl (ltStep β T) (n, (n : ℤ), 0, 0) = st at ihxs ⊢
      rcases st with ⟨p, z, a₁, a₂⟩; dsimp only at ihxs; rcases ev with ⟨v, b⟩
      cases b
      · have hcnt_v := prefix_offline_eq_arrivalCount_of_online hcfg xs suf heq'
        have hlt_v := hbelow v (heq' ▸ List.mem_append_right xs List.mem_cons_self)
        have hncond : ¬ (0 < p ∧ β * ((T : ℝ) - (v : ℝ)) ≤ (z : ℝ)) := by
          rintro ⟨_, hle⟩
          have hzR : (z : ℝ) = (n : ℝ) - (arrivalCount μ₁ v : ℝ) := by
            rw [ihxs, hcnt_v]; push_cast; ring
          linarith
        rw [ltStep_def]; simp only [Bool.false_eq_true, ↓reduceIte, hncond]; simpa using ihxs
      · rw [ltStep_def]; simp only [↓reduceIte]
        have hf1 : ([(v, true)].filter (fun x ↦ x.2)).length = 1 := by simp
        rw [hf1]; split_ifs <;> dsimp only <;> omega
  rw [ltEvalList_def, Int.toNat_natCast, hpref (arrivalEvents μ₁ μ₂ u) [] (List.append_nil _).symm,
    length_filter_offline_events]

private def belowHitPreSet (β : ℝ) (n : ℕ) (T : ℝ≥0) (m : ℕ) : Set (Measure ℝ≥0 × Measure ℝ≥0) :=
  {p | arrivalCount p.1 (hitGridElapsed β T m) ≤ n - m ∧
    ∀ k ∈ Finset.Icc (m + 1) n, n - k < arrivalCount p.1 (hitGridElapsed β T k)}

private theorem measurableSet_belowHitPreSet (β : ℝ) (n : ℕ) (T : ℝ≥0) (m : ℕ) :
    MeasurableSet (belowHitPreSet β n T m) := by
  have hset : belowHitPreSet β n T m =
      {p : Measure ℝ≥0 × Measure ℝ≥0 | arrivalCount p.1 (hitGridElapsed β T m) ≤ n - m} ∩
      ⋂ k ∈ Finset.Icc (m + 1) n,
        {p : Measure ℝ≥0 × Measure ℝ≥0 | n - k < arrivalCount p.1 (hitGridElapsed β T k)} := by
    ext p; simp [belowHitPreSet]
  rw [hset]
  exact (measurableSet_le ((measurable_arrivalCount_at _).comp measurable_fst)
    measurable_const).inter (Finset.measurableSet_biInter _ fun _ _ ↦
      measurableSet_lt measurable_const ((measurable_arrivalCount_at _).comp measurable_fst))

private theorem preimage_restrict_belowHitPreSet (β : ℝ) (n : ℕ) (T : ℝ≥0) (m : ℕ) :
    {ω : Measure ℝ≥0 × Measure ℝ≥0 |
      (ω.1.restrict (Set.Ioc 0 (hitGridElapsed β T m)),
        ω.2.restrict (Set.Ioc 0 (hitGridElapsed β T m))) ∈ belowHitPreSet β n T m} =
    belowHitPreSet β n T m := by
  ext ω; simp only [belowHitPreSet, Set.mem_ofPred_eq, arrivalCount_def,
    Measure.restrict_apply measurableSet_Ioc, Set.inter_self]
  refine and_congr_right fun _ ↦ forall₂_congr fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hel_le : hitGridElapsed β T k ≤ hitGridElapsed β T m :=
    tsub_le_tsub_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le) T
  rw [Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right hel_le)]

private theorem belowHitPreSet_characterization {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {β : ℝ} (hβ : 0 < β) {n : ℕ} {T : ℝ≥0}
    (hn : (n : ℝ) < β * (T : ℝ)) (hnoatom : ∀ m ∈ Finset.Icc 1 n, μ₂ {hitGridElapsed β T m} = 0) :
    ((∃ t ∈ Set.Ioc (0 : ℝ≥0) T, (samplePath β n μ₁ μ₂ T t : ℝ) = β * (t : ℝ)) ↔
      (μ₁, μ₂) ∈ ⋃ m ∈ Finset.Icc 1 n, belowHitPreSet β n T m) ∧
    ((μ₁, μ₂) ∉ ⋃ m ∈ Finset.Icc 1 n, belowHitPreSet β n T m →
      (∀ t ∈ Set.Ioc (0 : ℝ≥0) T, (n : ℝ) - (arrivalCount μ₁ (T - t) : ℝ) < β * (t : ℝ)) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ≥0) T, (samplePath β n μ₁ μ₂ T t : ℝ) < β * (t : ℝ))) ∧
    (∀ m ∈ Finset.Icc 1 n, (μ₁, μ₂) ∈ belowHitPreSet β n T m →
      samplePath β n μ₁ μ₂ T (hitGridRem β m) = (m : ℤ)) := by
  have := hcfg.1
  have h_on_Fm : ∀ m ∈ Finset.Icc 1 n, (μ₁, μ₂) ∈ belowHitPreSet β n T m →
      samplePath β n μ₁ μ₂ T (hitGridRem β m) = (m : ℤ) := by
    intro m hm ⟨hle_m, hgt_k⟩; rw [Finset.mem_Icc] at hm; dsimp only at hle_m hgt_k
    obtain ⟨ht_pos, ht_lt, hmul_m, _⟩ := hitGridRem_props hβ m hn hm.1 hm.2
    have heq_cnt : arrivalCount μ₁ (hitGridElapsed β T m) = n - m := by
      rcases eq_or_lt_of_le hm.2 with rfl | hmlt
      · simp only [tsub_self] at hle_m ⊢; exact Nat.eq_zero_of_le_zero hle_m
      · have hgt := hgt_k (m + 1) (Finset.mem_Icc.mpr ⟨le_rfl, hmlt⟩)
        have hel_le : hitGridElapsed β T (m + 1) ≤ hitGridElapsed β T m :=
          tsub_le_tsub_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le) T
        have hmono := arrivalCount_mono (μ := μ₁) hel_le; omega
    have hbelow_v : ∀ v : ℝ≥0, (v, false) ∈ arrivalEvents μ₁ μ₂ (hitGridElapsed β T m) →
        (n : ℝ) - (arrivalCount μ₁ v : ℝ) < β * ((T : ℝ) - (v : ℝ)) := by
      intro v hv
      obtain ⟨⟨_, hvu⟩, hv_mu₂⟩ :=
        (mem_arrivalEvents_iff hcfg (hitGridElapsed β T m) (v, false)).mp hv
      have hv_ne : v ≠ hitGridElapsed β T m := fun h ↦ by
        subst h; simp only [Bool.cond_false, hnoatom m (Finset.mem_Icc.mpr hm)] at hv_mu₂
        exact zero_ne_one hv_mu₂
      have hv_lt : v < hitGridElapsed β T m := lt_of_le_of_ne hvu hv_ne
      by_contra! hge
      have hrem_gt : (hitGridRem β m : ℝ) < (T : ℝ) - (v : ℝ) := by
        have hvR : (v : ℝ) < (hitGridElapsed β T m : ℝ) := NNReal.coe_lt_coe.mpr hv_lt
        rw [hitGridElapsed, NNReal.coe_sub ht_lt.le] at hvR; linarith
      have hm_lt_diff : (m : ℝ) < (n : ℝ) - (arrivalCount μ₁ v : ℝ) := by
        linarith [mul_lt_mul_of_pos_left hrem_gt hβ]
      have hcnt_lt : arrivalCount μ₁ v < n - m := by
        have hZ : (m : ℤ) < (n : ℤ) - (arrivalCount μ₁ v : ℤ) := by exact_mod_cast hm_lt_diff
        omega
      set k : ℕ := n - arrivalCount μ₁ v
      obtain ⟨_, htk_lt, hmul_k, _⟩ := hitGridRem_props hβ k hn (by omega) (by omega)
      have hkR : (k : ℝ) = (n : ℝ) - (arrivalCount μ₁ v : ℝ) := by
        have hk_eqR : (k : ℝ) + (arrivalCount μ₁ v : ℝ) = (n : ℝ) := by
          exact_mod_cast (by omega : k + arrivalCount μ₁ v = n)
        linarith
      have hrem_le_tk : (T : ℝ) - (v : ℝ) ≤ (hitGridRem β k : ℝ) :=
        le_of_mul_le_mul_left (by linarith) hβ
      have huk_le_v : hitGridElapsed β T k ≤ v := NNReal.coe_le_coe.mp (by
        rw [show (hitGridElapsed β T k : ℝ) = (T : ℝ) - hitGridRem β k from
          NNReal.coe_sub htk_lt.le]
        linarith)
      have := arrivalCount_mono (μ := μ₁) huk_le_v
      have := hgt_k k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩); omega
    rw [samplePath_def]
    change (ltEvalList β T n (arrivalEvents μ₁ μ₂ (hitGridElapsed β T m))).2.1 = (m : ℤ)
    rw [ltEvalList_no_online_of_below hcfg β n T _ hbelow_v, heq_cnt]; omega
  have h_not_union : (μ₁, μ₂) ∉ ⋃ m ∈ Finset.Icc 1 n, belowHitPreSet β n T m →
      (∀ t ∈ Set.Ioc (0 : ℝ≥0) T, (n : ℝ) - (arrivalCount μ₁ (T - t) : ℝ) < β * (t : ℝ)) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ≥0) T, (samplePath β n μ₁ μ₂ T t : ℝ) < β * (t : ℝ)) := by
    intro hnot
    have hall_gt : ∀ m ∈ Finset.Icc 1 n, n - m < arrivalCount μ₁ (hitGridElapsed β T m) := by
      by_contra! hex; rcases hex with ⟨m, hm, hle⟩
      let S := (Finset.Icc 1 n).filter (fun m ↦ arrivalCount μ₁ (hitGridElapsed β T m) ≤ n - m)
      have hSne : S.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm, hle⟩⟩
      obtain ⟨hmStar_Icc, hmStar_le⟩ := Finset.mem_filter.mp (Finset.max'_mem S hSne)
      refine hnot (Set.mem_iUnion₂.mpr ⟨S.max' hSne, hmStar_Icc, hmStar_le, fun k hk ↦ ?_⟩)
      by_contra! hle_k; dsimp only at hle_k
      have hk_Icc : k ∈ Finset.Icc 1 n := by rw [Finset.mem_Icc] at hk hmStar_Icc ⊢; omega
      have hk_le_max := Finset.le_max' S k (Finset.mem_filter.mpr ⟨hk_Icc, hle_k⟩)
      rw [Finset.mem_Icc] at hk; omega
    have hbelow_all : ∀ t ∈ Set.Ioc (0 : ℝ≥0) T,
        (n : ℝ) - (arrivalCount μ₁ (T - t) : ℝ) < β * (t : ℝ) := by
      intro t ⟨ht0, _⟩; by_contra! hge
      have hltR : (0 : ℝ) < (n : ℝ) - (arrivalCount μ₁ (T - t) : ℝ) :=
        (mul_pos hβ (NNReal.coe_pos.mpr ht0)).trans_le hge
      have hcnt_lt_n : arrivalCount μ₁ (T - t) < n := by
        have hltZ : (arrivalCount μ₁ (T - t) : ℤ) < (n : ℤ) := by exact_mod_cast sub_pos.mp hltR
        omega
      set k : ℕ := n - arrivalCount μ₁ (T - t)
      obtain ⟨_, _, hmul_k, _⟩ := hitGridRem_props hβ k hn (by omega) (by omega)
      have hkR : (k : ℝ) = (n : ℝ) - (arrivalCount μ₁ (T - t) : ℝ) := by
        have hk_eqR : (k : ℝ) + (arrivalCount μ₁ (T - t) : ℝ) = (n : ℝ) := by
          exact_mod_cast (by omega : k + arrivalCount μ₁ (T - t) = n)
        linarith
      have ht_le_tk : t ≤ hitGridRem β k :=
        NNReal.coe_le_coe.mp (le_of_mul_le_mul_left (by linarith) hβ)
      have hmono_k : arrivalCount μ₁ (hitGridElapsed β T k) ≤ arrivalCount μ₁ (T - t) :=
        arrivalCount_mono (μ := μ₁) (tsub_le_tsub_left ht_le_tk T)
      have := hall_gt k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩); omega
    refine ⟨hbelow_all, fun t ⟨ht0, htT⟩ ↦ ?_⟩
    have hno_on : ∀ v : ℝ≥0, (v, false) ∈ arrivalEvents μ₁ μ₂ (T - t) →
        (n : ℝ) - (arrivalCount μ₁ v : ℝ) < β * ((T : ℝ) - (v : ℝ)) := by
      intro v hv
      have hvu : (v : ℝ) ≤ ((T - t : ℝ≥0) : ℝ) :=
        ((mem_arrivalEvents_iff hcfg (T - t) (v, false)).mp hv).1.2
      rw [NNReal.coe_sub htT] at hvu
      have hv_lt_T : v < T := NNReal.coe_lt_coe.mp (by linarith [NNReal.coe_pos.mpr ht0])
      have hb := hbelow_all (T - v) ⟨tsub_pos_of_lt hv_lt_T, tsub_le_self⟩
      rwa [tsub_tsub_cancel_of_le hv_lt_T.le, NNReal.coe_sub hv_lt_T.le] at hb
    rw [samplePath_def, ltEvalList_no_online_of_below hcfg β n T (T - t) hno_on]
    simpa [Int.cast_sub, Int.cast_natCast] using hbelow_all t ⟨ht0, htT⟩
  refine ⟨⟨fun ⟨t, ht, heq⟩ ↦ by by_contra hnot; exact ((h_not_union hnot).2 t ht).ne heq,
    fun hmem ↦ ?_⟩, h_not_union, h_on_Fm⟩
  obtain ⟨m, hm, hmem_m⟩ := Set.mem_iUnion₂.mp hmem; have hm' := Finset.mem_Icc.mp hm
  obtain ⟨ht_pos, ht_lt, hmul_m, _⟩ := hitGridRem_props hβ m hn hm'.1 hm'.2
  exact ⟨hitGridRem β m, ⟨ht_pos, ht_lt.le⟩, by rw [h_on_Fm m hm hmem_m, Int.cast_natCast, hmul_m]⟩

private theorem ae_finset_forall {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {p : ι → Ω → Prop} (hp : ∀ i ∈ s, ∀ᵐ ω ∂P, p i ω) :
    ∀ᵐ ω ∂P, ∀ i ∈ s, p i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    filter_upwards [hp a (Finset.mem_insert_self a s),
      ih fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)] with ω ha hs i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact ha
    · exact hs i hi'

/-- Below-line conditional regret bound: if `0 < β`, `0 ≤ p₂ ≤ p₁`, and
`expectedFinalAbsPos lam₁ lam₂ β (m : ℤ) ((m : ℝ≥0) / Real.toNNReal β) ≤ C₀` for every `m : ℕ`,
then starting strictly below the `β`-line (`(n : ℝ) < β * (T : ℝ)`), expected regret is bounded by
`p₁ * C₀` times the probability that `samplePath` hits the `β`-line on `(0, T]`. -/
theorem regret_below_le_mul_prob_hit {p₁ p₂ : ℝ} (hp₂ : 0 ≤ p₂) (hp : p₂ ≤ p₁)
    {lam₁ lam₂ : ℝ≥0} {β C₀ : ℝ} (hβ : 0 < β)
    (hon : ∀ m : ℕ, expectedFinalAbsPos lam₁ lam₂ β (m : ℤ) ((m : ℝ≥0) / Real.toNNReal β) ≤ C₀)
    {n : ℕ} {T : ℝ≥0} (hn : (n : ℝ) < β * (T : ℝ)) :
    regret p₁ p₂ lam₁ lam₂ β n T ≤ p₁ * C₀ * (canonicalTwoClassMeasure lam₁ lam₂).real
      {ω | ∃ t ∈ Set.Ioc (0 : ℝ≥0) T, (samplePath β n ω.1 ω.2 T t : ℝ) = β * (t : ℝ)} := by
  let P := canonicalTwoClassMeasure lam₁ lam₂
  have hM₁ := isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂
  have hM₂ := isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂
  have hind := indepFun_canonicalTwoClass lam₁ lam₂
  have hp₁ : 0 ≤ p₁ := hp₂.trans hp
  let Hit : Set (Measure ℝ≥0 × Measure ℝ≥0) :=
    {ω | ∃ t ∈ Set.Ioc (0 : ℝ≥0) T, (samplePath β n ω.1 ω.2 T t : ℝ) = β * (t : ℝ)}
  let F : Set (Measure ℝ≥0 × Measure ℝ≥0) := ⋃ m ∈ Finset.Icc 1 n, belowHitPreSet β n T m
  have hF_meas : MeasurableSet F :=
    Finset.measurableSet_biUnion _ fun m _ ↦ measurableSet_belowHitPreSet β n T m
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 n) : Set ℕ) (belowHitPreSet β n T) := by
    intro m₁ hm₁ m₂ hm₂ hne; rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (h1.2 m₂ (Finset.mem_Icc.mpr ⟨hlt, (Finset.mem_Icc.mp hm₂).2⟩)).not_ge h2.1
    · exact (h2.2 m₁ (Finset.mem_Icc.mpr ⟨hlt, (Finset.mem_Icc.mp hm₁).2⟩)).not_ge h1.1
  have hae_noatom : ∀ᵐ ω ∂P, ∀ m ∈ Finset.Icc 1 n, ω.2 {hitGridElapsed β T m} = 0 :=
    ae_finset_forall _ fun m _ ↦ ae_singleton_zero hM₂ (hitGridElapsed β T m)
  have hHit_ae : Hit =ᵐ[P] F := by
    filter_upwards [ae_isSimpleDisjointConfig hM₁ hM₂ hind, hae_noatom] with ω hcfg hna
    exact (belowHitPreSet_characterization hcfg hβ hn hna).1
  have hreg_ae : (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
      hindsightRevenue p₁ p₂ n ω.1 ω.2 T - policyRevenue p₁ p₂ β n ω.1 ω.2 T) ≤ᵐ[P]
      fun ω ↦ p₁ * F.indicator (fun ω ↦ |(finalExtInv β ω.1 ω.2 T n : ℝ)|) ω := by
    filter_upwards [ae_isSimpleDisjointConfig hM₁ hM₂ hind, hae_noatom] with ω hcfg hna
    by_cases hmem : ω ∈ F
    · rw [Set.indicator_of_mem hmem]; exact pathwise_regret_le_mul_abs hp₂ hp β n ω.1 ω.2 T
    · rw [Set.indicator_of_notMem hmem, mul_zero, hindsight_optimal_of_below_line hcfg p₁ p₂ β n T
        (((belowHitPreSet_characterization hcfg hβ hn hna).2.1 hmem).1), sub_self]
  have hint_abs := integrable_abs_finalExtInv hM₁ hM₂ hind β T n
  have h1 : regret p₁ p₂ lam₁ lam₂ β n T ≤
      p₁ * ∫ ω, F.indicator (fun ω ↦ |(finalExtInv β ω.1 ω.2 T n : ℝ)|) ω ∂P := by
    rw [regret_def, ← integral_const_mul]
    exact integral_mono_ae (integrable_hindsight_sub_policyRevenue hM₁ hM₂ hind p₁ p₂ β n T)
      ((hint_abs.indicator hF_meas).const_mul p₁) hreg_ae
  have h3 : ∀ m ∈ Finset.Icc 1 n,
      ∫ ω in belowHitPreSet β n T m, |(finalExtInv β ω.1 ω.2 T n : ℝ)| ∂P ≤
        P.real (belowHitPreSet β n T m) * C₀ := by
    intro m hm; have hm' := Finset.mem_Icc.mp hm
    obtain ⟨_, _, _, hT_sub⟩ := hitGridRem_props hβ m hn hm'.1 hm'.2
    have hpre := preimage_restrict_belowHitPreSet β n T m
    have heq_int := setIntegral_abs_finalExtInv_eq_mul lam₁ lam₂ β (hitGridElapsed β T m) T
      (n : ℤ) (m : ℤ) (measurableSet_belowHitPreSet β n T m) (by
        filter_upwards [ae_isSimpleDisjointConfig hM₁ hM₂ hind, hae_noatom] with ω hcfg hna hω
        have hω' : ω ∈ belowHitPreSet β n T m := by rwa [← hpre]
        rw [finalExtInv_eq_shift_samplePath hcfg β (a := hitGridElapsed β T m) tsub_le_self n,
          hT_sub, (belowHitPreSet_characterization hcfg hβ hn hna).2.2 m hm hω'])
    rw [hpre, hT_sub] at heq_int
    change ∫ ω in belowHitPreSet β n T m, |(finalExtInv β ω.1 ω.2 T n : ℝ)| ∂P ≤ _
    rw [heq_int]; exact mul_le_mul_of_nonneg_left (hon m) measureReal_nonneg
  have h4 : ∫ ω, F.indicator (fun ω ↦ |(finalExtInv β ω.1 ω.2 T n : ℝ)|) ω ∂P ≤
      C₀ * P.real Hit := by
    rw [integral_indicator hF_meas, integral_biUnion_finset (Finset.Icc 1 n)
      (fun m _ ↦ measurableSet_belowHitPreSet β n T m) hdisj (fun _ _ ↦ hint_abs.integrableOn),
      measureReal_congr hHit_ae,
      show P.real F = ∑ m ∈ Finset.Icc 1 n, P.real (belowHitPreSet β n T m) from
        measureReal_biUnion_finset hdisj (fun m _ ↦ measurableSet_belowHitPreSet β n T m),
      Finset.mul_sum]
    exact (Finset.sum_le_sum h3).trans_eq (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ C₀)
  calc
    regret p₁ p₂ lam₁ lam₂ β n T
      ≤ p₁ * ∫ ω, F.indicator (fun ω ↦ |(finalExtInv β ω.1 ω.2 T n : ℝ)|) ω ∂P := h1
    _ ≤ p₁ * (C₀ * P.real Hit) := mul_le_mul_of_nonneg_left h4 hp₁
    _ = p₁ * C₀ * P.real Hit := (mul_assoc p₁ C₀ _).symm

private theorem length_arrivalEvents_eq_add (μ₁ μ₂ : Measure ℝ≥0) (u : ℝ≥0) :
    (arrivalEvents μ₁ μ₂ u).length = arrivalCount μ₁ u + arrivalCount μ₂ u := by
  rw [arrivalEvents_def, List.length_mergeSort, List.length_append, offlineEvents_def,
    onlineEvents_def, List.length_map, List.length_range, List.length_map, List.length_range]

private theorem prefix_length_succ_eq_total_arrivalCount {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {u : ℝ≥0} (xs suf : List (ℝ≥0 × Bool))
    (ev : ℝ≥0 × Bool) (heq : arrivalEvents μ₁ μ₂ u = xs ++ ev :: suf) :
    xs.length + 1 = arrivalCount μ₁ ev.1 + arrivalCount μ₂ ev.1 := by
  have hlen := congrArg List.length (prefix_append_singleton_eq_arrivalEvents hcfg xs suf ev heq)
  simpa [length_arrivalEvents_eq_add] using hlen

private theorem raw_le_samplePath (β : ℝ) (n : ℕ) (μ₁ μ₂ : Measure ℝ≥0) (T t : ℝ≥0) :
    (n : ℤ) - ((arrivalCount μ₁ (T - t) : ℤ) + (arrivalCount μ₂ (T - t) : ℤ)) ≤
      samplePath β n μ₁ μ₂ T t := by
  have hfold : ∀ events : List (ℝ≥0 × Bool),
      (n : ℤ) - (events.length : ℤ) ≤ (events.foldl (ltStep β T) (n, (n : ℤ), 0, 0)).2.1 := by
    intro events
    induction events using List.reverseRecOn with
    | nil => simp
    | append_singleton xs ev ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_singleton]
      generalize xs.foldl (ltStep β T) (n, (n : ℤ), 0, 0) = st at ih ⊢
      rcases st with ⟨p, z, a₁, a₂⟩; rcases ev with ⟨v, b⟩; dsimp only at ih; rw [ltStep_def]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        (split_ifs <;> dsimp only <;> omega)
  rw [samplePath_def, ltEvalList_def, Int.toNat_natCast, ← Nat.cast_add,
    ← length_arrivalEvents_eq_add]
  exact hfold _

private theorem ltEvalList_all_accept_of_before {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) (β : ℝ) (n : ℕ) (T u : ℝ≥0)
    (hcond : ∀ ev ∈ arrivalEvents μ₁ μ₂ u, arrivalCount μ₁ ev.1 + arrivalCount μ₂ ev.1 ≤ n ∧
      β * ((T : ℝ) - (ev.1 : ℝ)) ≤
        (n : ℝ) - (((arrivalCount μ₁ ev.1 + arrivalCount μ₂ ev.1) - 1 : ℕ) : ℝ)) :
    (ltEvalList β T n (arrivalEvents μ₁ μ₂ u)).2.1 =
      (n : ℤ) - ((arrivalCount μ₁ u : ℤ) + (arrivalCount μ₂ u : ℤ)) := by
  have hpref : ∀ pref suf : List (ℝ≥0 × Bool), arrivalEvents μ₁ μ₂ u = pref ++ suf →
      (pref.foldl (ltStep β T) (n, (n : ℤ), 0, 0)).1 = n - pref.length ∧
      (pref.foldl (ltStep β T) (n, (n : ℤ), 0, 0)).2.1 = (n : ℤ) - (pref.length : ℤ) := by
    intro pref
    induction pref using List.reverseRecOn with
    | nil => intro _ _; simp
    | append_singleton xs ev ih =>
      intro suf heq
      have heq' : arrivalEvents μ₁ μ₂ u = xs ++ ev :: suf := by simpa [List.append_assoc] using heq
      obtain ⟨hp, hz⟩ := ih (ev :: suf) heq'
      have hcnt := prefix_length_succ_eq_total_arrivalCount hcfg xs suf ev heq'
      obtain ⟨hle_n, hge_β⟩ := hcond ev (heq' ▸ List.mem_append_right xs List.mem_cons_self)
      rw [← hcnt] at hle_n hge_β; rw [Nat.add_sub_cancel] at hge_β
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_singleton]
      generalize xs.foldl (ltStep β T) (n, (n : ℤ), 0, 0) = st at hp hz ⊢
      rcases st with ⟨p, z, a₁, a₂⟩; dsimp only at hp hz
      have hp_pos : 0 < p := by omega
      have hz_ge : β * ((T : ℝ) - (ev.1 : ℝ)) ≤ (z : ℝ) := by
        have hzR : (z : ℝ) = (n : ℝ) - (xs.length : ℝ) := by rw [hz]; push_cast; ring
        linarith
      rcases ev with ⟨v, b⟩; rw [ltStep_def]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, hp_pos, hz_ge, and_self] <;>
        exact ⟨by omega, by omega⟩
  rw [ltEvalList_def, Int.toNat_natCast,
    (hpref (arrivalEvents μ₁ μ₂ u) [] (List.append_nil _).symm).2,
    length_arrivalEvents_eq_add, Nat.cast_add]

private noncomputable def dyadicPt (T : ℝ≥0) (N j : ℕ) : ℝ≥0 := (j : ℝ≥0) / (2 ^ N : ℝ≥0) * T

private noncomputable def totCnt (p : Measure ℝ≥0 × Measure ℝ≥0) (u : ℝ≥0) : ℕ :=
  arrivalCount p.1 u + arrivalCount p.2 u

private def aboveCrossPreSet (β : ℝ) (n : ℕ) (T : ℝ≥0) (N : ℕ) (r : Fin (2 ^ N)) :
    Set (Measure ℝ≥0 × Measure ℝ≥0) :=
  {p | r.1 + 1 < 2 ^ N ∧
    (∀ q : Fin (2 ^ N), q.1 < r.1 →
      β * ((T - dyadicPt T N q.1 : ℝ≥0) : ℝ) ≤ (n : ℝ) - (totCnt p (dyadicPt T N (q.1 + 1)) : ℝ)) ∧
    totCnt p (dyadicPt T N (r.1 + 1)) ≤ totCnt p (dyadicPt T N r.1) + 1 ∧
    β * ((T - dyadicPt T N r.1 : ℝ≥0) : ℝ) ≤ (n : ℝ) - (totCnt p (dyadicPt T N r.1) : ℝ) ∧
    (n : ℝ) - (totCnt p (dyadicPt T N (r.1 + 1)) : ℝ) <
      β * ((T - dyadicPt T N (r.1 + 1) : ℝ≥0) : ℝ)}

private theorem dyadicPt_mono (T : ℝ≥0) (N : ℕ) {i j : ℕ} (hij : i ≤ j) :
    dyadicPt T N i ≤ dyadicPt T N j :=
  mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) zero_le) zero_le

private theorem dyadicPt_le_self (T : ℝ≥0) (N : ℕ) {j : ℕ} (hj : j ≤ 2 ^ N) :
    dyadicPt T N j ≤ T := by
  have hj' : (j : ℝ≥0) ≤ 2 ^ N := by exact_mod_cast hj
  simpa [dyadicPt] using mul_le_mul_of_nonneg_right (div_le_one_of_le₀ hj' zero_le)
    (zero_le : (0 : ℝ≥0) ≤ T)

private theorem dyadicPt_lt_self {T : ℝ≥0} (hT : 0 < T) (N : ℕ) {j : ℕ} (hj : j < 2 ^ N) :
    dyadicPt T N j < T := by
  have hj' : (j : ℝ≥0) < 2 ^ N := by exact_mod_cast hj
  simpa [dyadicPt] using mul_lt_mul_of_pos_right ((div_lt_one (pow_pos (by norm_num) N)).mpr hj') hT

private theorem measurable_totCnt (u : ℝ≥0) :
    Measurable fun p : Measure ℝ≥0 × Measure ℝ≥0 ↦ totCnt p u :=
  ((measurable_arrivalCount_at u).comp measurable_fst).add
    ((measurable_arrivalCount_at u).comp measurable_snd)

private theorem measurableSet_aboveCrossPreSet (β : ℝ) (n : ℕ) (T : ℝ≥0) (N : ℕ)
    (r : Fin (2 ^ N)) : MeasurableSet (aboveCrossPreSet β n T N r) := by
  have h_totR (u : ℝ≥0) : Measurable fun p : Measure ℝ≥0 × Measure ℝ≥0 ↦ (totCnt p u : ℝ) :=
    (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp (measurable_totCnt u)
  have hset : aboveCrossPreSet β n T N r = {p | r.1 + 1 < 2 ^ N} ∩
      (⋂ q : Fin (2 ^ N), {p | q.1 < r.1 → β * ((T - dyadicPt T N q.1 : ℝ≥0) : ℝ) ≤
        (n : ℝ) - (totCnt p (dyadicPt T N (q.1 + 1)) : ℝ)}) ∩
      {p | totCnt p (dyadicPt T N (r.1 + 1)) ≤ totCnt p (dyadicPt T N r.1) + 1} ∩
      {p | β * ((T - dyadicPt T N r.1 : ℝ≥0) : ℝ) ≤ (n : ℝ) - (totCnt p (dyadicPt T N r.1) : ℝ)} ∩
      {p | (n : ℝ) - (totCnt p (dyadicPt T N (r.1 + 1)) : ℝ) <
        β * ((T - dyadicPt T N (r.1 + 1) : ℝ≥0) : ℝ)} := by
    ext p; simp [aboveCrossPreSet, and_assoc]
  rw [hset]
  refine ((((MeasurableSet.const _).inter (MeasurableSet.iInter fun q ↦ ?_)).inter ?_).inter
    ?_).inter ?_
  · by_cases hq : q.1 < r.1
    · simp only [hq, forall_true_left]
      exact measurableSet_le measurable_const (measurable_const.sub (h_totR _))
    · simp [hq]
  · exact measurableSet_le (measurable_totCnt _) ((measurable_totCnt _).add measurable_const)
  · exact measurableSet_le measurable_const (measurable_const.sub (h_totR _))
  · exact measurableSet_lt (measurable_const.sub (h_totR _)) measurable_const

private theorem preimage_restrict_aboveCrossPreSet (β : ℝ) (n : ℕ) (T : ℝ≥0) (N : ℕ)
    (r : Fin (2 ^ N)) :
    {ω : Measure ℝ≥0 × Measure ℝ≥0 |
      (ω.1.restrict (Set.Ioc 0 (dyadicPt T N (r.1 + 1))),
        ω.2.restrict (Set.Ioc 0 (dyadicPt T N (r.1 + 1)))) ∈ aboveCrossPreSet β n T N r} =
    aboveCrossPreSet β n T N r := by
  have hrc : ∀ (ω : Measure ℝ≥0 × Measure ℝ≥0) {u : ℝ≥0}, u ≤ dyadicPt T N (r.1 + 1) →
      totCnt (ω.1.restrict (Set.Ioc 0 (dyadicPt T N (r.1 + 1))),
        ω.2.restrict (Set.Ioc 0 (dyadicPt T N (r.1 + 1)))) u = totCnt ω u := fun ω _ hu ↦ by
    simp only [totCnt, arrivalCount_def, Measure.restrict_apply measurableSet_Ioc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right hu)]
  ext ω; simp only [aboveCrossPreSet, Set.mem_ofPred_eq,
    hrc ω (dyadicPt_mono T N (Nat.le_succ r.1)), hrc ω le_rfl]
  exact and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall_congr' fun q ↦
    imp_congr_right fun hq ↦ by rw [hrc ω (dyadicPt_mono T N (by omega : q.1 + 1 ≤ r.1 + 1))]

private theorem pairwiseDisjoint_aboveCrossPreSet {β : ℝ} (hβ : 0 < β) (n : ℕ) (T : ℝ≥0) (N : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (2 ^ N))) : Set (Fin (2 ^ N)))
      (aboveCrossPreSet β n T N) := by
  intro r₁ _ r₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2
  have hcontra : ∀ {x y : Fin (2 ^ N)}, x.1 < y.1 →
      ω ∈ aboveCrossPreSet β n T N x → ω ∈ aboveCrossPreSet β n T N y → False :=
    fun {x y} hxy hx hy ↦ by
      have hq := hy.2.1 x hxy; have hlt := hx.2.2.2.2
      have hsub_le : T - dyadicPt T N (x.1 + 1) ≤ T - dyadicPt T N x.1 :=
        tsub_le_tsub_left (dyadicPt_mono T N (Nat.le_succ x.1)) T
      linarith [mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hsub_le) hβ.le]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · exact hcontra hlt h1 h2
  · exact hcontra hlt h2 h1

private theorem exists_dyadic_interval {T u : ℝ≥0} {N k : ℕ} (hu0 : 0 < u)
    (huk : u ≤ dyadicPt T N k) :
    ∃ j < k, dyadicPt T N j < u ∧ u ≤ dyadicPt T N (j + 1) := by
  induction k with
  | zero =>
    simp only [dyadicPt, Nat.cast_zero, zero_div, zero_mul, nonpos_iff_eq_zero] at huk
    exact absurd huk hu0.ne'
  | succ m ih =>
    by_cases hum : u ≤ dyadicPt T N m
    · obtain ⟨j, hjm, h1, h2⟩ := ih hum; exact ⟨j, Nat.lt_succ_of_lt hjm, h1, h2⟩
    · exact ⟨m, Nat.lt_succ_self m, not_le.mp hum, huk⟩

private theorem aboveCrossPreSet_props {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {β : ℝ} (hβ : 0 < β) {n : ℕ} {T : ℝ≥0} (hT : 0 < T)
    {N : ℕ} {r : Fin (2 ^ N)} (hmem : (μ₁, μ₂) ∈ aboveCrossPreSet β n T N r) :
    0 < T - dyadicPt T N (r.1 + 1) ∧
    samplePath β n μ₁ μ₂ T (T - dyadicPt T N (r.1 + 1)) =
      (⌊β * ((T - dyadicPt T N (r.1 + 1) : ℝ≥0) : ℝ)⌋₊ : ℤ) ∧
    (∃ t ∈ Set.Icc (0 : ℝ≥0) T, (samplePath β n μ₁ μ₂ T t : ℝ) < β * (t : ℝ)) := by
  have := hcfg.1; have := hcfg.2.1
  obtain ⟨hr_lt, hprev, hstep_le, ha_ge, hb_lt⟩ := hmem
  set a := dyadicPt T N r.1; set b := dyadicPt T N (r.1 + 1)
  change totCnt (μ₁, μ₂) b ≤ totCnt (μ₁, μ₂) a + 1 at hstep_le
  change β * ((T - a : ℝ≥0) : ℝ) ≤ (n : ℝ) - (totCnt (μ₁, μ₂) a : ℝ) at ha_ge
  change (n : ℝ) - (totCnt (μ₁, μ₂) b : ℝ) < β * ((T - b : ℝ≥0) : ℝ) at hb_lt
  have hb_lt_T : b < T := dyadicPt_lt_self hT N hr_lt
  have ha_lt_b : a < b := mul_lt_mul_of_pos_right
    ((div_lt_div_iff_of_pos_right (pow_pos (by norm_num) N)).mpr
      (Nat.cast_lt.mpr (Nat.lt_succ_self r.1))) hT
  have ha_lt_T : a < T := ha_lt_b.trans hb_lt_T
  have hmul_ab : β * ((T - b : ℝ≥0) : ℝ) < β * ((T - a : ℝ≥0) : ℝ) := by
    refine mul_lt_mul_of_pos_left ?_ hβ
    rw [NNReal.coe_sub hb_lt_T.le, NNReal.coe_sub ha_lt_T.le]
    linarith [NNReal.coe_lt_coe.mpr ha_lt_b]
  have hcnt_eq : totCnt (μ₁, μ₂) b = totCnt (μ₁, μ₂) a + 1 := by
    by_contra hne
    linarith [show (totCnt (μ₁, μ₂) b : ℝ) ≤ totCnt (μ₁, μ₂) a from Nat.cast_le.mpr (by omega)]
  have hcnt_b_le_n : totCnt (μ₁, μ₂) b ≤ n := by
    have hpos_a := mul_pos hβ (NNReal.coe_pos.mpr (tsub_pos_of_lt ha_lt_T))
    have hltN : totCnt (μ₁, μ₂) a < n := Nat.cast_lt.mp (by linarith : (totCnt (μ₁, μ₂) a : ℝ) < n)
    omega
  have hbefore : ∀ ev ∈ arrivalEvents μ₁ μ₂ b, arrivalCount μ₁ ev.1 + arrivalCount μ₂ ev.1 ≤ n ∧
      β * ((T : ℝ) - (ev.1 : ℝ)) ≤
        (n : ℝ) - (((arrivalCount μ₁ ev.1 + arrivalCount μ₂ ev.1) - 1 : ℕ) : ℝ) := by
    intro ev hev
    obtain ⟨hev0, hevb⟩ := ((mem_arrivalEvents_iff hcfg b ev).mp hev).1
    have hmono_ev : totCnt (μ₁, μ₂) ev.1 ≤ totCnt (μ₁, μ₂) b :=
      Nat.add_le_add (arrivalCount_mono hevb) (arrivalCount_mono hevb)
    refine ⟨hmono_ev.trans hcnt_b_le_n, ?_⟩
    change β * ((T : ℝ) - (ev.1 : ℝ)) ≤ (n : ℝ) - ((totCnt (μ₁, μ₂) ev.1 - 1 : ℕ) : ℝ)
    by_cases heva : ev.1 ≤ a
    · obtain ⟨j, hjr, hj_lt, hj_le⟩ := exists_dyadic_interval hev0 heva
      let q : Fin (2 ^ N) := ⟨j, by omega⟩
      have hm : totCnt (μ₁, μ₂) ev.1 ≤ totCnt (μ₁, μ₂) (dyadicPt T N (q.1 + 1)) :=
        Nat.add_le_add (arrivalCount_mono hj_le) (arrivalCount_mono hj_le)
      have hcnt_qR : ((totCnt (μ₁, μ₂) ev.1 - 1 : ℕ) : ℝ) ≤
          (totCnt (μ₁, μ₂) (dyadicPt T N (q.1 + 1)) : ℝ) := Nat.cast_le.mpr (by omega)
      have hrem_ev : (T : ℝ) - (ev.1 : ℝ) ≤ ((T - dyadicPt T N q.1 : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_sub (dyadicPt_le_self T N (by omega))]
        linarith [NNReal.coe_lt_coe.mpr hj_lt]
      linarith [hprev q hjr, mul_le_mul_of_nonneg_left hrem_ev hβ.le]
    · have hcnt_aR : ((totCnt (μ₁, μ₂) ev.1 - 1 : ℕ) : ℝ) ≤ (totCnt (μ₁, μ₂) a : ℝ) :=
        Nat.cast_le.mpr (by omega)
      have hrem_ev : (T : ℝ) - (ev.1 : ℝ) ≤ ((T - a : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_sub ha_lt_T.le]; linarith [NNReal.coe_lt_coe.mpr (not_le.mp heva)]
      linarith [mul_le_mul_of_nonneg_left hrem_ev hβ.le]
  have hsp_b : samplePath β n μ₁ μ₂ T (T - b) = ((n - totCnt (μ₁, μ₂) b : ℕ) : ℤ) := by
    rw [samplePath_def, tsub_tsub_cancel_of_le hb_lt_T.le,
      ltEvalList_all_accept_of_before hcfg β n T b hbefore]
    change (n : ℤ) - (totCnt (μ₁, μ₂) b : ℤ) = ((n - totCnt (μ₁, μ₂) b : ℕ) : ℤ); omega
  set m : ℕ := n - totCnt (μ₁, μ₂) b
  have hmR : (m : ℝ) = (n : ℝ) - (totCnt (μ₁, μ₂) b : ℝ) := by
    have : (m : ℝ) + (totCnt (μ₁, μ₂) b : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hcnt_b_le_n
    linarith
  have hm1R : (m : ℝ) + 1 = (n : ℝ) - (totCnt (μ₁, μ₂) a : ℝ) := by
    rw [hmR, hcnt_eq, Nat.cast_add, Nat.cast_one]; ring
  have hfl : ⌊β * ((T - b : ℝ≥0) : ℝ)⌋₊ = m :=
    (Nat.floor_eq_iff (mul_nonneg hβ.le (NNReal.coe_nonneg _))).mpr ⟨by linarith, by linarith⟩
  exact ⟨tsub_pos_of_lt hb_lt_T, by rw [hsp_b, hfl],
    ⟨T - b, ⟨zero_le, tsub_le_self⟩, by rw [hsp_b, Int.cast_natCast, hmR]; exact hb_lt⟩⟩

private theorem filter_eq_take_of_pairwise {α : Type*} {R : α → α → Prop} {p : α → Bool}
    {L : List α} (hpw : L.Pairwise R) (hclosed : ∀ ⦃x y⦄, R x y → p y = true → p x = true) :
    L.filter p = L.take (L.filter p).length := by
  induction L with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨ha_xs, hpw_xs⟩ := List.pairwise_cons.mp hpw
    cases hpa : p a
    · have hnil : xs.filter p = [] := List.filter_eq_nil_iff.mpr fun y hy hpy ↦
        Bool.false_ne_true (hpa ▸ hclosed (ha_xs y hy) hpy)
      simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte, hnil]; rfl
    · simp only [List.filter_cons, hpa, ↓reduceIte, List.length_cons, List.take_succ_cons,
        ← ih hpw_xs]

private theorem getElem_arrivalEvents_le_iff {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {T u : ℝ≥0} (huT : u ≤ T)
    (i : Fin (arrivalEvents μ₁ μ₂ T).length) :
    ((arrivalEvents μ₁ μ₂ T)[i.1]).1 ≤ u ↔ i.1 < totCnt (μ₁, μ₂) u := by
  have := hcfg.1; have := hcfg.2.1
  let L := arrivalEvents μ₁ μ₂ T
  have htake : arrivalEvents μ₁ μ₂ u = L.take (totCnt (μ₁, μ₂) u) := by
    have hf := (filter_le_arrivalEvents hcfg huT).symm
    have hlen : (L.filter (fun ev ↦ decide (ev.1 ≤ u))).length = totCnt (μ₁, μ₂) u := by
      rw [← hf, length_arrivalEvents_eq_add]; rfl
    rw [hf, filter_eq_take_of_pairwise (pairwise_lt_arrivalEvents hcfg T)
      (fun x y hxy hy ↦ decide_eq_true (hxy.le.trans (of_decide_eq_true hy))), hlen]
  constructor
  · intro hle
    have hsplit : L = L.take i.1 ++ L[i.1] :: L.drop (i.1 + 1) := by
      rw [← List.drop_eq_getElem_cons i.2, List.take_append_drop]
    have hcnt_i := (prefix_length_succ_eq_total_arrivalCount hcfg (L.take i.1) (L.drop (i.1 + 1))
      L[i.1] hsplit).symm.trans (by rw [List.length_take_of_le i.2.le])
    have hmono : totCnt (μ₁, μ₂) (L[i.1]).1 ≤ totCnt (μ₁, μ₂) u :=
      Nat.add_le_add (arrivalCount_mono hle) (arrivalCount_mono hle)
    change arrivalCount μ₁ (L[i.1]).1 + arrivalCount μ₂ (L[i.1]).1 ≤ totCnt (μ₁, μ₂) u at hmono
    omega
  · intro hlt
    have hi_lt : i.1 < (L.take (totCnt (μ₁, μ₂) u)).length := by
      rw [List.length_take]; exact lt_min hlt i.2
    have hmem_take : L[i.1] ∈ L.take (totCnt (μ₁, μ₂) u) :=
      List.getElem_take (xs := L) (i := i.1) (j := totCnt (μ₁, μ₂) u) ▸ List.getElem_mem hi_lt
    rw [← htake] at hmem_take
    exact ((mem_arrivalEvents_iff hcfg u L[i.1]).mp hmem_take).1.2

private theorem eventually_dyadic_of_first_cross {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {β : ℝ} (hβ : 0 < β) {n : ℕ} {T : ℝ≥0}
    (hn : β * (T : ℝ) < (n : ℝ)) {L : List (ℝ≥0 × Bool)} (hL_eq : arrivalEvents μ₁ μ₂ T = L)
    (hL_lt : ∀ {i j : Fin L.length}, i.1 < j.1 → (L[i.1]).1 < (L[j.1]).1)
    (iStar : Fin L.length) (hu0 : 0 < (L[iStar.1]).1) (hu_lt_T : (L[iStar.1]).1 < T)
    (hiStar_lt : (n : ℝ) - ((iStar.1 + 1 : ℕ) : ℝ) < β * ((T : ℝ) - ((L[iStar.1]).1 : ℝ)))
    (hstrict_prev : ∀ i : Fin L.length, i.1 < iStar.1 →
      β * ((T : ℝ) - ((L[i.1]).1 : ℝ)) < (n : ℝ) - ((i.1 + 1 : ℕ) : ℝ)) :
    ∀ᶠ N in atTop, (μ₁, μ₂) ∈ ⋃ r : Fin (2 ^ N), aboveCrossPreSet β n T N r := by
  have := hcfg.1; have := hcfg.2.1
  have hget_iff : ∀ {u : ℝ≥0}, u ≤ T → ∀ i : Fin L.length,
      (L[i.1]).1 ≤ u ↔ i.1 < totCnt (μ₁, μ₂) u := by
    intro u huT i; subst hL_eq; exact getElem_arrivalEvents_le_iff hcfg huT i
  have hL_len : L.length = arrivalCount μ₁ T + arrivalCount μ₂ T := by
    rw [← hL_eq, length_arrivalEvents_eq_add]
  set uStar := (L[iStar.1]).1
  have htend_step : Tendsto (fun N : ℕ ↦ (T : ℝ) / 2 ^ N) atTop (𝓝 0) := by
    have hp :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1)
    simpa [one_div_pow, div_eq_mul_inv, mul_zero] using hp.const_mul (T : ℝ)
  have ev_lt : ∀ {c : ℝ}, 0 < c → ∀ᶠ N in atTop, (T : ℝ) / 2 ^ N < c :=
    fun hc ↦ htend_step.eventually (gt_mem_nhds hc)
  have hN1 := ev_lt (sub_pos.mpr (NNReal.coe_lt_coe.mpr hu_lt_T))
  have hN2 := ev_lt (div_pos (sub_pos.mpr hn) hβ)
  have hN3 := ev_lt (div_pos (sub_pos.mpr hiStar_lt) hβ)
  have hN4 : ∀ᶠ N in atTop, ∀ i : Fin L.length, i ≠ iStar →
      (T : ℝ) / 2 ^ N < |((L[i.1]).1 : ℝ) - (uStar : ℝ)| := by
    rw [eventually_all]; intro i
    by_cases hne : i = iStar
    · exact Eventually.of_forall fun _ h ↦ (h hne).elim
    · have hne_u : ((L[i.1]).1 : ℝ) ≠ (uStar : ℝ) := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · exact ne_of_lt (NNReal.coe_lt_coe.mpr (hL_lt hlt))
        · exact ne_of_gt (NNReal.coe_lt_coe.mpr (hL_lt hlt))
      exact (ev_lt (abs_sub_pos.mpr hne_u)).mono fun _ h _ ↦ h
  have hN5 : ∀ᶠ N in atTop, ∀ i : Fin L.length, i.1 < iStar.1 →
      (T : ℝ) / 2 ^ N <
        (((n : ℝ) - ((i.1 + 1 : ℕ) : ℝ)) - β * ((T : ℝ) - ((L[i.1]).1 : ℝ))) / β := by
    rw [eventually_all]; intro i
    by_cases hlt : i.1 < iStar.1
    · exact (ev_lt (div_pos (sub_pos.mpr (hstrict_prev i hlt)) hβ)).mono fun _ h _ ↦ h
    · exact Eventually.of_forall fun _ h ↦ (hlt h).elim
  filter_upwards [hN1, hN2, hN3, hN4, hN5] with N h1 h2 h3 h4 h5
  have h2N_eq : dyadicPt T N (2 ^ N) = T := by
    rw [dyadicPt, Nat.cast_pow, Nat.cast_ofNat, div_self (pow_ne_zero N (by norm_num)), one_mul]
  obtain ⟨j, hj2N, ha_lt_u, hu_le_b⟩ := exists_dyadic_interval hu0 (h2N_eq.symm ▸ hu_lt_T.le)
  let r : Fin (2 ^ N) := ⟨j, hj2N⟩
  set a := dyadicPt T N r.1; set b := dyadicPt T N (r.1 + 1)
  have hba_step : ∀ m : ℕ, (dyadicPt T N (m + 1) : ℝ) - (dyadicPt T N m : ℝ) = (T : ℝ) / 2 ^ N :=
    fun m ↦ by simp only [dyadicPt]; push_cast; ring
  have hba_eq := hba_step r.1
  have hb_lt_TR : (b : ℝ) < (T : ℝ) := by linarith [NNReal.coe_lt_coe.mpr ha_lt_u]
  have hr1_lt : r.1 + 1 < 2 ^ N := by
    by_contra! hge; exact hb_lt_TR.not_ge (NNReal.coe_le_coe.mpr (h2N_eq ▸ dyadicPt_mono T N hge))
  have hb_le_T : b ≤ T := NNReal.coe_le_coe.mp hb_lt_TR.le
  have ha_le_T : a ≤ T := (dyadicPt_mono T N (Nat.le_succ r.1)).trans hb_le_T
  have hcnt_a : totCnt (μ₁, μ₂) a = iStar.1 := by
    have hnot_iStar := mt (hget_iff ha_le_T iStar).mpr ha_lt_u.not_ge
    have hall_lt : ∀ k < iStar.1, k < totCnt (μ₁, μ₂) a := fun k hk ↦ by
      let ik : Fin L.length := ⟨k, hk.trans iStar.2⟩
      rw [← hget_iff ha_le_T ik, ← NNReal.coe_le_coe]
      have hgap := h4 ik (Fin.ne_of_lt hk)
      rw [abs_of_neg (sub_neg.mpr (NNReal.coe_lt_coe.mpr (hL_lt hk)))] at hgap
      linarith [NNReal.coe_le_coe.mpr hu_le_b]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hall_lt _ hlt).false
    · exact hnot_iStar hgt
  have hcnt_b : totCnt (μ₁, μ₂) b = iStar.1 + 1 := by
    have hiStar_in := (hget_iff hb_le_T iStar).mp hu_le_b
    have hle_b : totCnt (μ₁, μ₂) b ≤ iStar.1 + 1 := by
      by_contra! hgt
      have hlen_tot : totCnt (μ₁, μ₂) b ≤ L.length := by
        rw [hL_len]; exact Nat.add_le_add (arrivalCount_mono hb_le_T) (arrivalCount_mono hb_le_T)
      let inext : Fin L.length := ⟨iStar.1 + 1, by omega⟩
      have hinext_le := (hget_iff hb_le_T inext).mpr (by dsimp [inext]; omega)
      have hgap := h4 inext (Fin.ne_of_gt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))
      rw [abs_of_pos (sub_pos.mpr
        (NNReal.coe_lt_coe.mpr (hL_lt (i := iStar) (j := inext) (Nat.lt_succ_self _))))] at hgap
      linarith [NNReal.coe_lt_coe.mpr ha_lt_u, NNReal.coe_le_coe.mpr hinext_le]
    omega
  refine Set.mem_iUnion.mpr ⟨r, hr1_lt, ?_, by rw [hcnt_b, hcnt_a], ?_, ?_⟩
  · intro q hq
    set bq := dyadicPt T N (q.1 + 1); set aq := dyadicPt T N q.1
    have hbq_le_a : bq ≤ a := dyadicPt_mono T N hq
    have hbq_le_T : bq ≤ T := hbq_le_a.trans ha_le_T
    have haq_le_T : aq ≤ T := (dyadicPt_mono T N (Nat.le_succ q.1)).trans hbq_le_T
    have hmq_le : totCnt (μ₁, μ₂) bq ≤ iStar.1 := by
      rw [← hcnt_a]; exact Nat.add_le_add (arrivalCount_mono hbq_le_a) (arrivalCount_mono hbq_le_a)
    rcases Nat.eq_zero_or_pos (totCnt (μ₁, μ₂) bq) with hmq0 | hmq_pos
    · rw [hmq0, Nat.cast_zero, sub_zero, NNReal.coe_sub haq_le_T]
      linarith [mul_le_mul_of_nonneg_left (sub_le_self (T : ℝ) (NNReal.coe_nonneg aq)) hβ.le]
    · have hiStar_lt_len : iStar.1 < L.length := iStar.2
      let iq : Fin L.length := ⟨totCnt (μ₁, μ₂) bq - 1, by omega⟩
      have hiq_le_bq := (hget_iff hbq_le_T iq).mpr (by dsimp [iq]; omega)
      have hba_q := hba_step q.1
      have hgap5 := (lt_div_iff₀ hβ).mp (h5 iq (by dsimp [iq]; omega))
      rw [NNReal.coe_sub haq_le_T]
      rw [show iq.1 + 1 = totCnt (μ₁, μ₂) bq from Nat.sub_add_cancel hmq_pos] at hgap5
      have hdiff_le : ((L[iq.1]).1 : ℝ) - (aq : ℝ) ≤ (T : ℝ) / 2 ^ N := by
        linarith [NNReal.coe_le_coe.mpr hiq_le_bq]
      have hmul_diff := mul_le_mul_of_nonneg_left hdiff_le hβ.le
      have hmul_comm_step : ((T : ℝ) / 2 ^ N) * β = β * ((T : ℝ) / 2 ^ N) := mul_comm _ _
      have hexpand : β * ((T : ℝ) - (aq : ℝ)) =
          β * ((T : ℝ) - ((L[iq.1]).1 : ℝ)) + β * (((L[iq.1]).1 : ℝ) - (aq : ℝ)) := by ring
      linarith
  · rw [hcnt_a, NNReal.coe_sub ha_le_T]
    rcases Nat.eq_zero_or_pos iStar.1 with hi0 | hi_pos
    · rw [hi0, Nat.cast_zero, sub_zero]
      linarith [mul_le_mul_of_nonneg_left (sub_le_self (T : ℝ) (NNReal.coe_nonneg a)) hβ.le]
    · have hiStar_lt_len : iStar.1 < L.length := iStar.2
      let ip : Fin L.length := ⟨iStar.1 - 1, by omega⟩
      have hip_le_a := (hget_iff ha_le_T ip).mpr (by rw [hcnt_a]; dsimp [ip]; omega)
      have hmin_ip := (hstrict_prev ip (by dsimp [ip]; omega)).le
      rw [show ip.1 + 1 = iStar.1 from Nat.sub_add_cancel hi_pos] at hmin_ip
      have hipR := NNReal.coe_le_coe.mpr hip_le_a
      linarith [mul_le_mul_of_nonneg_left (by linarith : (T : ℝ) - a ≤ (T : ℝ) - (L[ip.1]).1) hβ.le]
  · rw [hcnt_b, NNReal.coe_sub hb_le_T]
    have hgap3 := (lt_div_iff₀ hβ).mp h3
    have hdiff_lt : (b : ℝ) - (uStar : ℝ) < (T : ℝ) / 2 ^ N := by
      linarith [NNReal.coe_lt_coe.mpr ha_lt_u]
    have hmul_diff : β * ((b : ℝ) - (uStar : ℝ)) < ((T : ℝ) / 2 ^ N) * β := by
      rw [mul_comm _ β]; exact mul_lt_mul_of_pos_left hdiff_lt hβ
    have hexpand : β * ((T : ℝ) - (b : ℝ)) =
        β * ((T : ℝ) - (uStar : ℝ)) - β * ((b : ℝ) - (uStar : ℝ)) := by ring
    linarith

private theorem cross_iff_rawCross_and_eventually_dyadic {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {β : ℝ} (hβ : 0 < β) {n : ℕ} {T : ℝ≥0}
    (hT : 0 < T) (hn : β * (T : ℝ) < (n : ℝ))
    (hna : ∀ m ∈ Finset.range (n + 1),
      μ₁ {hitGridElapsed β T m} = 0 ∧ μ₂ {hitGridElapsed β T m} = 0) :
    ((∃ t ∈ Set.Icc (0 : ℝ≥0) T, (samplePath β n μ₁ μ₂ T t : ℝ) < β * (t : ℝ)) ↔
      ∃ t ≤ T, (n : ℝ) - ((arrivalCount μ₁ (T - t) : ℝ) + (arrivalCount μ₂ (T - t) : ℝ)) <
        β * (t : ℝ)) ∧
    ((∃ t ∈ Set.Icc (0 : ℝ≥0) T, (samplePath β n μ₁ μ₂ T t : ℝ) < β * (t : ℝ)) →
      ∀ᶠ N in atTop, (μ₁, μ₂) ∈ ⋃ r : Fin (2 ^ N), aboveCrossPreSet β n T N r) := by
  have := hcfg.1; have := hcfg.2.1
  have hn_pos : 1 ≤ n := by
    have h0 : (0 : ℝ) < (n : ℝ) := (mul_pos hβ (NNReal.coe_pos.mpr hT)).trans hn
    exact_mod_cast h0
  let L := arrivalEvents μ₁ μ₂ T
  have hpL := pairwise_lt_arrivalEvents hcfg T
  have hL_cnt : ∀ i : Fin L.length, totCnt (μ₁, μ₂) (L[i.1]).1 = i.1 + 1 := fun i ↦ by
    have hsplit : L = L.take i.1 ++ L[i.1] :: L.drop (i.1 + 1) := by
      rw [← List.drop_eq_getElem_cons i.2, List.take_append_drop]
    exact (prefix_length_succ_eq_total_arrivalCount hcfg (L.take i.1) (L.drop (i.1 + 1)) L[i.1]
      hsplit).symm.trans (by rw [List.length_take_of_le i.2.le])
  have hL_lt : ∀ {i j : Fin L.length}, i.1 < j.1 → (L[i.1]).1 < (L[j.1]).1 :=
    fun hij ↦ List.pairwise_iff_getElem.mp hpL _ _ _ _ hij
  have hraw_imp : (∃ t ≤ T,
        (n : ℝ) - ((arrivalCount μ₁ (T - t) : ℝ) + (arrivalCount μ₂ (T - t) : ℝ)) < β * (t : ℝ)) →
      (∃ t ∈ Set.Icc (0 : ℝ≥0) T, (samplePath β n μ₁ μ₂ T t : ℝ) < β * (t : ℝ)) ∧
      (∀ᶠ N in atTop, (μ₁, μ₂) ∈ ⋃ r : Fin (2 ^ N), aboveCrossPreSet β n T N r) := by
    rintro ⟨t, htT, hraw_t⟩
    set K := totCnt (μ₁, μ₂) (T - t)
    have hK_pos : 1 ≤ K := by
      by_contra hK0
      have hc1 : arrivalCount μ₁ (T - t) = 0 := by
        have : arrivalCount μ₁ (T - t) + arrivalCount μ₂ (T - t) = K := rfl; omega
      have hc2 : arrivalCount μ₂ (T - t) = 0 := by
        have : arrivalCount μ₁ (T - t) + arrivalCount μ₂ (T - t) = K := rfl; omega
      rw [hc1, hc2, Nat.cast_zero, add_zero, sub_zero] at hraw_t
      linarith [mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr htT) hβ.le]
    have hKL : K ≤ L.length := by
      rw [length_arrivalEvents_eq_add]
      exact Nat.add_le_add (arrivalCount_mono tsub_le_self) (arrivalCount_mono tsub_le_self)
    let iK : Fin L.length := ⟨K - 1, by omega⟩
    have hiK_le : (L[iK.1]).1 ≤ T - t :=
      (getElem_arrivalEvents_le_iff hcfg (tsub_le_self : T - t ≤ T) iK).mpr
        (Nat.sub_lt hK_pos zero_lt_one)
    obtain ⟨iStar, hiStar_lt, hmin_S⟩ : ∃ iStar : Fin L.length,
        (n : ℝ) - ((iStar.1 + 1 : ℕ) : ℝ) < β * ((T : ℝ) - ((L[iStar.1]).1 : ℝ)) ∧
        ∀ i : Fin L.length, i.1 < iStar.1 →
          β * ((T : ℝ) - ((L[i.1]).1 : ℝ)) ≤ (n : ℝ) - ((i.1 + 1 : ℕ) : ℝ) := by
      let S := Finset.univ.filter fun i : Fin L.length ↦
        (n : ℝ) - ((i.1 + 1 : ℕ) : ℝ) < β * ((T : ℝ) - ((L[i.1]).1 : ℝ))
      have hSne : S.Nonempty := ⟨iK, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h1 : ((L[iK.1]).1 : ℝ) ≤ ((T - t : ℝ≥0) : ℝ) := NNReal.coe_le_coe.mpr hiK_le
        rw [NNReal.coe_sub htT] at h1
        rw [show iK.1 + 1 = K from Nat.sub_add_cancel hK_pos]
        have hKR : (K : ℝ) = (arrivalCount μ₁ (T - t) : ℝ) + (arrivalCount μ₂ (T - t) : ℝ) := by
          exact_mod_cast rfl
        linarith [mul_le_mul_of_nonneg_left (by linarith : (t : ℝ) ≤ (T : ℝ) - (L[iK.1]).1) hβ.le]⟩⟩
      exact ⟨S.min' hSne, (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2, fun i hi ↦
        not_lt.mp fun hgt ↦
          (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)).not_gt hi⟩
    have hiStar_bound : iStar.1 < L.length := iStar.2
    have hjStar_le_n : iStar.1 + 1 ≤ n := by
      by_contra! hgt_n
      let i_n : Fin L.length := ⟨n - 1, by omega⟩
      have hin_lt : i_n.1 < iStar.1 := by dsimp [i_n]; omega
      have hle_in := hmin_S i_n hin_lt
      rw [show i_n.1 + 1 = n from Nat.sub_add_cancel hn_pos, sub_self] at hle_in
      have hu_lt_T : ((L[i_n.1]).1 : ℝ) < (T : ℝ) := NNReal.coe_lt_coe.mpr
        ((hL_lt hin_lt).trans_le (((mem_arrivalEvents_iff hcfg T L[iStar.1]).mp
          (List.getElem_mem iStar.2)).1.2))
      linarith [mul_pos hβ (sub_pos.mpr hu_lt_T)]
    set uStar := (L[iStar.1]).1
    have huStar_spec := (mem_arrivalEvents_iff hcfg T L[iStar.1]).mp (List.getElem_mem iStar.2)
    have huStar_lt_T : uStar < T := lt_of_le_of_ne huStar_spec.1.2 fun heq ↦ by
      rw [heq, sub_self, mul_zero] at hiStar_lt
      linarith [sub_nonneg.mpr (Nat.cast_le.mpr hjStar_le_n : ((iStar.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ))]
    have hbefore_uStar : ∀ ev ∈ arrivalEvents μ₁ μ₂ uStar,
        arrivalCount μ₁ ev.1 + arrivalCount μ₂ ev.1 ≤ n ∧
        β * ((T : ℝ) - (ev.1 : ℝ)) ≤
          (n : ℝ) - (((arrivalCount μ₁ ev.1 + arrivalCount μ₂ ev.1) - 1 : ℕ) : ℝ) := by
      intro ev hev
      have hev_u := ((mem_arrivalEvents_iff hcfg uStar ev).mp hev).1.2
      have hev_L : ev ∈ L := by
        rw [← filter_le_arrivalEvents hcfg huStar_spec.1.2] at hev; exact (List.mem_filter.mp hev).1
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hev_L
      let ii : Fin L.length := ⟨idx, hidx⟩
      have hii_le : idx ≤ iStar.1 := by
        by_contra! hgt; exact (hL_lt (i := iStar) (j := ii) hgt).not_ge hev_u
      rw [show arrivalCount μ₁ (L[idx]).1 + arrivalCount μ₂ (L[idx]).1 = idx + 1 from hL_cnt ii]
      refine ⟨by omega, ?_⟩; rw [Nat.add_sub_cancel]
      rcases Nat.eq_zero_or_pos idx with rfl | hpos_idx
      · simp only [Nat.cast_zero, sub_zero]
        linarith [mul_le_mul_of_nonneg_left
          (sub_le_self (T : ℝ) (NNReal.coe_nonneg (L[0]).1)) hβ.le]
      · let iprev : Fin L.length := ⟨idx - 1, by omega⟩
        have hprev_le := hmin_S iprev (by dsimp [iprev]; omega)
        rw [show iprev.1 + 1 = idx from Nat.sub_add_cancel hpos_idx] at hprev_le
        have hlt_prev :=
          NNReal.coe_lt_coe.mpr (hL_lt (i := iprev) (j := ii) (by dsimp [iprev, ii]; omega))
        linarith [mul_le_mul_of_nonneg_left (by linarith : (T : ℝ) - (L[idx]).1 ≤
          (T : ℝ) - (L[iprev.1]).1) hβ.le]
    have hcross_wit : ∃ s ∈ Set.Icc (0 : ℝ≥0) T, (samplePath β n μ₁ μ₂ T s : ℝ) < β * (s : ℝ) := by
      refine ⟨T - uStar, ⟨zero_le, tsub_le_self⟩, ?_⟩
      rw [samplePath_def, tsub_tsub_cancel_of_le huStar_lt_T.le,
        ltEvalList_all_accept_of_before hcfg β n T uStar hbefore_uStar]
      have hcntZ : (arrivalCount μ₁ uStar : ℤ) + (arrivalCount μ₂ uStar : ℤ) =
          ((iStar.1 + 1 : ℕ) : ℤ) := by exact_mod_cast hL_cnt iStar
      rw [hcntZ, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, NNReal.coe_sub huStar_lt_T.le]
      exact hiStar_lt
    have hstrict_prev : ∀ i : Fin L.length, i.1 < iStar.1 →
        β * ((T : ℝ) - ((L[i.1]).1 : ℝ)) < (n : ℝ) - ((i.1 + 1 : ℕ) : ℝ) := fun i hi ↦ by
      refine lt_of_le_of_ne (hmin_S i hi) fun heq ↦ ?_
      set m : ℕ := n - (i.1 + 1)
      have hmR : (m : ℝ) = (n : ℝ) - ((i.1 + 1 : ℕ) : ℝ) := by
        have h1R : (m : ℝ) + ((i.1 + 1 : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel (by omega : i.1 + 1 ≤ n)
        linarith
      have hrem_eq : (hitGridRem β m : ℝ) = (T : ℝ) - ((L[i.1]).1 : ℝ) := by
        rw [hitGridRem, NNReal.coe_div, Real.coe_toNNReal β hβ.le, NNReal.coe_natCast]
        rw [← hmR] at heq; field_simp [hβ.ne']; linarith
      have hrem_le_T : hitGridRem β m ≤ T := by
        rw [← NNReal.coe_le_coe, hrem_eq]; exact sub_le_self _ (NNReal.coe_nonneg _)
      have hui_eq : (L[i.1]).1 = hitGridElapsed β T m := by
        apply NNReal.eq; rw [hitGridElapsed, NNReal.coe_sub hrem_le_T, hrem_eq]; ring
      have hmem_i := ((mem_arrivalEvents_iff hcfg T L[i.1]).mp (List.getElem_mem i.2)).2
      obtain ⟨h1_0, h2_0⟩ := hna m (Finset.mem_range.mpr (by omega))
      cases hbi : (L[i.1]).2 <;> simp only [hbi, Bool.cond_false, Bool.cond_true, hui_eq,
        h1_0, h2_0] at hmem_i <;> exact zero_ne_one hmem_i
    exact ⟨hcross_wit, eventually_dyadic_of_first_cross hcfg hβ hn rfl hL_lt iStar
      huStar_spec.1.1 huStar_lt_T hiStar_lt hstrict_prev⟩
  have hcross_to_raw : (∃ t ∈ Set.Icc (0 : ℝ≥0) T, (samplePath β n μ₁ μ₂ T t : ℝ) < β * (t : ℝ)) →
      ∃ t ≤ T, (n : ℝ) - ((arrivalCount μ₁ (T - t) : ℝ) + (arrivalCount μ₂ (T - t) : ℝ)) <
        β * (t : ℝ) := fun ⟨t, ⟨_, htT⟩, hlt⟩ ↦ ⟨t, htT, by
    have hle : (n : ℝ) - ((arrivalCount μ₁ (T - t) : ℝ) + (arrivalCount μ₂ (T - t) : ℝ)) ≤
        (samplePath β n μ₁ μ₂ T t : ℝ) := by exact_mod_cast raw_le_samplePath β n μ₁ μ₂ T t
    linarith⟩
  exact ⟨⟨hcross_to_raw, fun hraw ↦ (hraw_imp hraw).1⟩, fun hc ↦ (hraw_imp (hcross_to_raw hc)).2⟩

private theorem tendsto_integral_indicator_of_ae_eventually {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : ℕ → Set Ω} {S : Set Ω} (hU : ∀ N, MeasurableSet (U N))
    (hae : ∀ᵐ ω ∂P, ∀ᶠ N in atTop, ω ∈ U N ↔ ω ∈ S) {g : Ω → ℝ} (hg : Integrable g P)
    (hnn : ∀ ω, 0 ≤ g ω) :
    Tendsto (fun N : ℕ ↦ ∫ ω, (U N).indicator g ω ∂P) atTop (𝓝 (∫ ω, S.indicator g ω ∂P)) := by
  refine tendsto_integral_of_dominated_convergence g
    (fun N ↦ (hg.indicator (hU N)).aestronglyMeasurable) hg (fun N ↦ ae_of_all P fun ω ↦ ?_) ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun x _ ↦ hnn x) ω)]
    exact Set.indicator_le_self' (fun x _ ↦ hnn x) ω
  · filter_upwards [hae] with ω hev
    refine tendsto_nhds_of_eventually_eq (hev.mono fun N hiff ↦ ?_)
    by_cases h : ω ∈ S
    · rw [Set.indicator_of_mem (hiff.mpr h), Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem (mt hiff.mp h), Set.indicator_of_notMem h]

/-- Measurable approximation and integral bound for the above-line crossing event: when `0 < β`,
`0 < T`, `β * T < n`, and `expectedFinalAbsPos lam₁ lam₂ β (⌊β * (s : ℝ)⌋₊ : ℤ) s ≤ C` for all
`s > 0`, there is a measurable set `CrossM` a.e. equal to the crossing event whose indicator
integral of `|finalExtInv β ω.1 ω.2 T n|` is at most `C * P.real Cross` and off which `samplePath`
remains at or above `β * t` a.e. -/
theorem exists_measurableSet_cross_integral_le {lam₁ lam₂ : ℝ≥0} {β C : ℝ} (hβ : 0 < β)
    (hfloor : ∀ s : ℝ≥0, 0 < s → expectedFinalAbsPos lam₁ lam₂ β (⌊β * (s : ℝ)⌋₊ : ℤ) s ≤ C)
    {n : ℕ} {T : ℝ≥0} (hT : 0 < T) (hn : β * (T : ℝ) < (n : ℝ)) :
    let P := canonicalTwoClassMeasure lam₁ lam₂
    let Cross : Set (Measure ℝ≥0 × Measure ℝ≥0) :=
      {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T, (samplePath β n ω.1 ω.2 T t : ℝ) < β * (t : ℝ)}
    ∃ CrossM : Set (Measure ℝ≥0 × Measure ℝ≥0), MeasurableSet CrossM ∧ Cross =ᵐ[P] CrossM ∧
      (∀ᵐ ω ∂P, ω ∉ CrossM → ∀ t ≤ T,
        β * (t : ℝ) ≤ (n : ℝ) - ((arrivalCount ω.1 (T - t) : ℝ) + (arrivalCount ω.2 (T - t) : ℝ))) ∧
      (∫ ω, CrossM.indicator (fun ω ↦ |(finalExtInv β ω.1 ω.2 T n : ℝ)|) ω ∂P) ≤
        C * P.real Cross := by
  intro P Cross
  have hM₁ := isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂
  have hM₂ := isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂
  have hind := indepFun_canonicalTwoClass lam₁ lam₂
  let U : ℕ → Set (Measure ℝ≥0 × Measure ℝ≥0) :=
    fun N ↦ ⋃ r : Fin (2 ^ N), aboveCrossPreSet β n T N r
  have hU_meas (N : ℕ) : MeasurableSet (U N) :=
    MeasurableSet.iUnion fun r ↦ measurableSet_aboveCrossPreSet β n T N r
  let CrossM : Set (Measure ℝ≥0 × Measure ℝ≥0) := ⋃ N : ℕ, U N
  have hCrossM_meas : MeasurableSet CrossM := MeasurableSet.iUnion hU_meas
  have hae_na : ∀ᵐ ω ∂P, ∀ m ∈ Finset.range (n + 1),
      ω.1 {hitGridElapsed β T m} = 0 ∧ ω.2 {hitGridElapsed β T m} = 0 :=
    ae_finset_forall _ fun m _ ↦ (ae_singleton_zero hM₁ (hitGridElapsed β T m)).and
      (ae_singleton_zero hM₂ (hitGridElapsed β T m))
  have hae_good := (ae_isSimpleDisjointConfig hM₁ hM₂ hind).and hae_na
  have hCross_ae : Cross =ᵐ[P] CrossM := by
    filter_upwards [hae_good] with ω ⟨hcfg, hna⟩
    refine ⟨fun hc ↦ ?_, fun hcm ↦ ?_⟩
    · obtain ⟨N, hN⟩ := ((cross_iff_rawCross_and_eventually_dyadic hcfg hβ hT hn hna).2 hc).exists
      exact Set.mem_iUnion.mpr ⟨N, hN⟩
    · obtain ⟨N, hUN⟩ := Set.mem_iUnion.mp hcm; obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hUN
      exact (aboveCrossPreSet_props hcfg hβ hT hr).2.2
  have hnot_raw_ae : ∀ᵐ ω ∂P, ω ∉ CrossM → ∀ t ≤ T,
      β * (t : ℝ) ≤ (n : ℝ) -
        ((arrivalCount ω.1 (T - t) : ℝ) + (arrivalCount ω.2 (T - t) : ℝ)) := by
    filter_upwards [hae_good] with ω ⟨hcfg, hna⟩ hmem t ht
    have hc := cross_iff_rawCross_and_eventually_dyadic hcfg hβ hT hn hna
    exact not_lt.mp fun hlt ↦ hmem <| Set.mem_iUnion.mpr (hc.2 (hc.1.mpr ⟨t, ht, hlt⟩)).exists
  have hint_abs := integrable_abs_finalExtInv hM₁ hM₂ hind β T n
  have hUN_bound : ∀ N : ℕ,
      ∫ ω, (U N).indicator (fun ω ↦ |(finalExtInv β ω.1 ω.2 T n : ℝ)|) ω ∂P ≤ C * P.real (U N) := by
    intro N; have hdisj := pairwiseDisjoint_aboveCrossPreSet hβ n T N
    have hUN_eq : U N = ⋃ r ∈ (Finset.univ : Finset (Fin (2 ^ N))), aboveCrossPreSet β n T N r := by
      ext ω; simp [U]
    rw [integral_indicator (hU_meas N), hUN_eq,
      integral_biUnion_finset Finset.univ (fun r _ ↦ measurableSet_aboveCrossPreSet β n T N r)
        hdisj (fun _ _ ↦ hint_abs.integrableOn),
      measureReal_biUnion_finset hdisj (fun r _ ↦ measurableSet_aboveCrossPreSet β n T N r),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_; set b := dyadicPt T N (r.1 + 1)
    by_cases hr_lt : r.1 + 1 < 2 ^ N
    · have hpre := preimage_restrict_aboveCrossPreSet β n T N r
      have heq_int := setIntegral_abs_finalExtInv_eq_mul lam₁ lam₂ β b T (n : ℤ)
        (⌊β * ((T - b : ℝ≥0) : ℝ)⌋₊ : ℤ) (measurableSet_aboveCrossPreSet β n T N r) (by
          filter_upwards [ae_isSimpleDisjointConfig hM₁ hM₂ hind] with ω hcfg hω
          have hω' : ω ∈ aboveCrossPreSet β n T N r := by rwa [← hpre]
          rw [finalExtInv_eq_shift_samplePath hcfg β (a := b) (dyadicPt_lt_self hT N hr_lt).le n,
            (aboveCrossPreSet_props hcfg hβ hT hω').2.1])
      rw [hpre] at heq_int
      change ∫ ω in aboveCrossPreSet β n T N r, |(finalExtInv β ω.1 ω.2 T n : ℝ)| ∂P ≤ _
      rw [heq_int, mul_comm C]
      exact mul_le_mul_of_nonneg_left
        (hfloor (T - b) (tsub_pos_of_lt (dyadicPt_lt_self hT N hr_lt))) measureReal_nonneg
    · have hemp : aboveCrossPreSet β n T N r = ∅ := by ext ω; simp [aboveCrossPreSet, hr_lt]
      simp [hemp]
  have hae_mem_ev : ∀ᵐ ω ∂P, ∀ᶠ N in atTop, (ω ∈ U N ↔ ω ∈ CrossM) := by
    filter_upwards [hae_good] with ω ⟨hcfg, hna⟩
    by_cases hcm : ω ∈ CrossM
    · obtain ⟨N, hUN⟩ := Set.mem_iUnion.mp hcm; obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hUN
      exact ((cross_iff_rawCross_and_eventually_dyadic hcfg hβ hT hn hna).2
        (aboveCrossPreSet_props hcfg hβ hT hr).2.2).mono fun _ hN ↦ ⟨fun _ ↦ hcm, fun _ ↦ hN⟩
    · exact Eventually.of_forall fun N ↦
        ⟨fun hUN ↦ (hcm (Set.mem_iUnion.mpr ⟨N, hUN⟩)).elim, fun h ↦ (hcm h).elim⟩
  have htend_int := tendsto_integral_indicator_of_ae_eventually hU_meas hae_mem_ev hint_abs
    fun _ ↦ abs_nonneg _
  have htend_prob : Tendsto (fun N : ℕ ↦ C * P.real (U N)) atTop (𝓝 (C * P.real CrossM)) := by
    have heq_int : ∀ S, MeasurableSet S → P.real S = ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω ∂P :=
      fun _ hS ↦ by simpa using (integral_indicator_const (1 : ℝ) hS).symm
    simp_rw [fun N ↦ heq_int (U N) (hU_meas N), heq_int CrossM hCrossM_meas]
    exact (tendsto_integral_indicator_of_ae_eventually hU_meas hae_mem_ev (integrable_const 1)
      fun _ ↦ zero_le_one).const_mul C
  exact ⟨CrossM, hCrossM_meas, hCross_ae, hnot_raw_ae, by
    rw [measureReal_congr hCross_ae]
    exact le_of_tendsto_of_tendsto htend_int htend_prob (Eventually.of_forall hUN_bound)⟩

/-- Above-line conditional regret bound: if `0 < β`, `0 ≤ p₂ ≤ p₁`, and
`expectedFinalAbsPos lam₁ lam₂ β (⌊β * (s : ℝ)⌋₊ : ℤ) s ≤ C` for every `s > 0`, then starting
strictly above the `β`-line (`β * (T : ℝ) < (n : ℝ)`), expected regret is bounded by `p₁ * C` times
the probability that `samplePath` crosses strictly below `β * t` on `[0, T]`. -/
theorem regret_above_le_mul_prob_cross {p₁ p₂ : ℝ} (hp₂ : 0 ≤ p₂) (hp : p₂ ≤ p₁)
    {lam₁ lam₂ : ℝ≥0} {β C : ℝ} (hβ : 0 < β)
    (hfloor : ∀ s : ℝ≥0, 0 < s → expectedFinalAbsPos lam₁ lam₂ β (⌊β * (s : ℝ)⌋₊ : ℤ) s ≤ C)
    {n : ℕ} {T : ℝ≥0} (hn : β * (T : ℝ) < (n : ℝ)) :
    regret p₁ p₂ lam₁ lam₂ β n T ≤
      p₁ * C * (canonicalTwoClassMeasure lam₁ lam₂).real
        {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T, (samplePath β n ω.1 ω.2 T t : ℝ) < β * (t : ℝ)} := by
  let P := canonicalTwoClassMeasure lam₁ lam₂
  have hM₁ := isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂
  have hM₂ := isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂
  have hind := indepFun_canonicalTwoClass lam₁ lam₂
  have hp₁ : 0 ≤ p₁ := hp₂.trans hp
  have hC0 : 0 ≤ C :=
    (by rw [expectedFinalAbsPos_def]; exact integral_nonneg fun _ ↦ abs_nonneg _ :
      0 ≤ expectedFinalAbsPos lam₁ lam₂ β (⌊β * ((1 : ℝ≥0) : ℝ)⌋₊ : ℤ) 1).trans
      (hfloor 1 zero_lt_one)
  rcases eq_or_ne T 0 with rfl | hT0
  · have hreg0 : regret p₁ p₂ lam₁ lam₂ β n 0 = 0 := by
      rw [regret_def]; refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_isSimpleDisjointConfig hM₁ hM₂ hind] with ω hcfg
      have := hcfg.1; have := hcfg.2.1
      simp [hindsight_optimal_of_above_line hcfg p₁ p₂ β n 0
        fun t ht ↦ by rw [nonpos_iff_eq_zero.mp ht]; simp]
    rw [hreg0]; exact mul_nonneg (mul_nonneg hp₁ hC0) measureReal_nonneg
  · obtain ⟨CrossM, hCrossM_meas, _, hnot_raw_ae, hCrossM_le⟩ :=
      exists_measurableSet_cross_integral_le hβ hfloor (pos_iff_ne_zero.mpr hT0) hn
    have hreg_ae : (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
        hindsightRevenue p₁ p₂ n ω.1 ω.2 T - policyRevenue p₁ p₂ β n ω.1 ω.2 T) ≤ᵐ[P]
        fun ω ↦ p₁ * CrossM.indicator (fun ω ↦ |(finalExtInv β ω.1 ω.2 T n : ℝ)|) ω := by
      filter_upwards [ae_isSimpleDisjointConfig hM₁ hM₂ hind, hnot_raw_ae] with ω hcfg hnot_raw
      by_cases hmem : ω ∈ CrossM
      · rw [Set.indicator_of_mem hmem]; exact pathwise_regret_le_mul_abs hp₂ hp β n ω.1 ω.2 T
      · rw [Set.indicator_of_notMem hmem, mul_zero,
          hindsight_optimal_of_above_line hcfg p₁ p₂ β n T (hnot_raw hmem), sub_self]
    have h1 : regret p₁ p₂ lam₁ lam₂ β n T ≤
        p₁ * ∫ ω, CrossM.indicator (fun ω ↦ |(finalExtInv β ω.1 ω.2 T n : ℝ)|) ω ∂P := by
      rw [regret_def, ← integral_const_mul]
      exact integral_mono_ae (integrable_hindsight_sub_policyRevenue hM₁ hM₂ hind p₁ p₂ β n T)
        (((integrable_abs_finalExtInv hM₁ hM₂ hind β T n).indicator hCrossM_meas).const_mul p₁)
        hreg_ae
    exact (h1.trans (mul_le_mul_of_nonneg_left hCrossM_le hp₁)).trans_eq (mul_assoc p₁ C _).symm

end Papers.arxiv_2403_11443
