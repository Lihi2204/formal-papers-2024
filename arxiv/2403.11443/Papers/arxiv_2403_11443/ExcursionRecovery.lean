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

public import Papers.arxiv_2403_11443.ExcursionRecoveryDyadic

import PaperLib.Statistics.Sequential.WaldIdentity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2403_11443.RegimeBounds
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Independence

/-!
# Expected Below-Line Recovery Time and Coincidence with the DLP Proportion

This module establishes the full excursion recovery duration `𝔼[B]` and its coincidence with the
deterministic linear program `\eqref{baseDLP}` in Banerjee, Erera, and Toriello
(`arXiv:2403.11443v2`, Section 2.5, lines 432–443), under standard Lean axioms:

- **Full excursion recovery duration `B`**: almost-sure finiteness, integrability, and Hodge's
  formula `𝔼[excursionBelowTime β] = (lam₁ + lam₂ - β) / (κ * (β - lam₁))` for
  `lam₁ < β < lam₁ + lam₂` (`ae_excursionBelowTime_lt_top`,
  `integrable_toReal_excursionBelowTime`, `integral_excursionBelowTime`).
- **DLP proportion coincidence**: Equations (438)–(442), proving
  `𝔼[A] / (𝔼[A] + 𝔼[B]) = (β - lam₁) / lam₂` and identifying this ratio with the optimal online
  acceptance proportion `z₂*` of `\eqref{baseDLP}` on the `β`-line `n = β * T`
  (`excursion_above_ratio_eq`, `excursion_above_ratio_eq_dlp`).

## Main declarations

- `Papers.«arxiv-2403.11443».ae_excursionBelowTime_lt_top`,
  `Papers.«arxiv-2403.11443».integrable_toReal_excursionBelowTime`,
  `Papers.«arxiv-2403.11443».integral_excursionBelowTime`.
- `Papers.«arxiv-2403.11443».excursion_above_ratio_eq`,
  `Papers.«arxiv-2403.11443».excursion_above_ratio_eq_dlp`.

## Source correspondence

- `_main.tex` (`arXiv:2403.11443v2`), Section 2.5 (lines
  432–443) and `\eqref{baseDLP}` (line 157): all declarations in this module.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2403_11443

/-! ### 4. Jointly Measurable Recovery Surrogate and Full Excursion Time `𝔼[B]` -/

private noncomputable def belowRecoveryAux (β y : ℝ) (μ₁ : Measure ℝ≥0) : ℝ≥0∞ :=
  if y ≤ 0 then 0
  else ⨅ q : {q : ℚ // 0 ≤ q},
    if y < β * (q.1 : ℝ) - (arrivalCount μ₁ (Real.toNNReal (q.1 : ℝ)) : ℝ)
    then (Real.toNNReal (q.1 : ℝ) : ℝ≥0∞) else ⊤

private theorem measurable_belowRecoveryAux (β : ℝ) :
    Measurable (fun p : ℝ × Measure ℝ≥0 ↦ belowRecoveryAux β p.1 p.2) := by
  refine Measurable.ite (measurableSet_Iic.preimage measurable_fst) measurable_const
    (Measurable.iInf fun q ↦ ?_)
  have hm : Measurable (fun p : ℝ × Measure ℝ≥0 ↦
      β * (q.1 : ℝ) - (arrivalCount p.2 (Real.toNNReal (q.1 : ℝ)) : ℝ)) :=
    measurable_const.sub (Measurable.of_discrete.comp
      ((measurable_arrivalCount' (Real.toNNReal (q.1 : ℝ))).comp measurable_snd))
  exact Measurable.ite (measurableSet_lt measurable_fst hm) measurable_const measurable_const

private theorem belowRecoveryAux_eq {μ₁ : Measure ℝ≥0} [IsLocallyFiniteMeasure μ₁]
    (hint₁ : μ₁.IsIntegerValued) {β : ℝ} (hβ : 0 < β) (y : ℝ) :
    belowRecoveryAux β y μ₁ = excursionBelowTimeFrom β y μ₁ := by
  by_cases hy : y ≤ 0
  · rw [belowRecoveryAux, ite_eq_left hy, excursionBelowTimeFrom_nonpos hy]
  · rw [belowRecoveryAux, ite_eq_right hy]
    apply le_antisymm
    · refine le_sInf ?_; rintro _ ⟨v, hv, rfl⟩
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      obtain ⟨δ, hδ_pos, hc⟩ := exists_right_const_count' hint₁ v
      obtain ⟨q, hvq, hqb⟩ := exists_rat_btwn (show (v : ℝ) < (v : ℝ) + min (δ : ℝ) (ε : ℝ) by
        linarith [lt_min (NNReal.coe_pos.mpr hδ_pos) (NNReal.coe_pos.mpr hε)])
      have hq_nn : (0 : ℚ) ≤ q := by exact_mod_cast (v.coe_nonneg.trans hvq.le)
      let qnn : ℝ≥0 := Real.toNNReal (q : ℝ)
      have hq_le_δ : qnn ≤ v + δ := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity), NNReal.coe_add]
        linarith [min_le_left (δ : ℝ) (ε : ℝ)]
      have hq_cond : y < β * (q : ℝ) - (arrivalCount μ₁ qnn : ℝ) := by
        rw [hc qnn ⟨(Real.le_toNNReal_iff_coe_le (by positivity)).mpr hvq.le, hq_le_δ⟩]
        have hv' : y ≤ β * (v : ℝ) - (arrivalCount μ₁ v : ℝ) := hv
        linarith [mul_lt_mul_of_pos_left hvq hβ]
      refine ((iInf_le _ ⟨q, hq_nn⟩).trans (by rw [ite_eq_left hq_cond])).trans ?_
      rw [← ENNReal.coe_add, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
        Real.coe_toNNReal _ (by positivity), NNReal.coe_add]
      linarith [min_le_right (δ : ℝ) (ε : ℝ)]
    · refine le_iInf fun q ↦ ?_; split_ifs with hq
      · refine sInf_le ⟨Real.toNNReal (q.1 : ℝ), ?_, rfl⟩
        change y ≤ β * (Real.toNNReal (q.1 : ℝ) : ℝ) -
          (arrivalCount μ₁ (Real.toNNReal (q.1 : ℝ)) : ℝ)
        rw [Real.coe_toNNReal _ (Rat.cast_nonneg.mpr q.2)]; exact hq.le
      · exact le_top

private theorem lintegral_belowRecoveryAux_shift {lam₁ lam₂ : ℝ≥0} {β : ℝ}
    (hβ₁ : (lam₁ : ℝ) < β) (a : ℝ≥0)
    {U : Set (Measure ℝ≥0 × Measure ℝ≥0)} (hU : MeasurableSet U)
    {Y : (Measure ℝ≥0 × Measure ℝ≥0) → ℝ} (hY : Measurable Y) :
    let P := canonicalTwoClassMeasure lam₁ lam₂
    let R := fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
      (ω.1.restrict (Set.Ioc 0 a), ω.2.restrict (Set.Ioc 0 a))
    ∫⁻ ω in R ⁻¹' U, belowRecoveryAux β (Y (R ω)) (shiftMeasure ω.1 a) ∂P =
      ∫⁻ ω in R ⁻¹' U, ENNReal.ofReal (max 0 (Y (R ω)) / (β - (lam₁ : ℝ))) ∂P := by
  intro P R
  let S := fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ (shiftMeasure ω.1 a, shiftMeasure ω.2 a)
  have hβ₀ : 0 < β := lam₁.coe_nonneg.trans_lt hβ₁
  have hrest : Measurable (fun μ : Measure ℝ≥0 ↦ μ.restrict (Set.Ioc 0 a)) :=
    Measure.measurable_measure.mpr fun _ hA ↦ by
      simpa only [Measure.restrict_apply hA] using
        Measure.measurable_coe (hA.inter measurableSet_Ioc)
  have hR_meas : Measurable R :=
    (hrest.comp measurable_fst).prodMk (hrest.comp measurable_snd)
  have hS_meas : Measurable S :=
    ((measurable_shiftMeasure' a).comp measurable_fst).prodMk
      ((measurable_shiftMeasure' a).comp measurable_snd)
  have hind := indepFun_restrict_Ioc_shiftMeasure
    (isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂)
    (isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂)
    (indepFun_canonicalTwoClass lam₁ lam₂) a
  have hmap_RS : P.map (fun ω ↦ (R ω, S ω)) = (P.map R).prod P := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hR_meas.aemeasurable hS_meas.aemeasurable).mp hind,
      (hasLaw_shiftPair' lam₁ lam₂ a).map_eq]
  have hinner (y : ℝ) : ∫⁻ q : Measure ℝ≥0 × Measure ℝ≥0, belowRecoveryAux β y q.1 ∂P =
      ENNReal.ofReal (max 0 y / (β - (lam₁ : ℝ))) := by
    rcases le_or_gt y 0 with hy | hy
    · have h0 : ∀ q : Measure ℝ≥0 × Measure ℝ≥0, belowRecoveryAux β y q.1 = 0 := fun q ↦ by
        rw [belowRecoveryAux, ite_eq_left hy]
      simp [h0, max_eq_left hy]
    · have hae : (fun q : Measure ℝ≥0 × Measure ℝ≥0 ↦ belowRecoveryAux β y q.1) =ᵐ[P]
          fun q ↦ ENNReal.ofReal (excursionBelowTimeFrom β y q.1).toReal := by
        filter_upwards
          [ae_isSimpleDisjointConfig (isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂)
            (isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂)
            (indepFun_canonicalTwoClass lam₁ lam₂),
          ae_excursionBelowTimeFrom_lt_top (lam₂ := lam₂) hβ₁ hy.le] with q hcfg hlt
        have _ := hcfg.1; rw [belowRecoveryAux_eq hcfg.2.2.1 hβ₀ y, ENNReal.ofReal_toReal hlt.ne]
      rw [lintegral_congr_ae hae,
        ← ofReal_integral_eq_lintegral_ofReal
          (integrable_toReal_excursionBelowTimeFrom (lam₂ := lam₂) hβ₁ hy.le)
          (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg),
        integral_excursionBelowTimeFrom (lam₂ := lam₂) hβ₁ hy.le, max_eq_right hy.le]
  let G : (Measure ℝ≥0 × Measure ℝ≥0) × (Measure ℝ≥0 × Measure ℝ≥0) → ℝ≥0∞ :=
    fun z ↦ (U ×ˢ Set.univ).indicator (fun w ↦ belowRecoveryAux β (Y w.1) w.2.1) z
  have hG_meas : Measurable G :=
    ((measurable_belowRecoveryAux β).comp ((hY.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))).indicator (hU.prod MeasurableSet.univ)
  let F : (Measure ℝ≥0 × Measure ℝ≥0) → ℝ≥0∞ :=
    fun p ↦ U.indicator (fun p' ↦ ENNReal.ofReal (max 0 (Y p') / (β - (lam₁ : ℝ)))) p
  have hF_meas : Measurable F :=
    (ENNReal.measurable_ofReal.comp ((measurable_const.max hY).div_const _)).indicator hU
  rw [← lintegral_indicator (hU.preimage hR_meas),
    show (R ⁻¹' U).indicator (fun ω ↦ belowRecoveryAux β (Y (R ω)) (S ω).1) =
      fun ω ↦ G (R ω, S ω) by ext ω; by_cases hω : R ω ∈ U <;> simp [G, hω],
    ← lintegral_map hG_meas (hR_meas.prodMk hS_meas), hmap_RS,
    lintegral_prod _ hG_meas.aemeasurable]
  have hslice : ∀ p : Measure ℝ≥0 × Measure ℝ≥0,
      ∫⁻ q : Measure ℝ≥0 × Measure ℝ≥0, G (p, q) ∂P = F p := by
    intro p; by_cases hp : p ∈ U
    · simp only [G, F, Set.indicator_of_mem hp,
        Set.indicator_of_mem (Set.mk_mem_prod hp (Set.mem_univ _))]
      exact hinner (Y p)
    · have hnot : ∀ q : Measure ℝ≥0 × Measure ℝ≥0, (p, q) ∉ U ×ˢ Set.univ := fun q h ↦ hp h.1
      simp [G, F, hp, hnot]
  simp_rw [hslice]
  rw [lintegral_map hF_meas hR_meas, ← lintegral_indicator (hU.preimage hR_meas)]
  congr 1

private theorem excursionBelowTimeFrom_shift_le_of_le
    {μ₁ μ₂ : Measure ℝ≥0} (hcfg : IsSimpleDisjointConfig μ₁ μ₂)
    {β : ℝ} (hβ : 0 < β) {t M2 : ℝ≥0} (ht : t ≤ M2) :
    excursionBelowTimeFrom β
      (((arrivalCount μ₁ t + arrivalCount μ₂ t : ℕ) : ℝ) - β * (t : ℝ)) (shiftMeasure μ₁ t) ≤
      (M2 : ℝ≥0∞) +
        excursionBelowTimeFrom β
          ((arrivalCount μ₁ M2 + arrivalCount μ₂ M2 : ℕ) : ℝ) (shiftMeasure μ₁ M2) := by
  have _ := hcfg.1; have _ := hcfg.2.1
  have hcfg_t := isSimpleDisjointConfig_shiftMeasure hcfg t
  have hcfg_M := isSimpleDisjointConfig_shiftMeasure hcfg M2
  have _ := hcfg_t.1; have _ := hcfg_M.1
  let y_t : ℝ := ((arrivalCount μ₁ t + arrivalCount μ₂ t : ℕ) : ℝ) - β * (t : ℝ)
  let y_M : ℝ := ((arrivalCount μ₁ M2 + arrivalCount μ₂ M2 : ℕ) : ℝ)
  rcases le_or_gt y_t 0 with hyt0 | hyt0
  · rw [excursionBelowTimeFrom_nonpos hyt0]; exact zero_le
  · set B_M := excursionBelowTimeFrom β y_M (shiftMeasure μ₁ M2)
    by_cases htop : B_M = ⊤
    · simp [htop]
    · set w : ℝ≥0 := B_M.toNNReal
      have hw_eq : (w : ℝ≥0∞) = B_M := ENNReal.coe_toNNReal htop
      have hw_ineq : y_M ≤ β * (w : ℝ) - (arrivalCount (shiftMeasure μ₁ M2) w : ℝ) := by
        rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ)
            (arrivalCount μ₁ M2 + arrivalCount μ₂ M2)) with hyM0 | hyM0
        · have hyM_eq : y_M = 0 := hyM0.symm
          rw [hyM_eq]; simp [w, B_M, hyM_eq, excursionBelowTimeFrom_nonpos le_rfl]
        · exact (excursionBelowTimeFrom_spec hcfg_M.2.2.1 hβ hyM0 htop).2.2.ge
      let v : ℝ≥0 := (M2 - t) + w
      have htv : t + v = M2 + w := by dsimp [v]; rw [← add_assoc, add_tsub_cancel_of_le ht]
      have hcnt_v : arrivalCount (shiftMeasure μ₁ t) v + arrivalCount μ₁ t ≤
          arrivalCount μ₁ M2 + arrivalCount (shiftMeasure μ₁ M2) w := by
        have h1 := arrivalCount_add_shift hcfg.2.2.1 t v
        have h2 := arrivalCount_add_shift hcfg.2.2.1 M2 w
        rw [htv, h2] at h1; omega
      have hmem : y_t ≤ β * (v : ℝ) - (arrivalCount (shiftMeasure μ₁ t) v : ℝ) := by
        have hv_ge : (w : ℝ) ≤ (v : ℝ) := by
          dsimp [v]; exact le_add_of_nonneg_left (M2 - t).coe_nonneg
        have hβv : β * (w : ℝ) ≤ β * (v : ℝ) := mul_le_mul_of_nonneg_left hv_ge hβ.le
        have hcnt_R : (arrivalCount (shiftMeasure μ₁ t) v : ℝ) + (arrivalCount μ₁ t : ℝ) ≤
            (arrivalCount μ₁ M2 : ℝ) + (arrivalCount (shiftMeasure μ₁ M2) w : ℝ) := by
          exact_mod_cast hcnt_v
        have hcnt2_R : (arrivalCount μ₂ t : ℝ) ≤ (arrivalCount μ₂ M2 : ℝ) :=
          Nat.cast_le.mpr (arrivalCount_mono ht)
        have hβt_nn : 0 ≤ β * (t : ℝ) := mul_nonneg hβ.le t.coe_nonneg
        dsimp [y_t]; dsimp [y_M] at hw_ineq; push_cast at hw_ineq ⊢; linarith
      calc excursionBelowTimeFrom β y_t (shiftMeasure μ₁ t)
          ≤ (v : ℝ≥0∞) := sInf_le ⟨v, hmem, rfl⟩
        _ ≤ ((M2 + w : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr (add_le_add_left tsub_le_self w)
        _ = (M2 : ℝ≥0∞) + B_M := by rw [ENNReal.coe_add, hw_eq]

private theorem excursionBelowTimeFrom_shift_add' {μ₁ : Measure ℝ≥0} [IsLocallyFiniteMeasure μ₁]
    (hint₁ : μ₁.IsIntegerValued) {β y : ℝ} (hβ : 0 < β) {a ε : ℝ≥0} (hβε : β * (ε : ℝ) < y)
    (hcnt_eq : arrivalCount μ₁ (a + ε) = arrivalCount μ₁ a) :
    excursionBelowTimeFrom β (y - β * (ε : ℝ)) (shiftMeasure μ₁ (a + ε)) + (ε : ℝ≥0∞) =
      excursionBelowTimeFrom β y (shiftMeasure μ₁ a) := by
  have hzero : μ₁ (Set.Ioc a (a + ε)) = 0 :=
    arrivalCount_Ioc_zero_of_eq hint₁ (le_add_of_nonneg_right ε.coe_nonneg) hcnt_eq
  have hcnt_shift (w : ℝ≥0) :
      arrivalCount (shiftMeasure μ₁ (a + ε)) w = arrivalCount (shiftMeasure μ₁ a) (ε + w) := by
    rw [arrivalCount_def, arrivalCount_def, shiftMeasure_Ioc, shiftMeasure_Ioc]
    have hsplit : Set.Ioc a (a + (ε + w)) = Set.Ioc a (a + ε) ∪ Set.Ioc (a + ε) (a + ε + w) := by
      rw [← add_assoc]
      exact (Set.Ioc_union_Ioc_eq_Ioc (le_add_of_nonneg_right ε.coe_nonneg)
        (le_add_of_nonneg_right w.coe_nonneg) :
          Set.Ioc a (a + ε) ∪ Set.Ioc (a + ε) (a + ε + w) = Set.Ioc a (a + ε + w)).symm
    rw [show Set.Ioc (0 + (a + ε)) (w + (a + ε)) = Set.Ioc (a + ε) (a + ε + w) by
        rw [zero_add, add_comm w (a + ε)],
      show Set.Ioc (0 + a) (ε + w + a) = Set.Ioc a (a + (ε + w)) by
        rw [zero_add, add_comm (ε + w) a],
      hsplit, measure_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc, hzero, zero_add]
  simp only [excursionBelowTimeFrom_def]
  apply le_antisymm
  · rw [ENNReal.sInf_add]; refine le_sInf ?_; rintro _ ⟨u, hu, rfl⟩
    by_cases hεu : ε ≤ u
    · let w : ℝ≥0 := u - ε; have hw_eq : ε + w = u := add_tsub_cancel_of_le hεu
      have hw_mem : y - β * (ε : ℝ) ≤ β * (w : ℝ) -
          (arrivalCount (shiftMeasure μ₁ (a + ε)) w : ℝ) := by
        rw [hcnt_shift w, hw_eq, NNReal.coe_sub hεu]
        have hu' : y ≤ β * (u : ℝ) - (arrivalCount (shiftMeasure μ₁ a) u : ℝ) := hu; linarith
      calc (⨅ b ∈ (↑) '' {w : ℝ≥0 | y - β * (ε : ℝ) ≤ β * (w : ℝ) -
            (arrivalCount (shiftMeasure μ₁ (a + ε)) w : ℝ)}, b + (ε : ℝ≥0∞))
          ≤ (w : ℝ≥0∞) + (ε : ℝ≥0∞) := iInf₂_le (w : ℝ≥0∞) ⟨w, hw_mem, rfl⟩
        _ = (u : ℝ≥0∞) := by rw [← ENNReal.coe_add, add_comm, hw_eq]
    · push Not at hεu
      have hu' : y ≤ β * (u : ℝ) - (arrivalCount (shiftMeasure μ₁ a) u : ℝ) := hu
      have h0le : (0 : ℝ) ≤ arrivalCount (shiftMeasure μ₁ a) u := Nat.cast_nonneg _
      have hβu : β * (u : ℝ) < β * (ε : ℝ) := mul_lt_mul_of_pos_left (NNReal.coe_lt_coe.mpr hεu) hβ
      linarith
  · rw [ENNReal.sInf_add]; refine le_iInf₂ ?_; rintro _ ⟨w, hw, rfl⟩
    have hu_mem : y ≤ β * ((ε + w : ℝ≥0) : ℝ) -
        (arrivalCount (shiftMeasure μ₁ a) (ε + w) : ℝ) := by
      rw [← hcnt_shift w, NNReal.coe_add]
      have hw' : y - β * (ε : ℝ) ≤ β * (w : ℝ) -
        (arrivalCount (shiftMeasure μ₁ (a + ε)) w : ℝ) := hw; linarith
    calc sInf ((↑) '' {u : ℝ≥0 | y ≤ β * (u : ℝ) - (arrivalCount (shiftMeasure μ₁ a) u : ℝ)})
        ≤ ((ε + w : ℝ≥0) : ℝ≥0∞) := sInf_le ⟨ε + w, hu_mem, rfl⟩
      _ = (w : ℝ≥0∞) + (ε : ℝ≥0∞) := by rw [ENNReal.coe_add, add_comm]

private theorem recovery_tail_prob {lam₁ lam₂ : ℝ≥0} {β : ℝ}
    (hβ₁ : (lam₁ : ℝ) < β) (hβ₂ : β < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) {t : ℝ≥0} (ht : 0 < (t : ℝ)) :
    (canonicalTwoClassMeasure lam₁ lam₂).real
        {ω | ((arrivalCount ω.1 t + arrivalCount ω.2 t : ℕ) : ℝ) ≤ β * (t : ℝ)} ≤
      Real.exp (-((((lam₁ + lam₂ : ℝ≥0) : ℝ) - β) ^ 2 / (2 * ((lam₁ + lam₂ : ℝ≥0) : ℝ))) *
        (t : ℝ)) := by
  let P := canonicalTwoClassMeasure lam₁ lam₂
  let r : ℝ≥0 := lam₁ + lam₂
  have hM₁ := isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂
  have hM₂ := isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂
  have hβ₀ : 0 < β := lam₁.coe_nonneg.trans_lt hβ₁
  have hgap₂ : 0 < (r : ℝ) - β := sub_pos.mpr hβ₂
  have hr_pos : 0 < (r : ℝ) := hβ₀.trans hβ₂
  let x : ℝ := ((r : ℝ) - β) * (t : ℝ)
  have hx_pos : 0 < x := mul_pos hgap₂ ht
  have hx_le : x ≤ ((r * t : ℝ≥0) : ℝ) := by rw [NNReal.coe_mul]; dsimp [x]; nlinarith
  have hlaw : HasLaw (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
      arrivalCount ω.1 t + arrivalCount ω.2 t) (poissonMeasure (r * t)) P := by
    have hind := (indepFun_canonicalTwoClass lam₁ lam₂).comp (measurable_arrivalCount' t)
      (measurable_arrivalCount' t)
    have hadd :=
      hind.hasLaw_add_poissonMeasure (hasLaw_arrivalCount hM₁ t) (hasLaw_arrivalCount hM₂ t)
    rw [show r * t = lam₁ * t + lam₂ * t from add_mul lam₁ lam₂ t]
    exact hadd
  have hpre := hlaw.measureReal_eq (p := fun m : ℕ ↦ (m : ℝ) ≤ ((r * t : ℝ≥0) : ℝ) - x)
    MeasurableSet.of_discrete
  have hset_eq : {ω : Measure ℝ≥0 × Measure ℝ≥0 |
      ((arrivalCount ω.1 t + arrivalCount ω.2 t : ℕ) : ℝ) ≤ β * (t : ℝ)} =
      {ω : Measure ℝ≥0 × Measure ℝ≥0 |
        ((arrivalCount ω.1 t + arrivalCount ω.2 t : ℕ) : ℝ) ≤ ((r * t : ℝ≥0) : ℝ) - x} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    rw [show ((r * t : ℝ≥0) : ℝ) - x = β * (t : ℝ) by rw [NNReal.coe_mul]; dsimp only [x]; ring]
  rw [hset_eq, hpre]
  exact (poissonMeasure_real_Iic_le_exp (r * t) hx_pos hx_le).trans_eq (congrArg Real.exp (by
    rw [NNReal.coe_mul]; dsimp [x, r]; field_simp [hr_pos.ne', ht.ne']))

private theorem lintegral_recoveryDomBound_lt_top {lam₁ lam₂ : ℝ≥0} {β : ℝ}
    (hβ₁ : (lam₁ : ℝ) < β) (hβ₂ : β < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    let P := canonicalTwoClassMeasure lam₁ lam₂
    let F : ℕ → Set (Measure ℝ≥0 × Measure ℝ≥0) := fun M ↦
      {ω | ((arrivalCount ω.1 M + arrivalCount ω.2 M : ℕ) : ℝ) ≤ β * (M : ℝ)}
    let U_M : ℕ → (Measure ℝ≥0 × Measure ℝ≥0) → ℝ≥0∞ := fun M ω ↦
      ((M + 2 : ℕ) : ℝ≥0∞) + belowRecoveryAux β
        ((arrivalCount ω.1 (M + 2 : ℕ) + arrivalCount ω.2 (M + 2 : ℕ) : ℕ) : ℝ)
        (shiftMeasure ω.1 (M + 2 : ℕ))
    ∫⁻ ω, (U_M 0 ω + ∑' M : ℕ, (F M).indicator (U_M M) ω) ∂P < ⊤ := by
  intro P F U_M
  let r : ℝ≥0 := lam₁ + lam₂
  have hM₁ := isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂
  have hM₂ := isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂
  have hβ₀ : 0 < β := lam₁.coe_nonneg.trans_lt hβ₁
  have hgap₁ : 0 < β - (lam₁ : ℝ) := sub_pos.mpr hβ₁
  have hgap₂ : 0 < (r : ℝ) - β := sub_pos.mpr hβ₂
  let c : ℝ := ((r : ℝ) - β) ^ 2 / (2 * (r : ℝ))
  have hc : 0 < c := div_pos (sq_pos_of_ne_zero hgap₂.ne')
    (mul_pos zero_lt_two (hβ₀.trans hβ₂))
  have hF_meas (M : ℕ) : MeasurableSet (F M) := measurableSet_le (Measurable.of_discrete.comp
    ((measurable_arrivalCount' M).comp measurable_fst |>.add
      ((measurable_arrivalCount' M).comp measurable_snd))) measurable_const
  let y_M (M : ℕ) (p : Measure ℝ≥0 × Measure ℝ≥0) : ℝ :=
    ((arrivalCount p.1 ((M + 2 : ℕ) : ℝ≥0) + arrivalCount p.2 ((M + 2 : ℕ) : ℝ≥0) : ℕ) : ℝ)
  have hy_meas (M : ℕ) : Measurable (y_M M) := Measurable.of_discrete.comp
    (((measurable_arrivalCount' (M + 2 : ℕ)).comp measurable_fst).add
      ((measurable_arrivalCount' (M + 2 : ℕ)).comp measurable_snd))
  have hUM_meas (M : ℕ) : Measurable (U_M M) :=
    measurable_const.add ((measurable_belowRecoveryAux β).comp
      ((hy_meas M).prodMk ((measurable_shiftMeasure' (M + 2 : ℕ)).comp measurable_fst)))
  have hU0_lt : ∫⁻ ω, U_M 0 ω ∂P < ⊤ := by
    have huniv := lintegral_belowRecoveryAux_shift (lam₂ := lam₂) hβ₁ ((0 + 2 : ℕ) : ℝ≥0)
      MeasurableSet.univ (hy_meas 0)
    have hy0_eq : ∀ ω : Measure ℝ≥0 × Measure ℝ≥0,
        y_M 0 (ω.1.restrict (Set.Ioc 0 ((0 + 2 : ℕ) : ℝ≥0)),
          ω.2.restrict (Set.Ioc 0 ((0 + 2 : ℕ) : ℝ≥0))) = y_M 0 ω := fun ω ↦ by
      simp [y_M, arrivalCount_def, Measure.restrict_apply measurableSet_Ioc]
    simp only [Set.preimage_univ, Measure.restrict_univ, hy0_eq] at huniv
    dsimp only [y_M] at huniv; dsimp only [U_M]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, huniv]
    refine ENNReal.add_lt_top.mpr ⟨by norm_num, ?_⟩
    have h2_int : Integrable (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
        max 0 (y_M 0 ω) / (β - (lam₁ : ℝ))) P :=
      (((integrable_arrivalCount hM₁ 2).add (integrable_arrivalCount hM₂ 2)).congr
        (ae_of_all _ fun _ ↦ by
          dsimp only [y_M]
          rw [max_eq_right (Nat.cast_nonneg _)]
          simp only [zero_add, Nat.cast_ofNat, Nat.cast_add]
          rfl)).div_const _
    rw [← ofReal_integral_eq_lintegral_ofReal h2_int
      (ae_of_all _ fun _ ↦ div_nonneg (le_max_left _ _) hgap₁.le)]
    exact ENNReal.ofReal_lt_top
  have hUM_le (M : ℕ) (hM1 : 1 ≤ M) :
      ∫⁻ ω, (F M).indicator (U_M M) ω ∂P ≤
        ENNReal.ofReal (1 + (β + 2 * (r : ℝ)) / (β - (lam₁ : ℝ))) *
          (((M + 2 : ℕ) : ℝ≥0∞) * P (F M)) := by
    let a : ℝ≥0 := (M + 2 : ℕ)
    let R := fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
      (ω.1.restrict (Set.Ioc 0 a), ω.2.restrict (Set.Ioc 0 a))
    let F_R : Set (Measure ℝ≥0 × Measure ℝ≥0) :=
      {p | ((arrivalCount p.1 M + arrivalCount p.2 M : ℕ) : ℝ) ≤ β * (M : ℝ)}
    have hFR_meas : MeasurableSet F_R := measurableSet_le (Measurable.of_discrete.comp
      ((measurable_arrivalCount' M).comp measurable_fst |>.add
        ((measurable_arrivalCount' M).comp measurable_snd))) measurable_const
    have hFR_pre : R ⁻¹' F_R = F M := by
      ext ω
      have hsub : Set.Ioc (0 : ℝ≥0) M ⊆ Set.Ioc 0 a :=
        Set.Ioc_subset_Ioc_right (show (M : ℝ≥0) ≤ a from by
          dsimp only [a]; exact_mod_cast (by omega : M ≤ M + 2))
      have hcnt (μ : Measure ℝ≥0) :
          arrivalCount (μ.restrict (Set.Ioc 0 a)) M = arrivalCount μ M := by
        simp [arrivalCount_def, Measure.restrict_apply measurableSet_Ioc,
          Set.inter_eq_self_of_subset_left hsub]
      simp only [Set.mem_preimage, F_R, F, Set.mem_ofPred_eq, R, hcnt]
    have hy_R : ∀ ω : Measure ℝ≥0 × Measure ℝ≥0, y_M M (R ω) = y_M M ω := fun ω ↦ by
      simp [y_M, R, a, arrivalCount_def, Measure.restrict_apply measurableSet_Ioc]
    rw [lintegral_indicator (hF_meas M), ← hFR_pre]
    have hshift := lintegral_belowRecoveryAux_shift (lam₂ := lam₂) hβ₁ a hFR_meas (hy_meas M)
    dsimp only at hshift
    simp_rw [show ∀ ω : Measure ℝ≥0 × Measure ℝ≥0,
      y_M M (ω.1.restrict (Set.Ioc 0 a), ω.2.restrict (Set.Ioc 0 a)) = y_M M ω from hy_R] at hshift
    dsimp only [U_M]
    rw [lintegral_add_left measurable_const, setLIntegral_const, hshift, hFR_pre]
    have hcnt_int : ∫⁻ ω in F M, ENNReal.ofReal (max 0 (y_M M ω) / (β - (lam₁ : ℝ))) ∂P ≤
        ENNReal.ofReal ((β + 2 * (r : ℝ)) / (β - (lam₁ : ℝ))) *
          (((M + 2 : ℕ) : ℝ≥0∞) * P (F M)) := by
      let R_M := fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
        (ω.1.restrict (Set.Ioc 0 (M : ℝ≥0)), ω.2.restrict (Set.Ioc 0 (M : ℝ≥0)))
      have hRM_pre : R_M ⁻¹' F_R = F M := by
        ext ω; simp [R_M, F_R, F, arrivalCount_def, Measure.restrict_apply measurableSet_Ioc]
      have hae_pt : ∀ᵐ ω ∂P.restrict (F M),
          ENNReal.ofReal (max 0 (y_M M ω) / (β - (lam₁ : ℝ))) ≤
            ENNReal.ofReal (1 / (β - (lam₁ : ℝ))) * (ENNReal.ofReal (β * (M : ℝ)) +
              (arrivalCount (shiftMeasure ω.1 M) 2 : ℝ≥0∞) +
              (arrivalCount (shiftMeasure ω.2 M) 2 : ℝ≥0∞)) := by
        rw [ae_restrict_iff' (hF_meas M)]
        filter_upwards [ae_isSimpleDisjointConfig hM₁ hM₂
          (indepFun_canonicalTwoClass lam₁ lam₂)] with ω hcfg hωF
        have _ := hcfg.1; have _ := hcfg.2.1
        have hsplit : y_M M ω = ((arrivalCount ω.1 M + arrivalCount ω.2 M : ℕ) : ℝ) +
            ((arrivalCount (shiftMeasure ω.1 M) 2 : ℝ) +
              (arrivalCount (shiftMeasure ω.2 M) 2 : ℝ)) := by
          dsimp only [y_M]
          rw [show ((M + 2 : ℕ) : ℝ≥0) = (M : ℝ≥0) + 2 by push_cast; rfl,
            arrivalCount_add_shift hcfg.2.2.1 M 2, arrivalCount_add_shift hcfg.2.2.2.1 M 2]
          push_cast; ring
        rw [max_eq_right (Nat.cast_nonneg _), div_eq_inv_mul, one_div,
          ENNReal.ofReal_mul (inv_nonneg.mpr hgap₁.le)]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        change ENNReal.ofReal (y_M M ω) ≤ _
        rw [hsplit, ENNReal.ofReal_add (Nat.cast_nonneg _) (by positivity),
          ENNReal.ofReal_add (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        simp only [ENNReal.ofReal_natCast, ← add_assoc]
        have hF_enn : ((arrivalCount ω.1 M + arrivalCount ω.2 M : ℕ) : ℝ≥0∞) ≤
            ENNReal.ofReal (β * (M : ℝ)) := by
          rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hωF
        gcongr
      have hae_y := (lintegral_mono_ae hae_pt).trans (by
        have hm1 : Measurable (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
            (arrivalCount (shiftMeasure ω.1 M) 2 : ℝ≥0∞)) :=
          Measurable.of_discrete.comp ((measurable_arrivalCount' 2).comp
            ((measurable_shiftMeasure' M).comp measurable_fst))
        have hm2 : Measurable (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
            (arrivalCount (shiftMeasure ω.2 M) 2 : ℝ≥0∞)) :=
          Measurable.of_discrete.comp ((measurable_arrivalCount' 2).comp
            ((measurable_shiftMeasure' M).comp measurable_snd))
        have hmc : Measurable (fun _ : Measure ℝ≥0 × Measure ℝ≥0 ↦
            ENNReal.ofReal (β * (M : ℝ))) := measurable_const
        have hm12 : Measurable (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
            ENNReal.ofReal (β * (M : ℝ)) +
              (arrivalCount (shiftMeasure ω.1 M) 2 : ℝ≥0∞) +
              (arrivalCount (shiftMeasure ω.2 M) 2 : ℝ≥0∞)) :=
          (hmc.add hm1).add hm2
        rw [lintegral_const_mul _ hm12, lintegral_add_right _ hm2,
          lintegral_add_left hmc _, setLIntegral_const])
      have hS1 : ∫⁻ ω in F M, (arrivalCount (shiftMeasure ω.1 M) 2 : ℝ≥0∞) ∂P =
          P (F M) * ENNReal.ofReal ((lam₁ : ℝ) * 2) := by
        rw [← hRM_pre]
        have hf1 : Measurable (fun q : Measure ℝ≥0 × Measure ℝ≥0 ↦
            (arrivalCount q.1 2 : ℝ≥0∞)) :=
          Measurable.of_discrete.comp ((measurable_arrivalCount' 2).comp measurable_fst)
        change ∫⁻ ω in (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
            (ω.1.restrict (Set.Ioc 0 (M : ℝ≥0)),
              ω.2.restrict (Set.Ioc 0 (M : ℝ≥0)))) ⁻¹' F_R,
            (fun q : Measure ℝ≥0 × Measure ℝ≥0 ↦ (arrivalCount q.1 2 : ℝ≥0∞))
              (shiftMeasure ω.1 M, shiftMeasure ω.2 M) ∂P = _
        rw [setLIntegral_comp_shiftPair (M : ℝ≥0) hFR_meas hf1, lintegral_arrivalCount_eq' hM₁ 2]
        rfl
      have hS2 : ∫⁻ ω in F M, (arrivalCount (shiftMeasure ω.2 M) 2 : ℝ≥0∞) ∂P =
          P (F M) * ENNReal.ofReal ((lam₂ : ℝ) * 2) := by
        rw [← hRM_pre]
        have hf2 : Measurable (fun q : Measure ℝ≥0 × Measure ℝ≥0 ↦
            (arrivalCount q.2 2 : ℝ≥0∞)) :=
          Measurable.of_discrete.comp ((measurable_arrivalCount' 2).comp measurable_snd)
        change ∫⁻ ω in (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
            (ω.1.restrict (Set.Ioc 0 (M : ℝ≥0)),
              ω.2.restrict (Set.Ioc 0 (M : ℝ≥0)))) ⁻¹' F_R,
            (fun q : Measure ℝ≥0 × Measure ℝ≥0 ↦ (arrivalCount q.2 2 : ℝ≥0∞))
              (shiftMeasure ω.1 M, shiftMeasure ω.2 M) ∂P = _
        rw [setLIntegral_comp_shiftPair (M : ℝ≥0) hFR_meas hf2, lintegral_arrivalCount_eq' hM₂ 2]
        rfl
      refine hae_y.trans ?_
      rw [hS1, hS2, mul_comm (P (F M)) (ENNReal.ofReal ((lam₁ : ℝ) * 2)),
        mul_comm (P (F M)) (ENNReal.ofReal ((lam₂ : ℝ) * 2)),
        ← add_mul, ← add_mul, ← mul_assoc, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      rw [← ENNReal.ofReal_add (mul_nonneg hβ₀.le (Nat.cast_nonneg _)) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (div_nonneg zero_le_one hgap₁.le),
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (div_nonneg (by positivity) hgap₁.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hM_le : (M : ℝ) ≤ ((M + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ M + 2)
      have h1_le : (1 : ℝ) ≤ ((M + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M + 2)
      rw [show (r : ℝ) = (lam₁ : ℝ) + (lam₂ : ℝ) from NNReal.coe_add lam₁ lam₂,
        one_div, div_eq_inv_mul, mul_assoc ((β - (lam₁ : ℝ))⁻¹)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hgap₁.le)
      calc β * (M : ℝ) + (lam₁ : ℝ) * 2 + (lam₂ : ℝ) * 2
          ≤ β * ((M + 2 : ℕ) : ℝ) + 2 * ((lam₁ : ℝ) + (lam₂ : ℝ)) * 1 := by
            have hβM : β * (M : ℝ) ≤ β * ((M + 2 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left hM_le hβ₀.le
            linarith
        _ ≤ β * ((M + 2 : ℕ) : ℝ) +
              2 * ((lam₁ : ℝ) + (lam₂ : ℝ)) * ((M + 2 : ℕ) : ℝ) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left h1_le (by positivity))
        _ = (β + 2 * ((lam₁ : ℝ) + (lam₂ : ℝ))) * ((M + 2 : ℕ) : ℝ) := by ring
    refine (add_le_add le_rfl hcnt_int).trans_eq ?_
    rw [ENNReal.ofReal_add zero_le_one (div_nonneg (by positivity) hgap₁.le),
      ENNReal.ofReal_one, add_mul, one_mul]
  have hsum_lt : ∫⁻ ω, (∑' M : ℕ, (F M).indicator (U_M M) ω) ∂P < ⊤ := by
    rw [lintegral_tsum fun M ↦ ((hUM_meas M).indicator (hF_meas M)).aemeasurable,
      tsum_eq_add_tsum_ite 0]
    refine ENNReal.add_lt_top.mpr
      ⟨(lintegral_mono (Set.indicator_le_self _ _)).trans_lt hU0_lt, ?_⟩
    let C₀ : ℝ := 1 + (β + 2 * (r : ℝ)) / (β - (lam₁ : ℝ))
    have hdom_tsum :
        (∑' M : ℕ, if M = 0 then (0 : ℝ≥0∞) else ∫⁻ ω, (F M).indicator (U_M M) ω ∂P) ≤
          ENNReal.ofReal C₀ * ∑' M : ℕ, ((M + 2 : ℕ) : ℝ≥0∞) * P (F M) := by
      rw [← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun M ↦ ?_
      rcases eq_or_ne M 0 with rfl | hM0
      · simp
      · rw [ite_eq_right hM0]; exact hUM_le M (Nat.one_le_iff_ne_zero.mpr hM0)
    have hsum_add := lintegral_tsum_indicator_add_lt_top hF_meas hc
      (fun M hM1 ↦ recovery_tail_prob hβ₁ hβ₂ (Nat.cast_pos.mpr hM1)) 2
    rw [lintegral_tsum fun M ↦ (measurable_const.indicator (hF_meas M)).aemeasurable] at hsum_add
    simp only [lintegral_indicator_const (hF_meas _)] at hsum_add
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C₀)) hsum_add)
    exact hdom_tsum.trans_eq' (by congr 1; ext M; split_ifs <;> rfl)
  rw [lintegral_add_left (hUM_meas 0)]
  exact ENNReal.add_lt_top.mpr ⟨hU0_lt, hsum_lt⟩

private theorem lintegral_dyadic_W_enn_eq {lam₁ lam₂ : ℝ≥0} {β : ℝ} (hβ₁ : (lam₁ : ℝ) < β)
    (n : ℕ) :
    let P := canonicalTwoClassMeasure lam₁ lam₂
    let h : ℝ≥0 := 1 / (2 : ℝ≥0) ^ n
    let M_sum : Measure ℝ≥0 × Measure ℝ≥0 → Measure ℝ≥0 := fun ω ↦ ω.1 + ω.2
    let X := dyadicIncr M_sum h
    let D (m : ℕ) (ω : Measure ℝ≥0 × Measure ℝ≥0) : ℝ :=
      partialSumProcess X m ω - β * ((m : ℝ) * (h : ℝ))
    let τ : (Measure ℝ≥0 × Measure ℝ≥0) → WithTop ℕ := hittingAfter D (Set.Ioi 0) 1
    let Y (ω : Measure ℝ≥0 × Measure ℝ≥0) : ℝ :=
      stoppedValue (partialSumProcess X) τ ω - β * (((τ ω).untopA : ℝ) * (h : ℝ))
    let W_enn (ω : Measure ℝ≥0 × Measure ℝ≥0) : ℝ≥0∞ :=
      ∑' k : ℕ, {ω' | τ ω' = (k : WithTop ℕ)}.indicator
        (fun ω' ↦ belowRecoveryAux β (D k ω') (shiftMeasure ω'.1 ((k : ℝ≥0) * h))) ω
    (∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤ →
      Measurable W_enn ∧
      ∫⁻ ω, W_enn ω ∂P = ∫⁻ ω, ENNReal.ofReal (max 0 (Y ω) / (β - (lam₁ : ℝ))) ∂P) := by
  intro P h M_sum X D τ Y W_enn hτ_int
  have hMsum := isPoissonRandomMeasure_add' lam₁ lam₂
  have hτ_stop := isStoppingTime_hittingAfter_dyadic hMsum.measurable h
    (f := fun x m ↦ x - β * ((m : ℝ) * (h : ℝ)))
    (fun _ ↦ measurable_id.sub measurable_const) (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi 1
  have hX_meas (j : ℕ) : Measurable (X j) := by
    have heq : X j = fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
        (⌊((ω.1 + ω.2) (Set.Ioc ((j : ℝ≥0) * h) (((j + 1 : ℕ) : ℝ≥0) * h))).toNNReal⌋₊ : ℝ) := by
      ext ω; simp only [X, M_sum, dyadicIncr_def, dyadicCell_def]
    rw [heq]
    exact Measurable.of_discrete.comp
      ((Measure.measurable_coe measurableSet_Ioc).comp hMsum.measurable).ennreal_toNNReal.nat_floor
  have hD_meas (k : ℕ) : Measurable (D k) :=
    (Finset.measurable_sum _ fun j _ ↦ hX_meas j).sub measurable_const
  have hY_meas : Measurable Y :=
    (measurable_stoppedValue_of_countable (fun m ↦ Finset.measurable_sum _ fun j _ ↦ hX_meas j)
      hτ_stop.measurable').sub (measurable_const.mul
        ((Measurable.of_discrete.comp hτ_stop.measurable'.untopA).mul measurable_const))
  have hE_meas (k : ℕ) : MeasurableSet {ω' | τ ω' = (k : WithTop ℕ)} :=
    hτ_stop.measurable' (measurableSet_singleton (k : WithTop ℕ))
  have hW_term_meas (k : ℕ) : Measurable ({ω' | τ ω' = (k : WithTop ℕ)}.indicator
      (fun ω' ↦ belowRecoveryAux β (D k ω') (shiftMeasure ω'.1 ((k : ℝ≥0) * h)))) :=
    ((measurable_belowRecoveryAux β).comp ((hD_meas k).prodMk
      ((measurable_shiftMeasure' ((k : ℝ≥0) * h)).comp measurable_fst))).indicator (hE_meas k)
  refine ⟨Measurable.tsum hW_term_meas, ?_⟩
  rw [lintegral_tsum fun k ↦ (hW_term_meas k).aemeasurable]
  have hterm (k : ℕ) :
      ∫⁻ ω, {ω' | τ ω' = (k : WithTop ℕ)}.indicator
          (fun ω' ↦ belowRecoveryAux β (D k ω') (shiftMeasure ω'.1 ((k : ℝ≥0) * h))) ω ∂P =
        ∫⁻ ω in {ω' | τ ω' = (k : WithTop ℕ)},
          ENNReal.ofReal (max 0 (Y ω) / (β - (lam₁ : ℝ))) ∂P := by
    rcases eq_or_ne k 0 with rfl | hk1
    · have hempty : {ω' | τ ω' = (0 : WithTop ℕ)} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h0
        have hle := le_hittingAfter (u := D) (s := Set.Ioi 0) (n := 1) ω
        change ((1 : ℕ) : WithTop ℕ) ≤ τ ω at hle
        rw [h0] at hle; exact absurd hle (by decide)
      rw [show ((0 : ℕ) : WithTop ℕ) = 0 from rfl, hempty]
      simp
    · let a : ℝ≥0 := (k : ℝ≥0) * h
      let R_a := fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
        (ω.1.restrict (Set.Ioc 0 a), ω.2.restrict (Set.Ioc 0 a))
      let D_R (m : ℕ) (p : Measure ℝ≥0 × Measure ℝ≥0) : ℝ :=
        (∑ j ∈ Finset.range m,
          (⌊(p.1 (Set.Ioc ((j : ℝ≥0) * h) (((j + 1 : ℕ) : ℝ≥0) * h)) +
            p.2 (Set.Ioc ((j : ℝ≥0) * h) (((j + 1 : ℕ) : ℝ≥0) * h))).toNNReal⌋₊ : ℝ)) -
          β * ((m : ℝ) * (h : ℝ))
      have hDR_meas (m : ℕ) : Measurable (D_R m) :=
        (Finset.measurable_sum _ fun j _ ↦ Measurable.of_discrete.comp
          ((((Measure.measurable_coe measurableSet_Ioc).comp measurable_fst).add
            ((Measure.measurable_coe measurableSet_Ioc).comp
              measurable_snd)).ennreal_toNNReal.nat_floor)).sub measurable_const
      have hD_eq {m : ℕ} (hm : m ≤ k) (ω : Measure ℝ≥0 × Measure ℝ≥0) : D_R m (R_a ω) = D m ω := by
        dsimp only [D_R, D, X, M_sum, R_a]; rw [partialSumProcess_def]
        congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j + 1 ≤ k := by have := Finset.mem_range.mp hj; omega
        have hsub : Set.Ioc ((j : ℝ≥0) * h) (((j + 1 : ℕ) : ℝ≥0) * h) ⊆ Set.Ioc 0 a := fun x hx ↦
          ⟨lt_of_le_of_lt bot_le hx.1, hx.2.trans (mul_le_mul_of_nonneg_right
            (by exact_mod_cast hjk) h.coe_nonneg)⟩
        simp only [Measure.restrict_apply measurableSet_Ioc,
          Set.inter_eq_self_of_subset_left hsub, dyadicIncr_def, dyadicCell_def,
          FunLike.coe_add, Pi.add_apply]
      let U : Set (Measure ℝ≥0 × Measure ℝ≥0) :=
        (⋂ j ∈ Finset.Ico 1 k, {p | D_R j p ≤ 0}) ∩ {p | 0 < D_R k p}
      have hU_meas : MeasurableSet U :=
        (MeasurableSet.biInter (Finset.Ico 1 k).countable_toSet fun j _ ↦
          (hDR_meas j) measurableSet_Iic).inter ((hDR_meas k) measurableSet_Ioi)
      have hU_pre : R_a ⁻¹' U = {ω' | τ ω' = (k : WithTop ℕ)} := by
        ext ω; simp only [Set.mem_preimage, U, Set.mem_inter_iff, Set.mem_iInter,
          Finset.mem_Ico, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hpre, hpos⟩
          refine le_antisymm (hittingAfter_le_of_mem (Nat.one_le_iff_ne_zero.mpr hk1)
            (by change 0 < D k ω; rwa [← hD_eq le_rfl ω])) ?_
          by_contra! hlt
          have hmem := hittingAfter_mem_set_of_ne_top hlt.ne_top
          change 0 < D (τ ω).untopA ω at hmem
          lift τ ω to ℕ using hlt.ne_top with m hm
          change 0 < D m ω at hmem
          have h1 : 1 ≤ m := by
            have hle := le_hittingAfter (u := D) (s := Set.Ioi 0) (n := 1) ω
            change ((1 : ℕ) : WithTop ℕ) ≤ τ ω at hle
            rw [← hm] at hle
            exact Nat.cast_le.mp (show ((1 : ℕ) : WithTop ℕ) ≤ ((m : ℕ) : WithTop ℕ) from hle)
          have h2 : m < k :=
            Nat.cast_lt.mp (show ((m : ℕ) : WithTop ℕ) < ((k : ℕ) : WithTop ℕ) from hlt)
          rw [← hD_eq h2.le ω] at hmem; exact (hpre m ⟨h1, h2⟩).not_gt hmem
        · intro hτk
          have hmem := hittingAfter_mem_set_of_ne_top (u := D) (s := Set.Ioi 0) (n := 1) (ω := ω)
            (by change τ ω ≠ ⊤; rw [hτk]; exact WithTop.coe_ne_top)
          change 0 < D (τ ω).untopA ω at hmem
          have huntop : (τ ω).untopA = k := by rw [hτk]; rfl
          rw [huntop, ← hD_eq le_rfl ω] at hmem
          refine ⟨fun j ⟨hj1, hjk⟩ ↦ ?_, hmem⟩
          have hnm := notMem_of_lt_hittingAfter
            (by change (j : WithTop ℕ) < τ ω; rw [hτk]; exact_mod_cast hjk) hj1
          rw [Set.mem_Ioi, not_lt] at hnm; rwa [hD_eq hjk.le ω]
      rw [lintegral_indicator (hE_meas k), ← hU_pre]
      have haux_eq : ∀ ω, belowRecoveryAux β (D k ω) (shiftMeasure ω.1 ((k : ℝ≥0) * h)) =
          belowRecoveryAux β (D_R k (R_a ω)) (shiftMeasure ω.1 a) := fun ω ↦ by
        rw [hD_eq le_rfl ω]
      simp_rw [haux_eq]
      rw [lintegral_belowRecoveryAux_shift hβ₁ a hU_meas (hDR_meas k), hU_pre]
      refine setLIntegral_congr_fun (hE_meas k) fun ω hω ↦ ?_
      have hτk : τ ω = (k : WithTop ℕ) := hω
      have hY_eq : Y ω = D_R k (R_a ω) := by
        rw [hD_eq le_rfl ω]; dsimp [Y, stoppedValue, D]
        have huntop : (τ ω).untopA = k := by rw [hτk]; rfl
        rw [huntop]
      rw [hY_eq]
  simp_rw [hterm, ← lintegral_indicator (hE_meas _)]
  have hae_part : (fun ω ↦ ∑' k : ℕ, {ω' | τ ω' = (k : WithTop ℕ)}.indicator
      (fun ω' ↦ ENNReal.ofReal (max 0 (Y ω') / (β - (lam₁ : ℝ)))) ω) =ᵐ[P]
      fun ω ↦ ENNReal.ofReal (max 0 (Y ω) / (β - (lam₁ : ℝ))) := by
    filter_upwards [hτ_stop.ae_ne_top_of_lintegral_toENNReal_ne_top hτ_int] with ω hne
    lift τ ω to ℕ using hne with k hk
    rw [tsum_eq_single k]
    · exact Set.indicator_of_mem (show τ ω = (k : WithTop ℕ) from hk.symm) _
    · intro j hj; rw [Set.indicator_of_notMem]; intro hmem
      exact hj (WithTop.coe_eq_coe.mp (hmem.symm.trans hk.symm))
  have h_ind_meas (k : ℕ) : Measurable ({ω' | τ ω' = (k : WithTop ℕ)}.indicator
      (fun ω ↦ ENNReal.ofReal (max 0 (Y ω) / (β - (lam₁ : ℝ))))) :=
    (ENNReal.measurable_ofReal.comp ((measurable_const.max hY_meas).div_const _)).indicator
      (hE_meas k)
  rw [← lintegral_tsum fun k ↦ (h_ind_meas k).aemeasurable]
  exact lintegral_congr_ae hae_part

private theorem excursion_recovery_data {lam₁ lam₂ : ℝ≥0} {β : ℝ}
    (hβ₁ : (lam₁ : ℝ) < β) (hβ₂ : β < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    (∀ᵐ ω ∂canonicalTwoClassMeasure lam₁ lam₂, excursionBelowTime β ω.1 ω.2 < ⊤) ∧
      Integrable (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
        (excursionBelowTime β ω.1 ω.2).toReal) (canonicalTwoClassMeasure lam₁ lam₂) ∧
      ∫ ω : Measure ℝ≥0 × Measure ℝ≥0, (excursionBelowTime β ω.1 ω.2).toReal
          ∂canonicalTwoClassMeasure lam₁ lam₂ =
        (((lam₁ + lam₂ : ℝ≥0) : ℝ) - β) /
          (excursionRate (lam₁ : ℝ) (lam₂ : ℝ) β * (β - (lam₁ : ℝ))) := by
  let P := canonicalTwoClassMeasure lam₁ lam₂
  let r : ℝ≥0 := lam₁ + lam₂
  have hM₁ := isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂
  have hM₂ := isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂
  have hMsum := isPoissonRandomMeasure_add' lam₁ lam₂
  have hβ₀ : 0 < β := lam₁.coe_nonneg.trans_lt hβ₁
  have hgap₁ : 0 < β - (lam₁ : ℝ) := sub_pos.mpr hβ₁
  have hgap₂ : 0 < (r : ℝ) - β := sub_pos.mpr hβ₂
  let c : ℝ := ((r : ℝ) - β) ^ 2 / (2 * (r : ℝ))
  have hc : 0 < c := div_pos (sq_pos_of_ne_zero hgap₂.ne') (mul_pos zero_lt_two (hβ₀.trans hβ₂))
  let F : ℕ → Set (Measure ℝ≥0 × Measure ℝ≥0) := fun M ↦
    {ω | ((arrivalCount ω.1 M + arrivalCount ω.2 M : ℕ) : ℝ) ≤ β * (M : ℝ)}
  have hF_meas (M : ℕ) : MeasurableSet (F M) := measurableSet_le (Measurable.of_discrete.comp
    ((measurable_arrivalCount' M).comp measurable_fst |>.add
      ((measurable_arrivalCount' M).comp measurable_snd))) measurable_const
  let y_M (M : ℕ) (p : Measure ℝ≥0 × Measure ℝ≥0) : ℝ :=
    ((arrivalCount p.1 ((M + 2 : ℕ) : ℝ≥0) + arrivalCount p.2 ((M + 2 : ℕ) : ℝ≥0) : ℕ) : ℝ)
  let U_M (M : ℕ) (ω : Measure ℝ≥0 × Measure ℝ≥0) : ℝ≥0∞ :=
    ((M + 2 : ℕ) : ℝ≥0∞) + belowRecoveryAux β (y_M M ω) (shiftMeasure ω.1 ((M + 2 : ℕ) : ℝ≥0))
  have hUM_meas (M : ℕ) : Measurable (U_M M) :=
    measurable_const.add ((measurable_belowRecoveryAux β).comp ((Measurable.of_discrete.comp
      (((measurable_arrivalCount' (M + 2 : ℕ)).comp measurable_fst).add
        ((measurable_arrivalCount' (M + 2 : ℕ)).comp measurable_snd))).prodMk
      ((measurable_shiftMeasure' (M + 2 : ℕ)).comp measurable_fst)))
  let G_B : (Measure ℝ≥0 × Measure ℝ≥0) → ℝ≥0∞ := fun ω ↦
    U_M 0 ω + ∑' M : ℕ, (F M).indicator (U_M M) ω
  have hGB_meas : Measurable G_B :=
    (hUM_meas 0).add (Measurable.tsum fun M ↦ (hUM_meas M).indicator (hF_meas M))
  have hGB_lt : ∫⁻ ω, G_B ω ∂P < ⊤ := lintegral_recoveryDomBound_lt_top hβ₁ hβ₂
  have hUM_eq (M : ℕ) {ω : Measure ℝ≥0 × Measure ℝ≥0} (hcfg : IsSimpleDisjointConfig ω.1 ω.2) :
      U_M M ω = ((M + 2 : ℕ) : ℝ≥0∞) +
        excursionBelowTimeFrom β (y_M M ω) (shiftMeasure ω.1 ((M + 2 : ℕ) : ℝ≥0)) := by
    have _ := hcfg.1
    have hcfg_s := isSimpleDisjointConfig_shiftMeasure hcfg ((M + 2 : ℕ) : ℝ≥0)
    have _ := hcfg_s.1
    dsimp only [U_M]; rw [belowRecoveryAux_eq hcfg_s.2.2.1 hβ₀]
  have hB_le_G : ∀ᵐ ω ∂P, excursionBelowTime β ω.1 ω.2 ≤ G_B ω := by
    filter_upwards [ae_isSimpleDisjointConfig hM₁ hM₂ (indepFun_canonicalTwoClass lam₁ lam₂),
      ae_excursionAboveTime_lt_top (lam₁ := lam₁) (lam₂ := lam₂) hβ₀.le hβ₂] with ω hcfg hA_lt
    have _ := hcfg.1; have _ := hcfg.2.1
    set a : ℝ≥0 := (excursionAboveTime β ω.1 ω.2).toNNReal
    have ha_coe : (a : ℝ≥0∞) = excursionAboveTime β ω.1 ω.2 := ENNReal.coe_toNNReal hA_lt.ne
    rw [excursionBelowTime_def, ite_eq_right hA_lt.ne]
    rcases lt_or_ge (a : ℝ) 2 with ha2 | ha2
    · exact ((excursionBelowTimeFrom_shift_le_of_le hcfg hβ₀
        (NNReal.coe_le_coe.mp ha2.le : a ≤ 2)).trans_eq (hUM_eq 0 hcfg).symm).trans le_self_add
    · set M : ℕ := ⌊(a : ℝ)⌋₊ - 1
      have hfloor2 : 2 ≤ ⌊(a : ℝ)⌋₊ := Nat.le_floor ha2
      have hM1 : 1 ≤ M := by omega
      have hM_lt : (M : ℝ) < (a : ℝ) := by
        have h1 : ((M + 1 : ℕ) : ℝ) ≤ (a : ℝ) := (Nat.sub_add_cancel (by omega : 1 ≤ ⌊(a : ℝ)⌋₊)) ▸
          Nat.floor_le a.coe_nonneg
        push_cast at h1; linarith
      have ha_le_M2 : a ≤ ((M + 2 : ℕ) : ℝ≥0) := by
        rw [← NNReal.coe_le_coe]
        have hM2 : ⌊(a : ℝ)⌋₊ + 1 = M + 2 := by omega
        have hlt := (Nat.lt_floor_add_one (a : ℝ)).le
        rwa [← Nat.cast_one, ← Nat.cast_add, hM2] at hlt
      have hωF : ω ∈ F M := (coe_lt_excursionAboveTime_iff hcfg hβ₀.le (Nat.cast_pos.mpr hM1)).mp
        (ha_coe ▸ ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp hM_lt)) M
        ⟨Nat.cast_pos.mpr hM1, le_rfl⟩
      exact (((excursionBelowTimeFrom_shift_le_of_le hcfg hβ₀ ha_le_M2).trans_eq
        (hUM_eq M hcfg).symm).trans_eq (Set.indicator_of_mem hωF _).symm).trans
        ((le_tsum (fun i ↦ (F i).indicator (U_M i) ω) M).trans le_add_self)
  have hae_B_lt : ∀ᵐ ω ∂P, excursionBelowTime β ω.1 ω.2 < ⊤ :=
    (hB_le_G.and (ae_lt_top hGB_meas hGB_lt.ne)).mono fun _ ⟨hle, hG⟩ ↦ lt_of_le_of_lt hle hG
  have hGB_int : Integrable (fun ω ↦ (G_B ω).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hGB_meas.aemeasurable hGB_lt.ne
  have hB_int : Integrable (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
      (excursionBelowTime β ω.1 ω.2).toReal) P :=
    hGB_int.mono' (ENNReal.measurable_toReal.comp_aemeasurable
      (aemeasurable_excursionBelowTime lam₁ lam₂ hβ₀)).aestronglyMeasurable
      (by filter_upwards [hB_le_G, ae_lt_top hGB_meas hGB_lt.ne] with ω hle hG
          rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact ENNReal.toReal_mono hG.ne hle)
  refine ⟨hae_B_lt, hB_int, ?_⟩
  let h (n : ℕ) : ℝ≥0 := 1 / (2 : ℝ≥0) ^ n
  have hh_pos (n : ℕ) : 0 < h n := by positivity
  let M_sum : Measure ℝ≥0 × Measure ℝ≥0 → Measure ℝ≥0 := fun ω ↦ ω.1 + ω.2
  let X (n : ℕ) := dyadicIncr M_sum (h n)
  let D (n m : ℕ) (ω : Measure ℝ≥0 × Measure ℝ≥0) : ℝ :=
    partialSumProcess (X n) m ω - β * ((m : ℝ) * (h n : ℝ))
  let τ (n : ℕ) : (Measure ℝ≥0 × Measure ℝ≥0) → WithTop ℕ := hittingAfter (D n) (Set.Ioi 0) 1
  have hτ_stop (n : ℕ) := isStoppingTime_hittingAfter_dyadic hMsum.measurable (h n)
    (f := fun x m ↦ x - β * ((m : ℝ) * (h n : ℝ)))
    (fun _ ↦ measurable_id.sub measurable_const) (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi 1
  have hτ_int (n : ℕ) : ∫⁻ ω, ENat.toENNReal (τ n ω) ∂P ≠ ⊤ := by
    refine lintegral_toENNReal_ne_top_of_exp_tail (hτ_stop n).measurable'
      (mul_pos hc (NNReal.coe_pos.mpr (hh_pos n))) (K₀ := 2 ^ n) fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Nat.one_le_pow n 2 (by norm_num)).trans hk
    have hsub : {ω | (k : WithTop ℕ) < τ n ω} ≤ᵐ[P]
        {ω | ((arrivalCount ω.1 ((k : ℝ≥0) * h n) +
          arrivalCount ω.2 ((k : ℝ≥0) * h n) : ℕ) : ℝ) ≤
            β * (((k : ℝ≥0) * h n : ℝ≥0) : ℝ)} := by
      filter_upwards [ae_isSimpleDisjointConfig hM₁ hM₂ (indepFun_canonicalTwoClass lam₁ lam₂)]
        with ω hcfg hlt
      have _ := hcfg.1; have _ := hcfg.2.1; have _ := isLocallyFiniteMeasure_add' ω.1 ω.2
      have hmem := notMem_of_lt_hittingAfter (k := k) hlt hk1
      dsimp only [D, X, Set.mem_Ioi, not_lt] at hmem
      rw [partialSumProcess_dyadicIncr (M := M_sum)
          (isIntegerValued_add' hcfg.2.2.1 hcfg.2.2.2.1) (h n) k] at hmem
      dsimp only [M_sum] at hmem
      rw [← arrivalCount_sum_eq' hcfg.2.2.1 hcfg.2.2.2.1] at hmem
      simpa [NNReal.coe_mul] using hmem
    refine (measure_mono_ae hsub).trans ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal ((recovery_tail_prob hβ₁ hβ₂
      (NNReal.coe_pos.mpr (mul_pos (Nat.cast_pos.mpr hk1) (hh_pos n)))).trans_eq
      (congrArg Real.exp (by
        have hr_pos : (0 : ℝ) < (r : ℝ) := hβ₀.trans hβ₂
        dsimp only [c, r]; rw [NNReal.coe_mul, NNReal.coe_natCast]
        field_simp [hr_pos.ne'])))
  let T_n (n : ℕ) (ω : Measure ℝ≥0 × Measure ℝ≥0) : ℝ := ((τ n ω).untopA : ℝ) * (h n : ℝ)
  let Y_n (n : ℕ) (ω : Measure ℝ≥0 × Measure ℝ≥0) : ℝ :=
    stoppedValue (partialSumProcess (X n)) (τ n) ω - β * T_n n ω
  let W_enn (n : ℕ) (ω : Measure ℝ≥0 × Measure ℝ≥0) : ℝ≥0∞ :=
    ∑' k : ℕ, {ω' | τ n ω' = (k : WithTop ℕ)}.indicator
      (fun ω' ↦ belowRecoveryAux β (D n k ω') (shiftMeasure ω'.1 ((k : ℝ≥0) * h n))) ω
  let W_n (n : ℕ) (ω : Measure ℝ≥0 × Measure ℝ≥0) : ℝ := (W_enn n ω).toReal
  have hW_eq_below (n : ℕ) {ω : Measure ℝ≥0 × Measure ℝ≥0} (hcfg : IsSimpleDisjointConfig ω.1 ω.2)
      {k : ℕ} (hk : τ n ω = (k : WithTop ℕ)) :
      let t : ℝ≥0 := (k : ℝ≥0) * h n
      W_enn n ω = excursionBelowTimeFrom β (((arrivalCount ω.1 t + arrivalCount ω.2 t : ℕ) : ℝ) -
        β * (t : ℝ)) (shiftMeasure ω.1 t) := by
    intro t
    have _ := hcfg.1; have _ := hcfg.2.1; have _ := isLocallyFiniteMeasure_add' ω.1 ω.2
    have hcfg_t := isSimpleDisjointConfig_shiftMeasure hcfg t; have _ := hcfg_t.1
    dsimp only [W_enn]
    rw [tsum_eq_single k (fun j hj ↦ Set.indicator_of_notMem
          (fun (hmem : τ n ω = (j : WithTop ℕ)) ↦ hj (WithTop.coe_eq_coe.mp (hmem.symm.trans hk)))
          _),
      Set.indicator_of_mem (hk : τ n ω = (k : WithTop ℕ)),
      belowRecoveryAux_eq hcfg_t.2.2.1 hβ₀]
    dsimp only [D, X, M_sum]
    rw [partialSumProcess_dyadicIncr (M := M_sum)
        (isIntegerValued_add' hcfg.2.2.1 hcfg.2.2.2.1) (h n),
      ← arrivalCount_sum_eq' hcfg.2.2.1 hcfg.2.2.2.1]; rfl
  have hW_data (n : ℕ) :
      Integrable (W_n n) P ∧
      ∫ ω, W_n n ω ∂P = (((r : ℝ) - β) / (β - (lam₁ : ℝ))) * ∫ ω, T_n n ω ∂P := by
    have ⟨hWm, hW_split⟩ := lintegral_dyadic_W_enn_eq hβ₁ n (hτ_int n)
    have hW := integral_stoppedValue_dyadicIncr hMsum (h n) (hτ_stop n) (hτ_int n)
    have hT_int : Integrable (T_n n) P := hW.1.mul_const (h n : ℝ)
    have hY_int : Integrable (Y_n n) P := hW.2.2.1.sub (hT_int.const_mul β)
    have hY_nn : ∀ᵐ ω ∂P, 0 ≤ Y_n n ω :=
      ((hτ_stop n).ae_ne_top_of_lintegral_toENNReal_ne_top (hτ_int n)).mono fun ω hne ↦
        (hittingAfter_mem_set_of_ne_top hne : 0 < D n (τ n ω).untopA ω).le
    have hYpos_int : Integrable (fun ω ↦ max 0 (Y_n n ω) / (β - (lam₁ : ℝ))) P :=
      (hY_int.congr (hY_nn.mono fun ω h0 ↦ (max_eq_right h0).symm)).div_const _
    have hW_lt : ∫⁻ ω, W_enn n ω ∂P < ⊤ := by
      rw [hW_split, ← ofReal_integral_eq_lintegral_ofReal hYpos_int
        (ae_of_all _ fun _ ↦ div_nonneg (le_max_left _ _) hgap₁.le)]
      exact ENNReal.ofReal_lt_top
    have hW_int : Integrable (W_n n) P :=
      integrable_toReal_of_lintegral_ne_top hWm.aemeasurable hW_lt.ne
    have hW_eq_int : ∫ ω, W_n n ω ∂P = ∫ ω, (max 0 (Y_n n ω) / (β - (lam₁ : ℝ))) ∂P := by
      rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
        (integral_nonneg fun _ ↦ div_nonneg (le_max_left _ _) hgap₁.le),
        ofReal_integral_eq_lintegral_ofReal hW_int (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg),
        ofReal_integral_eq_lintegral_ofReal hYpos_int
          (ae_of_all _ fun _ ↦ div_nonneg (le_max_left _ _) hgap₁.le), ← hW_split]
      exact lintegral_congr_ae
        ((ae_lt_top hWm hW_lt.ne).mono fun ω hlt ↦ ENNReal.ofReal_toReal hlt.ne)
    have hY_int_val : ∫ ω, Y_n n ω ∂P = ((r : ℝ) - β) * ∫ ω, T_n n ω ∂P := by
      dsimp only [Y_n, T_n]
      rw [integral_sub hW.2.2.1 (hT_int.const_mul β), hW.2.2.2, integral_const_mul,
        integral_mul_const]; ring
    refine ⟨hW_int, ?_⟩
    rw [hW_eq_int, integral_div, integral_congr_ae (hY_nn.mono fun ω h0 ↦ max_eq_right h0),
      hY_int_val]; ring
  let F_A : (Measure ℝ≥0 × Measure ℝ≥0) → ℝ≥0∞ := fun ω ↦
    ∑' M : ℕ, (F M).indicator (fun _ ↦ ((M + 2 : ℕ) : ℝ≥0∞)) ω
  have hFA_meas : Measurable F_A :=
    Measurable.tsum fun M ↦ (measurable_const (a := ((M + 2 : ℕ) : ℝ≥0∞))).indicator (hF_meas M)
  let G_A : (Measure ℝ≥0 × Measure ℝ≥0) → ℝ≥0∞ := fun ω ↦ 2 + F_A ω
  have hGA_meas : Measurable G_A :=
    Measurable.add (f := fun _ ↦ (2 : ℝ≥0∞)) (g := F_A) measurable_const hFA_meas
  have hGA_lt : ∫⁻ ω, G_A ω ∂P < ⊤ := by
    rw [lintegral_add_left (f := fun _ ↦ (2 : ℝ≥0∞)) measurable_const F_A,
      lintegral_const, measure_univ, mul_one]
    exact ENNReal.add_lt_top.mpr ⟨by norm_num, lintegral_tsum_indicator_add_lt_top hF_meas hc
      (fun M hM1 ↦ recovery_tail_prob hβ₁ hβ₂ (Nat.cast_pos.mpr hM1)) 2⟩
  have hGA_int : Integrable (fun ω ↦ (G_A ω).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hGA_meas.aemeasurable hGA_lt.ne
  have hT_int (n : ℕ) : Integrable (T_n n) P :=
    (integral_stoppedValue_dyadicIncr hMsum (h n) (hτ_stop n) (hτ_int n)).1.mul_const (h n : ℝ)
  have h_dyadic_F (n : ℕ) {ω : Measure ℝ≥0 × Measure ℝ≥0} (hcfg : IsSimpleDisjointConfig ω.1 ω.2)
      (hτ_ne : τ n ω ≠ ⊤) (ht2 : 2 ≤ T_n n ω) :
      let M : ℕ := ⌊T_n n ω⌋₊ - 1
      1 ≤ M ∧ T_n n ω < ((M + 2 : ℕ) : ℝ) ∧
        ((τ n ω).untopA : ℝ≥0) * h n ≤ ((M + 2 : ℕ) : ℝ≥0) ∧ ω ∈ F M := by
    have _ := hcfg.1; have _ := hcfg.2.1; have _ := isLocallyFiniteMeasure_add' ω.1 ω.2
    have hfloor2 : 2 ≤ ⌊T_n n ω⌋₊ := Nat.le_floor ht2
    have hM_pos : 0 < ⌊T_n n ω⌋₊ - 1 := by omega
    obtain ⟨hM1, _, hT_lt, ht_le, hmul, hmem⟩ := dyadic_floor_mem (n := n) hτ_ne ht2
      (Nat.mul_pos hM_pos (Nat.pow_pos zero_lt_two))
    dsimp only [D, X, M_sum, h, Set.mem_Ioi, not_lt] at hmem
    rw [partialSumProcess_dyadicIncr (M := M_sum) (isIntegerValued_add' hcfg.2.2.1 hcfg.2.2.2.1)
        (1 / (2 : ℝ≥0) ^ n),
      hmul, ← arrivalCount_sum_eq' hcfg.2.2.1 hcfg.2.2.2.1] at hmem
    refine ⟨hM1, hT_lt, ht_le, ?_⟩
    have hmulR : (((⌊T_n n ω⌋₊ - 1) * 2 ^ n : ℕ) : ℝ) * ((1 / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) =
        ((⌊T_n n ω⌋₊ - 1 : ℕ) : ℝ) := by
      rw [← NNReal.coe_natCast, ← NNReal.coe_mul]
      exact congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hmul
    rw [hmulR, Set.mem_Ioi, not_lt, sub_nonpos] at hmem
    exact hmem
  have hT_dom (n : ℕ) : ∀ᵐ ω ∂P, ‖T_n n ω‖ ≤ (G_A ω).toReal := by
    filter_upwards [(hτ_stop n).ae_ne_top_of_lintegral_toENNReal_ne_top (hτ_int n),
      ae_isSimpleDisjointConfig hM₁ hM₂ (indepFun_canonicalTwoClass lam₁ lam₂),
      ae_lt_top hGA_meas hGA_lt.ne] with ω hτ_ne hcfg hGA_top
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (h n).coe_nonneg)]
    rcases lt_or_ge (T_n n ω) 2 with ht2 | ht2
    · exact ht2.le.trans (by simpa using ENNReal.toReal_mono hGA_top.ne (le_self_add : 2 ≤ G_A ω))
    · obtain ⟨_, hT_lt, _, hωF⟩ := h_dyadic_F n hcfg hτ_ne ht2
      set M : ℕ := ⌊T_n n ω⌋₊ - 1
      have hleR := ENNReal.toReal_mono hGA_top.ne
        (((Set.indicator_of_mem hωF (fun _ ↦ ((M + 2 : ℕ) : ℝ≥0∞))).symm.trans_le
          (le_tsum (fun i ↦ (F i).indicator (fun _ ↦ ((i + 2 : ℕ) : ℝ≥0∞)) ω) M)).trans
          le_add_self)
      simp only [ENNReal.toReal_natCast] at hleR; exact hT_lt.le.trans hleR
  have hW_dom (n : ℕ) : ∀ᵐ ω ∂P, ‖W_n n ω‖ ≤ (G_B ω).toReal := by
    filter_upwards [(hτ_stop n).ae_ne_top_of_lintegral_toENNReal_ne_top (hτ_int n),
      ae_isSimpleDisjointConfig hM₁ hM₂ (indepFun_canonicalTwoClass lam₁ lam₂),
      ae_lt_top hGB_meas hGB_lt.ne] with ω hτ_ne hcfg hGB_top
    have _ := hcfg.1; have _ := hcfg.2.1
    lift τ n ω to ℕ using hτ_ne with k hk
    have hk_untop : (τ n ω).untopA = k := by rw [← hk]; rfl
    let t : ℝ≥0 := (k : ℝ≥0) * h n
    have hle_G : W_enn n ω ≤ G_B ω := by
      rw [hW_eq_below n hcfg hk.symm]
      rcases lt_or_ge (T_n n ω) 2 with ht2 | ht2
      · have ht_le2 : t ≤ 2 := by rw [← NNReal.coe_le_coe]; simpa [T_n, hk_untop, t] using ht2.le
        exact ((excursionBelowTimeFrom_shift_le_of_le hcfg hβ₀ ht_le2).trans_eq
          (hUM_eq 0 hcfg).symm).trans le_self_add
      · obtain ⟨_, _, ht_le, hωF⟩ := h_dyadic_F n hcfg (by rw [← hk]; exact WithTop.coe_ne_top) ht2
        set M : ℕ := ⌊T_n n ω⌋₊ - 1
        have ht_le' : t ≤ ((M + 2 : ℕ) : ℝ≥0) := by simpa [t, hk_untop] using ht_le
        exact (((excursionBelowTimeFrom_shift_le_of_le hcfg hβ₀ ht_le').trans_eq
          (hUM_eq M hcfg).symm).trans_eq (Set.indicator_of_mem hωF _).symm).trans
          ((le_tsum (fun i ↦ (F i).indicator (U_M i) ω) M).trans le_add_self)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact ENNReal.toReal_mono hGB_top.ne hle_G
  have hae_lim : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ T_n n ω) atTop (𝓝 (excursionAboveTime β ω.1 ω.2).toReal) ∧
      Tendsto (fun n ↦ W_n n ω) atTop (𝓝 (excursionBelowTime β ω.1 ω.2).toReal) := by
    have hτ_all : ∀ᵐ ω ∂P, ∀ n : ℕ, τ n ω ≠ ⊤ :=
      ae_all_iff.mpr fun n ↦ (hτ_stop n).ae_ne_top_of_lintegral_toENNReal_ne_top (hτ_int n)
    filter_upwards [ae_isSimpleDisjointConfig hM₁ hM₂ (indepFun_canonicalTwoClass lam₁ lam₂),
      ae_excursionAboveTime_lt_top (lam₁ := lam₁) (lam₂ := lam₂) hβ₀.le hβ₂,
      hae_B_lt, hτ_all] with ω hcfg hA_lt hB_lt hτ_ne
    have _ := hcfg.1; have _ := hcfg.2.1; have _ := isLocallyFiniteMeasure_add' ω.1 ω.2
    set a : ℝ≥0 := (excursionAboveTime β ω.1 ω.2).toNNReal
    have ha_coe : (a : ℝ≥0∞) = excursionAboveTime β ω.1 ω.2 := ENNReal.coe_toNNReal hA_lt.ne
    have ha_real : (a : ℝ) = (excursionAboveTime β ω.1 ω.2).toReal := by
      rw [← ha_coe, ENNReal.coe_toReal]
    obtain ⟨ha_pos, hy_mem⟩ := excursionAboveTime_overshoot_mem_Ioo hcfg hβ₀ hA_lt.ne
    set y : ℝ := ((arrivalCount ω.1 a + arrivalCount ω.2 a : ℕ) : ℝ) - β * (a : ℝ)
    obtain ⟨δ₁, hδ₁, hc₁⟩ := exists_right_const_count' hcfg.2.2.1 a
    obtain ⟨δ₂, hδ₂, hc₂⟩ := exists_right_const_count' hcfg.2.2.2.1 a
    let δ : ℝ := min (min (δ₁ : ℝ) (δ₂ : ℝ)) (y / (2 * β))
    obtain ⟨N, hN⟩ := one_div_two_pow_lt (lt_min (lt_min (NNReal.coe_pos.mpr hδ₁)
      (NNReal.coe_pos.mpr hδ₂)) (div_pos hy_mem.1 (mul_pos zero_lt_two hβ₀)))
    have h_ev : ∀ n ≥ N, (a : ℝ) ≤ T_n n ω ∧ T_n n ω < (a : ℝ) + (h n : ℝ) ∧
        (excursionBelowTime β ω.1 ω.2).toReal - (h n : ℝ) ≤ W_n n ω ∧
        W_n n ω ≤ (excursionBelowTime β ω.1 ω.2).toReal := by
      intro n hn
      have hhn_lt : (h n : ℝ) < δ := hN n hn
      let k₀ : ℕ := ⌈(a : ℝ) / (h n : ℝ)⌉₊
      have hk₀_pos : 1 ≤ k₀ := Nat.one_le_ceil_iff.mpr
        (div_pos (NNReal.coe_pos.mpr ha_pos) (NNReal.coe_pos.mpr (hh_pos n)))
      have hk₀_le : (a : ℝ) ≤ (k₀ : ℝ) * (h n : ℝ) :=
        (div_le_iff₀ (NNReal.coe_pos.mpr (hh_pos n))).mp (Nat.le_ceil _)
      have hk₀_lt : (k₀ : ℝ) * (h n : ℝ) < (a : ℝ) + (h n : ℝ) := by
        have h1 : (k₀ : ℝ) < (a : ℝ) / (h n : ℝ) + 1 :=
          Nat.ceil_lt_add_one (div_nonneg a.coe_nonneg (h n).coe_nonneg)
        rwa [← lt_div_iff₀ (NNReal.coe_pos.mpr (hh_pos n)), add_div,
          div_self (NNReal.coe_pos.mpr (hh_pos n)).ne']
      let t₀ : ℝ≥0 := (k₀ : ℝ≥0) * h n
      have hIcc {d : ℝ≥0} (hd : (h n : ℝ) < (d : ℝ)) : t₀ ∈ Set.Icc a (a + d) := by
        refine ⟨by rw [← NNReal.coe_le_coe]; simpa [t₀] using hk₀_le, ?_⟩
        rw [← NNReal.coe_le_coe, NNReal.coe_add]
        change (k₀ : ℝ) * (h n : ℝ) ≤ (a : ℝ) + (d : ℝ); linarith
      have ht₀_mem1 := hIcc (hhn_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      have ht₀_mem2 := hIcc (hhn_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      have hD_pos : 0 < D n k₀ ω := by
        dsimp only [D, X, M_sum]
        rw [partialSumProcess_dyadicIncr (M := M_sum)
            (isIntegerValued_add' hcfg.2.2.1 hcfg.2.2.2.1) (h n) k₀,
          ← arrivalCount_sum_eq' hcfg.2.2.1 hcfg.2.2.2.1]
        change 0 < ((arrivalCount ω.1 t₀ + arrivalCount ω.2 t₀ : ℕ) : ℝ) - β * (t₀ : ℝ)
        rw [hc₁ t₀ ht₀_mem1, hc₂ t₀ ht₀_mem2]
        have hlt_y : (t₀ : ℝ) - (a : ℝ) < y / (2 * β) := by
          have h1 : (h n : ℝ) < y / (2 * β) := hhn_lt.trans_le (min_le_right _ _)
          change (k₀ : ℝ) * (h n : ℝ) - (a : ℝ) < y / (2 * β); linarith
        have hβ_lt : β * ((t₀ : ℝ) - (a : ℝ)) < y / 2 :=
          (mul_lt_mul_of_pos_left hlt_y hβ₀).trans_eq (by field_simp [hβ₀.ne'])
        have hy_pos : 0 < y := hy_mem.1; dsimp only [y] at hβ_lt hy_pos ⊢; linarith
      have hτ_le : τ n ω ≤ (k₀ : WithTop ℕ) := hittingAfter_le_of_mem hk₀_pos hD_pos
      lift τ n ω to ℕ using (hτ_ne n) with k hk
      have hk_untop : (τ n ω).untopA = k := by rw [← hk]; rfl
      have hk_le_k₀ : k ≤ k₀ :=
        Nat.cast_le.mp (show ((k : ℕ) : WithTop ℕ) ≤ ((k₀ : ℕ) : WithTop ℕ) from hτ_le)
      let t : ℝ≥0 := (k : ℝ≥0) * h n
      have hDk_pos : 0 < D n k ω := by
        have hmem : 0 < D n (τ n ω).untopA ω := hittingAfter_mem_set_of_ne_top (hτ_ne n)
        rwa [hk_untop] at hmem
      have ht_pos : 0 < t := by
        have h1 : 1 ≤ k := by
          have hle : ((1 : ℕ) : WithTop ℕ) ≤ τ n ω :=
            le_hittingAfter (u := D n) (s := Set.Ioi 0) (n := 1) ω
          rw [← hk] at hle
          exact Nat.cast_le.mp (show ((1 : ℕ) : WithTop ℕ) ≤ ((k : ℕ) : WithTop ℕ) from hle)
        exact mul_pos (Nat.cast_pos.mpr h1) (hh_pos n)
      have ha_le_t : a ≤ t := by
        dsimp only [D, X, M_sum] at hDk_pos
        rw [partialSumProcess_dyadicIncr (M := M_sum)
            (isIntegerValued_add' hcfg.2.2.1 hcfg.2.2.2.1) (h n) k,
          ← arrivalCount_sum_eq' hcfg.2.2.1 hcfg.2.2.2.1] at hDk_pos
        have hlt_A : excursionAboveTime β ω.1 ω.2 ≤ (t : ℝ≥0∞) := by
          refine sInf_le ⟨t, ⟨ht_pos, ?_⟩, rfl⟩
          simpa [t, NNReal.coe_mul] using hDk_pos
        rw [← ha_coe, ENNReal.coe_le_coe] at hlt_A; exact hlt_A
      have ht_le_t₀ : t ≤ t₀ :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_le_k₀) (h n).coe_nonneg
      have ht_mem1 : t ∈ Set.Icc a (a + δ₁) := ⟨ha_le_t, ht_le_t₀.trans ht₀_mem1.2⟩
      have ht_mem2 : t ∈ Set.Icc a (a + δ₂) := ⟨ha_le_t, ht_le_t₀.trans ht₀_mem2.2⟩
      let ε : ℝ≥0 := t - a
      have ht_eq : t = a + ε := (add_tsub_cancel_of_le ha_le_t).symm
      have hε_lt_h : (ε : ℝ) < (h n : ℝ) := by
        rw [NNReal.coe_sub ha_le_t]
        have : (t : ℝ) ≤ (t₀ : ℝ) := NNReal.coe_le_coe.mpr ht_le_t₀
        have : (t₀ : ℝ) = (k₀ : ℝ) * (h n : ℝ) := by simp [t₀]
        change (t : ℝ) - (a : ℝ) < (h n : ℝ); linarith
      have hβε_lt : β * (ε : ℝ) < y := by
        have h1 : (ε : ℝ) < y / (2 * β) := hε_lt_h.trans (hhn_lt.trans_le (min_le_right _ _))
        have h2 : β * (ε : ℝ) < y / 2 :=
          (mul_lt_mul_of_pos_left h1 hβ₀).trans_eq (by field_simp [hβ₀.ne'])
        linarith [hy_mem.1]
      have hW_add : W_enn n ω + (ε : ℝ≥0∞) = excursionBelowTime β ω.1 ω.2 := by
        rw [hW_eq_below n hcfg hk.symm, excursionBelowTime_def, ite_eq_right hA_lt.ne]
        have heq_y : ((arrivalCount ω.1 t + arrivalCount ω.2 t : ℕ) : ℝ) - β * (t : ℝ) =
            y - β * (ε : ℝ) := by
          rw [hc₁ t ht_mem1, hc₂ t ht_mem2, ht_eq, NNReal.coe_add]; dsimp [y]; ring
        rw [heq_y, show (k : ℝ≥0) * h n = a + ε from ht_eq]
        exact excursionBelowTimeFrom_shift_add' hcfg.2.2.1 hβ₀ hβε_lt
          (hc₁ (a + ε) (ht_eq ▸ ht_mem1))
      have hW_le : W_n n ω ≤ (excursionBelowTime β ω.1 ω.2).toReal :=
        ENNReal.toReal_mono hB_lt.ne (hW_add ▸ le_self_add)
      have hW_sub : (excursionBelowTime β ω.1 ω.2).toReal - (h n : ℝ) ≤ W_n n ω := by
        have hsub_real : W_n n ω = (excursionBelowTime β ω.1 ω.2).toReal - (ε : ℝ) := by
          dsimp [W_n]
          rw [ENNReal.eq_sub_of_add_eq ENNReal.coe_ne_top hW_add,
            ENNReal.toReal_sub_of_le (hW_add ▸ le_add_self) hB_lt.ne, ENNReal.coe_toReal]
        linarith
      refine ⟨by dsimp only [T_n]; rw [hk_untop, ← NNReal.coe_natCast, ← NNReal.coe_mul]
                 exact NNReal.coe_le_coe.mpr ha_le_t, ?_, hW_sub, hW_le⟩
      have : T_n n ω ≤ (t₀ : ℝ) := by
        dsimp only [T_n]; rw [hk_untop, ← NNReal.coe_natCast, ← NNReal.coe_mul]
        exact NNReal.coe_le_coe.mpr ht_le_t₀
      linarith [show (t₀ : ℝ) < (a : ℝ) + (h n : ℝ) from hk₀_lt]
    have h_pow : Tendsto (fun n : ℕ ↦ (h n : ℝ)) atTop (𝓝 0) := by
      have h_eq : (fun n : ℕ ↦ (h n : ℝ)) = fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n := by
        ext n; dsimp only [h]
        rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_ofNat, one_div, inv_pow]
      rw [h_eq]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (show (2 : ℝ)⁻¹ < 1 by norm_num)
    have h_sub : Tendsto (fun n : ℕ ↦ (excursionBelowTime β ω.1 ω.2).toReal - (h n : ℝ))
        atTop (𝓝 (excursionBelowTime β ω.1 ω.2).toReal) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := (excursionBelowTime β ω.1 ω.2).toReal)).sub h_pow
    exact ⟨ha_real ▸ tendsto_squeeze_dyadic_cell N fun n hn ↦ ⟨(h_ev n hn).1, (h_ev n hn).2.1⟩,
      tendsto_of_tendsto_of_tendsto_of_le_of_le' h_sub tendsto_const_nhds
        (eventually_atTop.mpr ⟨N, fun n hn ↦ (h_ev n hn).2.2.1⟩)
        (eventually_atTop.mpr ⟨N, fun n hn ↦ (h_ev n hn).2.2.2⟩)⟩
  have htend_int_T := tendsto_integral_of_dominated_convergence (fun ω ↦ (G_A ω).toReal)
    (fun n ↦ (hT_int n).aestronglyMeasurable) hGA_int hT_dom (hae_lim.mono fun _ h ↦ h.1)
  have htend_int_W := tendsto_integral_of_dominated_convergence (fun ω ↦ (G_B ω).toReal)
    (fun n ↦ (hW_data n).1.aestronglyMeasurable) hGB_int hW_dom (hae_lim.mono fun _ h ↦ h.2)
  have heq_lim : ∫ ω, (excursionBelowTime β ω.1 ω.2).toReal ∂P =
      (((r : ℝ) - β) / (β - (lam₁ : ℝ))) * ∫ ω, (excursionAboveTime β ω.1 ω.2).toReal ∂P :=
    tendsto_nhds_unique htend_int_W (by
      simp_rw [fun n ↦ (hW_data n).2]; exact tendsto_const_nhds.mul htend_int_T)
  have hκ_pos : 0 < excursionRate (lam₁ : ℝ) (lam₂ : ℝ) β :=
    excursionRate_pos lam₁.coe_nonneg hβ₁ (by simpa [NNReal.coe_add] using hβ₂)
  rw [heq_lim, integral_excursionAboveTime hβ₁ hβ₂]; dsimp only [r]
  field_simp [hκ_pos.ne', hgap₁.ne']

/-- Almost-sure finiteness of the full excursion recovery time `excursionBelowTime β` when
`lam₁ < β < lam₁ + lam₂`. -/
theorem ae_excursionBelowTime_lt_top {lam₁ lam₂ : ℝ≥0} {β : ℝ}
    (hβ₁ : (lam₁ : ℝ) < β) (hβ₂ : β < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    ∀ᵐ ω ∂canonicalTwoClassMeasure lam₁ lam₂, excursionBelowTime β ω.1 ω.2 < ⊤ :=
  (excursion_recovery_data hβ₁ hβ₂).1

/-- Integrability of `(excursionBelowTime β ·.1 ·.2).toReal` under
`canonicalTwoClassMeasure lam₁ lam₂` when `lam₁ < β < lam₁ + lam₂`. -/
theorem integrable_toReal_excursionBelowTime {lam₁ lam₂ : ℝ≥0} {β : ℝ}
    (hβ₁ : (lam₁ : ℝ) < β) (hβ₂ : β < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    Integrable (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
      (excursionBelowTime β ω.1 ω.2).toReal) (canonicalTwoClassMeasure lam₁ lam₂) :=
  (excursion_recovery_data hβ₁ hβ₂).2.1

/-- Hodge's expected below-line excursion recovery duration formula for `lam₁ < β < lam₁ + lam₂`:
`𝔼[excursionBelowTime β] = ((lam₁ + lam₂) - β) / (excursionRate lam₁ lam₂ β * (β - lam₁))`. -/
theorem integral_excursionBelowTime {lam₁ lam₂ : ℝ≥0} {β : ℝ}
    (hβ₁ : (lam₁ : ℝ) < β) (hβ₂ : β < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    ∫ ω : Measure ℝ≥0 × Measure ℝ≥0, (excursionBelowTime β ω.1 ω.2).toReal
        ∂canonicalTwoClassMeasure lam₁ lam₂ =
      (((lam₁ + lam₂ : ℝ≥0) : ℝ) - β) /
        (excursionRate (lam₁ : ℝ) (lam₂ : ℝ) β * (β - (lam₁ : ℝ))) :=
  (excursion_recovery_data hβ₁ hβ₂).2.2

/-! ### 5. Expected Online Acceptance Ratio and DLP Coincidence (Section 2.5, eqs. (438)–(442)) -/

/-- Exact ratio identity (Equation `(438)`–`(441)`): for `lam₁ < β < lam₁ + lam₂`, the ratio
`𝔼[A] / (𝔼[A] + 𝔼[B])` of expected above-line time to total expected excursion duration equals
`(β - lam₁) / lam₂`. -/
theorem excursion_above_ratio_eq {lam₁ lam₂ : ℝ≥0} {β : ℝ}
    (hβ₁ : (lam₁ : ℝ) < β) (hβ₂ : β < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    let P := canonicalTwoClassMeasure lam₁ lam₂
    let EA := ∫ ω, (excursionAboveTime β ω.1 ω.2).toReal ∂P
    let EB := ∫ ω, (excursionBelowTime β ω.1 ω.2).toReal ∂P
    EA / (EA + EB) = (β - (lam₁ : ℝ)) / (lam₂ : ℝ) := by
  intro P EA EB
  have hκ_pos : 0 < excursionRate (lam₁ : ℝ) (lam₂ : ℝ) β :=
    excursionRate_pos lam₁.coe_nonneg hβ₁ (by simpa [NNReal.coe_add] using hβ₂)
  have hgap₁ : 0 < β - (lam₁ : ℝ) := sub_pos.mpr hβ₁
  have hlam₂_pos : (0 : ℝ) < (lam₂ : ℝ) := by rw [NNReal.coe_add] at hβ₂; linarith
  have hEA : EA = 1 / excursionRate (lam₁ : ℝ) (lam₂ : ℝ) β :=
    integral_excursionAboveTime hβ₁ hβ₂
  have hEB : EB = (((lam₁ + lam₂ : ℝ≥0) : ℝ) - β) /
      (excursionRate (lam₁ : ℝ) (lam₂ : ℝ) β * (β - (lam₁ : ℝ))) :=
    integral_excursionBelowTime hβ₁ hβ₂
  rw [hEA, hEB, NNReal.coe_add]
  field_simp [hκ_pos.ne', hgap₁.ne', hlam₂_pos.ne']; ring

/-- Coincidence of the `β`-LT excursion time ratio with the deterministic linear program
`\eqref{baseDLP}` (Section 2.5): when `0 < lam₁`, `lam₁ < β < lam₁ + lam₂`, `0 < T`, and
`0 < p₂ ≤ p₁`, setting `n = β * T` yields `𝔼[A] / (𝔼[A] + 𝔼[B]) = (β - lam₁) / lam₂`, which is
precisely the optimal online acceptance proportion `z₂*` of `\eqref{baseDLP}`. -/
theorem excursion_above_ratio_eq_dlp {p₁ p₂ T : ℝ} {lam₁ lam₂ : ℝ≥0} {β : ℝ}
    (hlam₁ : 0 < lam₁) (hβ₁ : (lam₁ : ℝ) < β) (hβ₂ : β < ((lam₁ + lam₂ : ℝ≥0) : ℝ))
    (hT : 0 < T) (hp₂ : 0 < p₂) (hp : p₂ ≤ p₁) :
    let P := canonicalTwoClassMeasure lam₁ lam₂
    let EA := ∫ ω, (excursionAboveTime β ω.1 ω.2).toReal ∂P
    let EB := ∫ ω, (excursionBelowTime β ω.1 ω.2).toReal ∂P
    let z₂ := EA / (EA + EB)
    z₂ = (β - (lam₁ : ℝ)) / (lam₂ : ℝ) ∧
      dlpFeasible (lam₁ : ℝ) (lam₂ : ℝ) T (β * T) 1 z₂ ∧
      ∀ w₁ w₂, dlpFeasible (lam₁ : ℝ) (lam₂ : ℝ) T (β * T) w₁ w₂ →
        dlpObjective (lam₁ : ℝ) (lam₂ : ℝ) T p₁ p₂ w₁ w₂ ≤
          dlpObjective (lam₁ : ℝ) (lam₂ : ℝ) T p₁ p₂ 1 z₂ := by
  intro P EA EB z₂
  have hlam₂_pos : (0 : ℝ) < (lam₂ : ℝ) := by rw [NNReal.coe_add] at hβ₂; linarith
  have hratio : z₂ = (β - (lam₁ : ℝ)) / (lam₂ : ℝ) := excursion_above_ratio_eq hβ₁ hβ₂
  have hz₂_eq : z₂ = (β * T - (lam₁ : ℝ) * T) / ((lam₂ : ℝ) * T) := by
    rw [hratio]; field_simp [hT.ne', hlam₂_pos.ne']
  have hopt := dlp_optimal_on_line (NNReal.coe_pos.mpr hlam₁) hlam₂_pos hT hp₂ hp
    (mul_le_mul_of_nonneg_right hβ₁.le hT.le)
    (mul_le_mul_of_nonneg_right (by simpa [NNReal.coe_add] using hβ₂.le) hT.le)
  exact ⟨hratio, hz₂_eq ▸ hopt.1, fun w₁ w₂ hw ↦ hz₂_eq ▸ hopt.2 w₁ w₂ hw⟩

end Papers.arxiv_2403_11443
