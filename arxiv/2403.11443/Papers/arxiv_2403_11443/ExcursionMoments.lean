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

public import Papers.arxiv_2403_11443.StationaryBound

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Poisson.FactorialMoments
import TauCeti.Probability.PointProcess.Poisson.OccurrenceTime

/-!
# Excursion Overshoot Law and Expected Above-Line Crossing Duration

Time-rescaling identities, almost-sure finiteness, Markov-chain crossing coupling, exact fractional
overshoot law/density `⌈A⌉ - A`, and Hodge's expected above-line duration `𝔼[A] = 1 / κ` for
Banerjee, Erera, and Toriello (`arXiv:2403.11443v1`, Sections 2.2 and 2.5), under standard axioms.

## Main declarations

- Rescaling: `excursionRoot_eq_zero_unit`, `excursionRate_eq_mul_zero_unit`,
  `excursionAboveTime_scaleMeasure`, `excursionBelowTime_scaleMeasure`,
  `hasLaw_scalePair_canonicalTwoClass'`.
- Finiteness & overshoot law (Section 2.2.2): `ae_excursionAboveTime_lt_top`,
  `hasLaw_ceil_sub_excursionAboveTime`, `hasPDF_ceil_sub_excursionAboveTime`,
  `prob_ceil_sub_excursionAboveTime_Ioc`.
- Expected duration (Section 2.5): `integrable_toReal_excursionAboveTime`,
  `integral_excursionAboveTime_of_lt`, `integral_excursionAboveTime`.

## Source correspondence

- `_main.tex` (`arXiv:2403.11443v1`): Sections 2.2.2 (lines
  307–310) and 2.5 (lines 428–438).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2403_11443

/-! ### 1. Time-Rescaling of Excursion Root, Rate, and Crossing Durations -/

/-- Rescaling identity reducing `excursionRoot lam₁ lam₂ β` to the `β = 1` regime. -/
theorem excursionRoot_eq_zero_unit {lam₁ lam₂ β : ℝ}
    (h0 : 0 ≤ lam₁) (h1 : lam₁ < β) (h2 : β < lam₁ + lam₂) :
    excursionRoot lam₁ lam₂ β = excursionRoot 0 ((lam₁ + lam₂) / β) 1 := by
  have hr : 1 < 0 + (lam₁ + lam₂) / β := by
    rw [zero_add, one_lt_div (h0.trans_lt h1)]; exact h2
  refine excursionRoot_eq_of le_rfl zero_lt_one hr (excursionRoot_mem_Ioo h0 h1 h2) ?_
  rw [zero_add, div_one]; exact excursionRoot_spec h0 h1 h2

/-- Rescaling identity reducing `excursionRate lam₁ lam₂ β` to the `β = 1` regime. -/
theorem excursionRate_eq_mul_zero_unit {lam₁ lam₂ β : ℝ}
    (h0 : 0 ≤ lam₁) (h1 : lam₁ < β) (h2 : β < lam₁ + lam₂) :
    excursionRate lam₁ lam₂ β = β * excursionRate 0 ((lam₁ + lam₂) / β) 1 := by
  have hβ : 0 < β := h0.trans_lt h1
  rw [excursionRate_def, excursionRate_def, excursionRoot_eq_zero_unit h0 h1 h2, zero_add, one_mul]
  field_simp [hβ.ne']

private theorem sInf_image_coe_scale {P Q : ℝ≥0 → Prop} {c : ℝ≥0} (hc : 0 < c)
    (hPQ : ∀ u : ℝ≥0, P (c * u) ↔ Q u) :
    sInf ((↑) '' {v : ℝ≥0 | P v}) = (c : ℝ≥0∞) * sInf ((↑) '' {u : ℝ≥0 | Q u}) := by
  have hc_ne : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc.ne'
  apply le_antisymm
  · have hinv : (c : ℝ≥0∞)⁻¹ * sInf ((↑) '' {v : ℝ≥0 | P v}) ≤
        sInf ((↑) '' {u : ℝ≥0 | Q u}) := by
      refine le_sInf ?_; rintro _ ⟨u, hu, rfl⟩
      calc (c : ℝ≥0∞)⁻¹ * sInf ((↑) '' {v : ℝ≥0 | P v})
          ≤ (c : ℝ≥0∞)⁻¹ * ((c : ℝ≥0∞) * (u : ℝ≥0∞)) := by
            rw [← ENNReal.coe_mul]
            exact mul_le_mul_of_nonneg_left (sInf_le ⟨c * u, (hPQ u).mpr hu, rfl⟩) zero_le
        _ = (u : ℝ≥0∞) := ENNReal.inv_mul_cancel_left hc_ne ENNReal.coe_ne_top
    calc sInf ((↑) '' {v : ℝ≥0 | P v})
        = (c : ℝ≥0∞) * ((c : ℝ≥0∞)⁻¹ * sInf ((↑) '' {v : ℝ≥0 | P v})) :=
          (ENNReal.mul_inv_cancel_left hc_ne ENNReal.coe_ne_top).symm
      _ ≤ (c : ℝ≥0∞) * sInf ((↑) '' {u : ℝ≥0 | Q u}) := mul_le_mul_of_nonneg_left hinv zero_le
  · refine le_sInf ?_; rintro _ ⟨v, hv, rfl⟩
    have hcu : c * (v / c) = v := mul_div_cancel₀ v hc.ne'
    calc (c : ℝ≥0∞) * sInf ((↑) '' {t : ℝ≥0 | Q t})
        ≤ (c : ℝ≥0∞) * ((v / c : ℝ≥0) : ℝ≥0∞) :=
          mul_le_mul_of_nonneg_left (sInf_le ⟨v / c, (hPQ (v / c)).mp (hcu.symm ▸ hv), rfl⟩) zero_le
      _ = (v : ℝ≥0∞) := by rw [← ENNReal.coe_mul, hcu]

private theorem isLocallyFiniteMeasure_shift' (μ : Measure ℝ≥0) [IsLocallyFiniteMeasure μ]
    (a : ℝ≥0) : IsLocallyFiniteMeasure (shiftMeasure μ a) := by
  refine ⟨fun x ↦ ⟨Set.Iic (x + 1), Iic_mem_nhds (lt_add_one x), lt_of_le_of_lt (measure_mono
    (fun y hy ↦ (eq_or_ne y 0).elim Or.inr fun h ↦ Or.inl ⟨pos_iff_ne_zero.mpr h, hy⟩ :
      Set.Iic (x + 1) ⊆ Set.Ioc 0 (x + 1) ∪ {0})) ?_⟩⟩
  rw [measure_union (by simp) (measurableSet_singleton 0), shiftMeasure_singleton]
  simp only [↓reduceIte, add_zero, shiftMeasure_Ioc μ a 0 (x + 1), zero_add]
  exact lt_of_le_of_lt (measure_mono Set.Ioc_subset_Iic_self) measure_Iic_lt_top

private theorem isIntegerValued_shift' {μ : Measure ℝ≥0} (hint : μ.IsIntegerValued) (a : ℝ≥0) :
    (shiftMeasure μ a).IsIntegerValued := by
  rw [Measure.isIntegerValued_def]; intro A hA hfin
  rw [shiftMeasure_apply μ a hA] at hfin ⊢
  exact hint.exists_eq_natCast (measurableSet_Ioi.inter ((measurable_id.sub_const a) hA)) hfin

private theorem arrivalCount_add_shift {μ : Measure ℝ≥0} [IsLocallyFiniteMeasure μ]
    (hint : μ.IsIntegerValued) (a b : ℝ≥0) :
    arrivalCount μ (a + b) = arrivalCount μ a + arrivalCount (shiftMeasure μ a) b := by
  have hlf_s := isLocallyFiniteMeasure_shift' μ a
  have hint_s := isIntegerValued_shift' hint a
  have hsplit : Set.Ioc 0 (a + b) = Set.Ioc 0 a ∪ Set.Ioc a (a + b) :=
    (Set.Ioc_union_Ioc_eq_Ioc (bot_le : (0 : ℝ≥0) ≤ a) (le_add_of_nonneg_right b.coe_nonneg)).symm
  exact_mod_cast (by
    rw [Nat.cast_add, natCast_arrivalCount_eq hint (a + b), natCast_arrivalCount_eq hint a,
      natCast_arrivalCount_eq hint_s b, shiftMeasure_Ioc, zero_add, add_comm b a, hsplit,
      measure_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc] :
    (arrivalCount μ (a + b) : ℝ≥0∞) =
      ((arrivalCount μ a + arrivalCount (shiftMeasure μ a) b : ℕ) : ℝ≥0∞))

/-- Time-rescaling identity for `excursionAboveTime` under `scaleMeasure`. -/
theorem excursionAboveTime_scaleMeasure (μ₁ μ₂ : Measure ℝ≥0) {c : ℝ≥0} (hc : 0 < c) (β : ℝ) :
    excursionAboveTime (β / (c : ℝ)) (scaleMeasure μ₁ c) (scaleMeasure μ₂ c) =
      (c : ℝ≥0∞) * excursionAboveTime β μ₁ μ₂ := by
  have hcR : (0 : ℝ) < (c : ℝ) := hc
  rw [excursionAboveTime_def, excursionAboveTime_def]
  refine sInf_image_coe_scale hc fun u ↦ and_congr (mul_pos_iff_of_pos_left hc) ?_
  rw [arrivalCount_scaleMeasure μ₁ hc u, arrivalCount_scaleMeasure μ₂ hc u, NNReal.coe_mul,
    show β / (c : ℝ) * ((c : ℝ) * (u : ℝ)) = β * (u : ℝ) by field_simp [hcR.ne']]

private theorem arrivalCount_shift_scaleMeasure {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {c : ℝ≥0} (hc : 0 < c) (a w : ℝ≥0) :
    arrivalCount (shiftMeasure (scaleMeasure μ₁ c) (c * a)) (c * w) =
      arrivalCount (shiftMeasure μ₁ a) w := by
  have _ := hcfg.1; have hcfg_s := isSimpleDisjointConfig_scaleMeasure hcfg hc; have _ := hcfg_s.1
  have h1 := arrivalCount_add_shift hcfg_s.2.2.1 (c * a) (c * w)
  have h2 := arrivalCount_add_shift hcfg.2.2.1 a w
  rw [← mul_add, arrivalCount_scaleMeasure μ₁ hc (a + w),
    arrivalCount_scaleMeasure μ₁ hc a, h2] at h1; omega

private theorem excursionBelowTimeFrom_shift_scaleMeasure {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {c : ℝ≥0} (hc : 0 < c) (β y : ℝ) (a : ℝ≥0) :
    excursionBelowTimeFrom (β / (c : ℝ)) y (shiftMeasure (scaleMeasure μ₁ c) (c * a)) =
      (c : ℝ≥0∞) * excursionBelowTimeFrom β y (shiftMeasure μ₁ a) := by
  have hcR : (0 : ℝ) < (c : ℝ) := hc
  rw [excursionBelowTimeFrom_def, excursionBelowTimeFrom_def]
  refine sInf_image_coe_scale hc fun w ↦ ?_
  rw [arrivalCount_shift_scaleMeasure hcfg hc a w, NNReal.coe_mul,
    show β / (c : ℝ) * ((c : ℝ) * (w : ℝ)) = β * (w : ℝ) by field_simp [hcR.ne']]

/-- Time-rescaling identity for `excursionBelowTime` under `scaleMeasure` on simple disjoint
configurations. -/
theorem excursionBelowTime_scaleMeasure {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {c : ℝ≥0} (hc : 0 < c) (β : ℝ) :
    excursionBelowTime (β / (c : ℝ)) (scaleMeasure μ₁ c) (scaleMeasure μ₂ c) =
      (c : ℝ≥0∞) * excursionBelowTime β μ₁ μ₂ := by
  have hc_ne : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc.ne'
  have hcR : (0 : ℝ) < (c : ℝ) := hc
  rw [excursionBelowTime_def, excursionBelowTime_def, excursionAboveTime_scaleMeasure μ₁ μ₂ hc β]
  by_cases htop : excursionAboveTime β μ₁ μ₂ = ⊤
  · rw [htop, ENNReal.mul_top hc_ne]; simp only [ite_true]; rw [ENNReal.mul_top hc_ne]
  · have hmul_ne : (c : ℝ≥0∞) * excursionAboveTime β μ₁ μ₂ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top htop
    rw [ite_eq_right hmul_ne, ite_eq_right htop]
    set a : ℝ≥0 := (excursionAboveTime β μ₁ μ₂).toNNReal
    dsimp only
    rw [ENNReal.toNNReal_mul, ENNReal.toNNReal_coe, arrivalCount_scaleMeasure μ₁ hc a,
      arrivalCount_scaleMeasure μ₂ hc a, NNReal.coe_mul,
      show β / (c : ℝ) * ((c : ℝ) * (a : ℝ)) = β * (a : ℝ) by field_simp [hcR.ne']]
    exact excursionBelowTimeFrom_shift_scaleMeasure hcfg hc β _ a

/-- Joint law of the time-rescaled pair `(scaleMeasure ω.1 c, scaleMeasure ω.2 c)` under
`canonicalTwoClassMeasure lam₁ lam₂`. -/
theorem hasLaw_scalePair_canonicalTwoClass' (lam₁ lam₂ c : ℝ≥0) (hc : 0 < c) :
    HasLaw (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ (scaleMeasure ω.1 c, scaleMeasure ω.2 c))
      (canonicalTwoClassMeasure (lam₁ / c) (lam₂ / c))
      (canonicalTwoClassMeasure lam₁ lam₂) := by
  have h1 := isPoissonRandomMeasure_scaleMeasure hc
    (isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂)
  have h2 := isPoissonRandomMeasure_scaleMeasure hc
    (isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂)
  have hmul : Measurable (fun u : ℝ≥0 ↦ c * u) := measurable_const.mul measurable_id
  exact hasLaw_pair_canonicalTwoClass h1 h2
    ((indepFun_canonicalTwoClass lam₁ lam₂).comp (Measure.measurable_map _ hmul)
      (Measure.measurable_map _ hmul))

/-! ### 2. Pathwise Coupling of `excursionAboveTime 1` with `extRelChain 0` -/

private theorem ae_config_no_nat_atoms (lam₁ lam₂ : ℝ≥0) :
    ∀ᵐ ω ∂canonicalTwoClassMeasure lam₁ lam₂,
      IsSimpleDisjointConfig ω.1 ω.2 ∧
        ∀ k : ℕ, ω.1 {(k : ℝ≥0)} = 0 ∧ ω.2 {(k : ℝ≥0)} = 0 := by
  have hM₁ := isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂
  have hM₂ := isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂
  have hnat (r : ℝ≥0) (M : Measure ℝ≥0 × Measure ℝ≥0 → Measure ℝ≥0)
      (hM : IsPoissonRandomMeasure (canonicalTwoClassMeasure lam₁ lam₂) M
        ((r : ℝ≥0∞) • nnvolume)) :
      ∀ᵐ ω ∂canonicalTwoClassMeasure lam₁ lam₂, ∀ k : ℕ, M ω {(k : ℝ≥0)} = 0 := by
    rw [ae_all_iff]; intro k
    have hzero : ((r : ℝ≥0∞) • nnvolume) {(k : ℝ≥0)} = 0 := by
      rw [smul_apply, smul_eq_mul, nnvolume_apply, Set.image_singleton,
        Real.volume_singleton, mul_zero]
    have hlaw := hM.hasLaw (measurableSet_singleton (k : ℝ≥0))
      (by rw [hzero]; exact ENNReal.zero_lt_top)
    rw [hzero, ENNReal.toNNReal_zero, poissonMeasure_zero, Measure.map_dirac, Nat.cast_zero]
      at hlaw
    exact HasLaw.ae_eq_of_dirac hlaw
  filter_upwards [ae_isSimpleDisjointConfig hM₁ hM₂ (indepFun_canonicalTwoClass lam₁ lam₂),
    hnat lam₁ Prod.fst hM₁, hnat lam₂ Prod.snd hM₂] with ω hcfg h1 h2
  exact ⟨hcfg, fun k ↦ ⟨h1 k, h2 k⟩⟩

private theorem isLocallyFiniteMeasure_add' (μ₁ μ₂ : Measure ℝ≥0)
    [IsLocallyFiniteMeasure μ₁] [IsLocallyFiniteMeasure μ₂] :
    IsLocallyFiniteMeasure (μ₁ + μ₂) :=
  ⟨fun x ↦ ⟨Set.Iic (x + 1), Iic_mem_nhds (lt_add_one x),
    ENNReal.add_lt_top.mpr ⟨measure_Iic_lt_top, measure_Iic_lt_top⟩⟩⟩

private theorem isIntegerValued_add' {μ₁ μ₂ : Measure ℝ≥0}
    (hint₁ : μ₁.IsIntegerValued) (hint₂ : μ₂.IsIntegerValued) :
    (μ₁ + μ₂).IsIntegerValued := by
  rw [Measure.isIntegerValued_def]; intro A hA hfin
  simp only [FunLike.coe_add, Pi.add_apply] at hfin ⊢
  obtain ⟨n₁, hn₁⟩ := hint₁.exists_eq_natCast hA (lt_of_le_of_lt le_self_add hfin)
  obtain ⟨n₂, hn₂⟩ := hint₂.exists_eq_natCast hA (lt_of_le_of_lt le_add_self hfin)
  exact ⟨n₁ + n₂, by rw [hn₁, hn₂, Nat.cast_add]⟩

private theorem arrivalCount_sum_eq {μ₁ μ₂ : Measure ℝ≥0} (hcfg : IsSimpleDisjointConfig μ₁ μ₂)
    (t : ℝ≥0) : arrivalCount μ₁ t + arrivalCount μ₂ t = arrivalCount (μ₁ + μ₂) t := by
  have _ := hcfg.1; have _ := hcfg.2.1; have _ := isLocallyFiniteMeasure_add' μ₁ μ₂
  exact_mod_cast (by
    rw [Nat.cast_add, natCast_arrivalCount_eq hcfg.2.2.1 t,
      natCast_arrivalCount_eq hcfg.2.2.2.1 t,
      natCast_arrivalCount_eq (isIntegerValued_add' hcfg.2.2.1 hcfg.2.2.2.1) t]; rfl :
    ((arrivalCount μ₁ t + arrivalCount μ₂ t : ℕ) : ℝ≥0∞) = (arrivalCount (μ₁ + μ₂) t : ℝ≥0∞))

private theorem length_arrivalEvents_eq (μ₁ μ₂ : Measure ℝ≥0) (T : ℝ≥0) :
    (arrivalEvents μ₁ μ₂ T).length = arrivalCount μ₁ T + arrivalCount μ₂ T := by
  rw [arrivalEvents_def, (List.mergeSort_perm _ _).length_eq, List.length_append,
    offlineEvents_def, onlineEvents_def, List.length_map, List.length_map,
    List.length_range, List.length_range]

private theorem foldl_relStep_nonneg {i : ℤ} (hi : 0 ≤ i) (events : List (ℝ≥0 × Bool)) :
    (events.length ≤ i.toNat + 1 →
      events.foldl (fun d ev ↦ relStep d ev.2) i = i - (events.length : ℤ)) ∧
    (i.toNat + 1 ≤ events.length → events.foldl (fun d ev ↦ relStep d ev.2) i ≤ -1) := by
  induction events using List.reverseRecOn with
  | nil => simp
  | append_singleton xs ev ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton]
    refine ⟨fun hlen ↦ ?_, fun hlen ↦ ?_⟩
    · have ihxs := ih.1 (by omega)
      have hd0 : 0 ≤ xs.foldl (fun d x ↦ relStep d x.2) i := by omega
      rw [relStep_def, ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr hd0) h), ihxs]; omega
    · rcases lt_or_ge xs.length (i.toNat + 1) with hlt | hge
      · have ihxs := ih.1 (by omega)
        have hd0 : 0 ≤ xs.foldl (fun d x ↦ relStep d x.2) i := by omega
        rw [relStep_def, ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr hd0) h), ihxs]; omega
      · have ihxs := ih.2 hge; rcases ev with ⟨_, b⟩; cases b
        · rw [relStep_false_of_neg (by omega)]; exact ihxs
        · rw [relStep_true]; omega

private theorem measure_eq_zero_of_iInter_empty' {μ : Measure ℝ≥0} (hint : μ.IsIntegerValued)
    {S : ℕ → Set ℝ≥0} (hS : ∀ n, MeasurableSet (S n)) (hanti : Antitone S)
    (hfin : μ (S 0) ≠ ∞) (h0 : (⋂ n, S n) = ∅) : ∃ N, μ (S N) = 0 := by
  have htend := tendsto_measure_iInter_atTop (fun n ↦ (hS n).nullMeasurableSet) hanti ⟨0, hfin⟩
  rw [h0, measure_empty] at htend
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp htend) (1 / 2) (by norm_num)
  have hN' : μ (S N) ≤ 1 / 2 := hN N le_rfl
  obtain ⟨m, hm⟩ := hint.exists_eq_natCast (hS N) (hN'.trans_lt (by norm_num))
  have hm0 : m = 0 := by
    by_contra hnz
    exact ((hm ▸ Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hnz)).trans hN').not_gt (by norm_num)
  exact ⟨N, by rw [hm, hm0, Nat.cast_zero]⟩

private theorem exists_right_const_count {μ : Measure ℝ≥0} [IsLocallyFiniteMeasure μ]
    (hint : μ.IsIntegerValued) (u : ℝ≥0) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ t ∈ Set.Icc u (u + δ), arrivalCount μ t = arrivalCount μ u := by
  let S : ℕ → Set ℝ≥0 := fun n ↦ Set.Ioc u (u + 1 / ((n : ℝ≥0) + 1))
  have hanti : Antitone S := fun _ _ hmn ↦ Set.Ioc_subset_Ioc_right
    (add_le_add_right (one_div_le_one_div_of_le (by positivity) (by gcongr)) u)
  have hinter : (⋂ n, S n) = ∅ := by
    ext x
    simp only [S, Set.mem_iInter, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false, not_forall]
    by_cases hux : u < x
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (NNReal.coe_lt_coe.mpr hux))
      exact ⟨n, fun h ↦ by
        have : (x : ℝ) ≤ u + 1 / ((n : ℝ) + 1) := by exact_mod_cast h.2
        linarith⟩
    · exact ⟨0, fun h ↦ hux h.1⟩
  obtain ⟨N, hSN0⟩ := measure_eq_zero_of_iInter_empty' hint (fun _ ↦ measurableSet_Ioc) hanti
    (lt_of_le_of_lt (measure_mono Set.Ioc_subset_Iic_self) measure_Iic_lt_top).ne hinter
  refine ⟨1 / ((N : ℝ≥0) + 1), by positivity, fun t ht ↦ ?_⟩
  have hIoc0 : μ (Set.Ioc u t) = 0 :=
    le_antisymm ((measure_mono (Set.Ioc_subset_Ioc_right ht.2)).trans hSN0.le) bot_le
  have hsplit : Set.Ioc 0 t = Set.Ioc 0 u ∪ Set.Ioc u t :=
    (Set.Ioc_union_Ioc_eq_Ioc (bot_le : (0 : ℝ≥0) ≤ u) ht.1).symm
  exact_mod_cast (by
    rw [natCast_arrivalCount_eq hint t, natCast_arrivalCount_eq hint u, hsplit,
      measure_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc, hIoc0, add_zero] :
    (arrivalCount μ t : ℝ≥0∞) = (arrivalCount μ u : ℝ≥0∞))

private theorem exists_left_const_count {μ : Measure ℝ≥0} [IsLocallyFiniteMeasure μ]
    (hint : μ.IsIntegerValued) {u : ℝ≥0} (hu : 0 < u) (hu0 : μ {u} = 0) :
    ∃ s : ℝ≥0, s < u ∧ arrivalCount μ s = arrivalCount μ u := by
  let S : ℕ → Set ℝ≥0 := fun n ↦ Set.Ico (u - 1 / ((n : ℝ≥0) + 1)) u
  have hanti : Antitone S := fun _ _ hmn ↦ Set.Ico_subset_Ico_left
    (tsub_le_tsub_left (one_div_le_one_div_of_le (by positivity) (by gcongr)) u)
  have hinter : (⋂ n, S n) = ∅ := by
    ext x
    simp only [S, Set.mem_iInter, Set.mem_Ico, Set.mem_empty_iff_false, iff_false, not_forall]
    by_cases hxu : x < u
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (NNReal.coe_lt_coe.mpr hxu))
      refine ⟨n, fun h ↦ ?_⟩
      rcases le_total (1 / ((n : ℝ≥0) + 1)) u with hdu | hdu
      · have h1 : (u : ℝ) - 1 / ((n : ℝ) + 1) ≤ x := by
          have := NNReal.coe_le_coe.mpr h.1; rwa [NNReal.coe_sub hdu] at this
        linarith
      · have h1' : (u : ℝ) ≤ 1 / ((n : ℝ) + 1) := by exact_mod_cast hdu
        linarith [x.coe_nonneg]
    · exact ⟨0, fun h ↦ hxu h.2⟩
  obtain ⟨N, hSN0⟩ := measure_eq_zero_of_iInter_empty' hint (fun _ ↦ measurableSet_Ico) hanti
    (lt_of_le_of_lt (measure_mono (Set.Ico_subset_Icc_self.trans Set.Icc_subset_Iic_self))
      measure_Iic_lt_top).ne hinter
  let s : ℝ≥0 := u - min (1 / ((N : ℝ≥0) + 1)) (u / 2)
  have hs_lt : s < u := tsub_lt_self hu (lt_min (by positivity) (half_pos hu))
  have hIoc0 : μ (Set.Ioc s u) = 0 := by
    have hsub : Set.Ioo s u ⊆ S N := fun _ hx ↦
      ⟨(tsub_le_tsub_left (min_le_left _ _) u).trans hx.1.le, hx.2⟩
    rw [← Set.Ioo_union_right hs_lt, measure_union (by simp) (measurableSet_singleton u),
      le_antisymm ((measure_mono hsub).trans hSN0.le) bot_le, hu0, add_zero]
  have hsplit : Set.Ioc 0 u = Set.Ioc 0 s ∪ Set.Ioc s u :=
    (Set.Ioc_union_Ioc_eq_Ioc (bot_le : (0 : ℝ≥0) ≤ s) hs_lt.le).symm
  refine ⟨s, hs_lt, ?_⟩
  exact_mod_cast (by
    rw [natCast_arrivalCount_eq hint u, natCast_arrivalCount_eq hint s, hsplit,
      measure_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc, hIoc0, add_zero] :
    (arrivalCount μ u : ℝ≥0∞) = (arrivalCount μ s : ℝ≥0∞)).symm

private theorem exists_left_arrivalCount_shift_nat {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂)
    (hnoatom : ∀ k : ℕ, μ₁ {(k : ℝ≥0)} = 0 ∧ μ₂ {(k : ℝ≥0)} = 0) (m : ℕ) :
    ∃ s : ℝ≥0, s < 1 ∧
      arrivalCount (shiftMeasure μ₁ m + shiftMeasure μ₂ m) s =
        arrivalCount (shiftMeasure μ₁ m + shiftMeasure μ₂ m) 1 := by
  have hcfg_m := isSimpleDisjointConfig_shiftMeasure hcfg m
  have _ := hcfg_m.1; have _ := hcfg_m.2.1
  have _ := isLocallyFiniteMeasure_add' (shiftMeasure μ₁ m) (shiftMeasure μ₂ m)
  refine exists_left_const_count (isIntegerValued_add' hcfg_m.2.2.1 hcfg_m.2.2.2.1) zero_lt_one ?_
  simp only [FunLike.coe_add, Pi.add_apply, shiftMeasure_singleton, one_ne_zero, ↓reduceIte]
  rw [show ((1 : ℝ≥0) + (m : ℝ≥0)) = ((m + 1 : ℕ) : ℝ≥0) by push_cast; ring,
    (hnoatom (m + 1)).1, (hnoatom (m + 1)).2, add_zero]

private theorem excursionAboveTime_le_add_iff_occurrenceTime {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂)
    (hnoatom : ∀ k : ℕ, μ₁ {(k : ℝ≥0)} = 0 ∧ μ₂ {(k : ℝ≥0)} = 0)
    {m : ℕ} (hm : ((m : ℕ) : ℝ≥0∞) < excursionAboveTime 1 μ₁ μ₂)
    {i : ℕ} (hcnt : arrivalCount μ₁ m + arrivalCount μ₂ m + i = m)
    {v : ℝ≥0} (hv1 : v ≤ 1) :
    excursionAboveTime 1 μ₁ μ₂ ≤ (((m : ℝ≥0) + v : ℝ≥0) : ℝ≥0∞) ↔
      (shiftMeasure μ₁ m + shiftMeasure μ₂ m).occurrenceTime i ≤ (v : ℝ≥0∞) := by
  have _ := hcfg.1; have _ := hcfg.2.1
  have hcfg_m := isSimpleDisjointConfig_shiftMeasure hcfg m
  have _ := hcfg_m.1; have _ := hcfg_m.2.1
  let M' := shiftMeasure μ₁ m + shiftMeasure μ₂ m
  have _ := isLocallyFiniteMeasure_add' (shiftMeasure μ₁ m) (shiftMeasure μ₂ m)
  have hintM' := isIntegerValued_add' hcfg_m.2.2.1 hcfg_m.2.2.2.1
  have h0M' : M' {0} = 0 := by simp [M', hcfg_m.2.2.2.2.1, hcfg_m.2.2.2.2.2.1]
  have hocc_iff (s : ℝ≥0) : M'.occurrenceTime i ≤ (s : ℝ≥0∞) ↔ i + 1 ≤ arrivalCount M' s := by
    rw [M'.occurrenceTime_le_iff i s, ← natCast_arrivalCount_eq_Iic hintM' h0M' s]
    exact_mod_cast Iff.rfl
  have hN_split (s : ℝ≥0) :
      arrivalCount μ₁ ((m : ℝ≥0) + s) + arrivalCount μ₂ ((m : ℝ≥0) + s) =
        (arrivalCount μ₁ m + arrivalCount μ₂ m) + arrivalCount M' s := by
    rw [arrivalCount_add_shift hcfg.2.2.1 m s, arrivalCount_add_shift hcfg.2.2.2.1 m s,
      ← arrivalCount_sum_eq hcfg_m s]; omega
  rcases eq_zero_or_pos v with rfl | hv0
  · rw [add_zero, hocc_iff 0, arrivalCount_zero]; exact iff_of_false hm.not_ge (by omega)
  · rw [hocc_iff v]; constructor
    · intro hle; by_contra! hlt_i
      have hall : ∀ t ∈ Set.Ioc (0 : ℝ≥0) ((m : ℝ≥0) + v),
          ((arrivalCount μ₁ t + arrivalCount μ₂ t : ℕ) : ℝ) ≤ 1 * (t : ℝ) := by
        intro t ⟨ht0, htv⟩
        rcases le_or_gt t m with htm | hmt
        · exact (coe_lt_excursionAboveTime_iff hcfg zero_le_one (ht0.trans_le htm)).mp hm t
            ⟨ht0, htm⟩
        · let s : ℝ≥0 := t - m
          have hts : (m : ℝ≥0) + s = t := add_tsub_cancel_of_le hmt.le
          have hcnt_s : arrivalCount M' s ≤ i := (arrivalCount_mono ((add_le_add_iff_left
            (m : ℝ≥0)).mp (hts.symm ▸ htv))).trans (Nat.lt_succ_iff.mp hlt_i)
          have hNt : ((arrivalCount μ₁ t + arrivalCount μ₂ t : ℕ) : ℝ) ≤ (m : ℝ) := by
            exact_mod_cast (by rw [← hts, hN_split s]; omega :
              arrivalCount μ₁ t + arrivalCount μ₂ t ≤ m)
          have hmtR : (m : ℝ) < (t : ℝ) := NNReal.coe_lt_coe.mpr hmt
          linarith
      exact hle.not_gt ((coe_lt_excursionAboveTime_iff hcfg zero_le_one
        (add_pos_of_nonneg_of_pos (m : ℝ≥0).coe_nonneg hv0)).mpr hall)
    · intro hge_i
      have hcross (s : ℝ≥0) (hs0 : 0 < s) (hs1 : s < 1) (hsi : i + 1 ≤ arrivalCount M' s) :
          excursionAboveTime 1 μ₁ μ₂ ≤ (((m : ℝ≥0) + s : ℝ≥0) : ℝ≥0∞) := by
        refine sInf_le ⟨(m : ℝ≥0) + s, ⟨add_pos_of_nonneg_of_pos (m : ℝ≥0).coe_nonneg hs0, ?_⟩, rfl⟩
        have hNs : ((m : ℝ) + 1) ≤ ((arrivalCount μ₁ ((m : ℝ≥0) + s) +
            arrivalCount μ₂ ((m : ℝ≥0) + s) : ℕ) : ℝ) := by
          exact_mod_cast (by rw [hN_split s]; omega :
            m + 1 ≤ arrivalCount μ₁ ((m : ℝ≥0) + s) + arrivalCount μ₂ ((m : ℝ≥0) + s))
        have hs1R : (s : ℝ) < 1 := NNReal.coe_lt_coe.mpr hs1
        rw [NNReal.coe_add, NNReal.coe_natCast]; linarith
      rcases lt_or_eq_of_le hv1 with hv_lt1 | rfl
      · exact hcross v hv0 hv_lt1 hge_i
      · obtain ⟨s, hs1, hscnt⟩ := exists_left_arrivalCount_shift_nat hcfg hnoatom m
        have hs0 : 0 < s := by
          by_contra! hs_le0
          rw [le_antisymm hs_le0 bot_le, arrivalCount_zero] at hscnt
          have h10 : arrivalCount M' 1 = 0 := hscnt.symm; rw [h10] at hge_i; omega
        exact (hcross s hs0 hs1 (hscnt.symm ▸ hge_i)).trans
          (ENNReal.coe_le_coe.mpr (add_le_add_right hs1.le (m : ℝ≥0)))

private theorem survival_and_chain_invariant {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂)
    (hnoatom : ∀ k : ℕ, μ₁ {(k : ℝ≥0)} = 0 ∧ μ₂ {(k : ℝ≥0)} = 0) :
    ∀ m : ℕ,
      (((m : ℕ) : ℝ≥0∞) < excursionAboveTime 1 μ₁ μ₂ ↔
        ((m : ℕ) : WithTop ℕ) <
          hittingAfter (fun k (x : ℕ → ℤ) ↦ x k) (Set.Iic (0 : ℤ)) 1 (extRelChain 0 μ₁ μ₂)) ∧
      (((m : ℕ) : ℝ≥0∞) < excursionAboveTime 1 μ₁ μ₂ →
        0 ≤ extRelChain 0 μ₁ μ₂ m ∧
          arrivalCount μ₁ m + arrivalCount μ₂ m + (extRelChain 0 μ₁ μ₂ m).toNat = m) := by
  intro m; induction m with
  | zero =>
    exact ⟨iff_of_true (by simpa using excursionAboveTime_pos hcfg zero_le_one)
      (lt_of_lt_of_le (by decide : ((0 : ℕ) : WithTop ℕ) < ((1 : ℕ) : WithTop ℕ))
        (le_hittingAfter _)), fun _ ↦ by simp⟩
  | succ m ih =>
    rcases ih with ⟨ih_iff, ih_inv⟩
    by_cases hm : ((m : ℕ) : ℝ≥0∞) < excursionAboveTime 1 μ₁ μ₂
    · obtain ⟨hXm_nn, hcnt_m⟩ := ih_inv hm; have hmH := ih_iff.mp hm
      set i : ℕ := (extRelChain 0 μ₁ μ₂ m).toNat
      have hi_cast : (i : ℤ) = extRelChain 0 μ₁ μ₂ m := Int.toNat_of_nonneg hXm_nn
      let evs := arrivalEvents (shiftMeasure μ₁ m) (shiftMeasure μ₂ m) 1
      set L := evs.length
      have hL_eq : L = arrivalCount (shiftMeasure μ₁ m) 1 + arrivalCount (shiftMeasure μ₂ m) 1 :=
        length_arrivalEvents_eq _ _ 1
      have hcfg_m := isSimpleDisjointConfig_shiftMeasure hcfg m
      have hle_iff := excursionAboveTime_le_add_iff_occurrenceTime hcfg hnoatom hm hcnt_m
        (le_rfl : (1 : ℝ≥0) ≤ 1)
      rw [show (((m : ℝ≥0) + (1 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) = ((m + 1 : ℕ) : ℝ≥0∞) by push_cast; rfl,
        ENNReal.coe_one] at hle_iff
      have _ := hcfg_m.1; have _ := hcfg_m.2.1
      have _ := isLocallyFiniteMeasure_add' (shiftMeasure μ₁ m) (shiftMeasure μ₂ m)
      have hocc1 : (shiftMeasure μ₁ m + shiftMeasure μ₂ m).occurrenceTime i ≤ (1 : ℝ≥0∞) ↔
          i + 1 ≤ L := by
        rw [hL_eq, arrivalCount_sum_eq hcfg_m 1, ← ENNReal.coe_one,
          Measure.occurrenceTime_le_iff _ i (1 : ℝ≥0),
          ← natCast_arrivalCount_eq_Iic (isIntegerValued_add' hcfg_m.2.2.1 hcfg_m.2.2.2.1)
            (by simp [hcfg_m.2.2.2.2.1, hcfg_m.2.2.2.2.2.1]) 1]
        exact_mod_cast Iff.rfl
      rw [hocc1] at hle_iff
      rcases foldl_relStep_nonneg hXm_nn evs with ⟨hfold1, hfold2⟩
      have hX_succ : extRelChain 0 μ₁ μ₂ (m + 1) =
          evs.foldl (fun d ev ↦ relStep d ev.2) (extRelChain 0 μ₁ μ₂ m) + 1 := by
        rw [extRelChain_succ, unitRelStep_def]
      rcases le_or_gt (i + 1) L with hge_i | hlt_i
      · have hnotA : ¬ (((m + 1 : ℕ) : ℝ≥0∞) < excursionAboveTime 1 μ₁ μ₂) :=
          not_lt.mpr (hle_iff.mpr hge_i)
        have hX_le0 : extRelChain 0 μ₁ μ₂ (m + 1) ≤ 0 := by
          have := hfold2 (by simpa [i] using hge_i); omega
        exact ⟨iff_of_false hnotA (not_lt.mpr (hittingAfter_le_of_mem (by omega : 1 ≤ m + 1)
          hX_le0)), fun h ↦ absurd h hnotA⟩
      · have hltA : ((m + 1 : ℕ) : ℝ≥0∞) < excursionAboveTime 1 μ₁ μ₂ :=
          lt_of_not_ge (hle_iff.not.mpr (not_le.mpr hlt_i))
        have hX_val : extRelChain 0 μ₁ μ₂ (m + 1) = (i : ℤ) - (L : ℤ) + 1 := by
          rw [hX_succ, hfold1 (by omega), hi_cast]
        have hltH : ((m + 1 : ℕ) : WithTop ℕ) <
            hittingAfter (fun k (x : ℕ → ℤ) ↦ x k) (Set.Iic (0 : ℤ)) 1 (extRelChain 0 μ₁ μ₂) := by
          rw [← not_le, ← WithTop.coe_natCast m, hittingAfter_le_iff] at hmH
          rw [← not_le, ← WithTop.coe_natCast (m + 1), hittingAfter_le_iff]
          push Not at hmH ⊢; intro j hj
          rcases lt_or_eq_of_le hj.2 with hjm | rfl
          · exact hmH j ⟨hj.1, Nat.lt_succ_iff.mp hjm⟩
          · change ¬ (extRelChain 0 μ₁ μ₂ (m + 1) ≤ 0); omega
        refine ⟨iff_of_true hltA hltH, fun _ ↦ ⟨by omega, ?_⟩⟩
        have hN_succ : arrivalCount μ₁ (m + 1 : ℕ) + arrivalCount μ₂ (m + 1 : ℕ) =
            arrivalCount μ₁ m + arrivalCount μ₂ m + L := by
          have _ := hcfg.1; have _ := hcfg.2.1
          rw [show ((m + 1 : ℕ) : ℝ≥0) = (m : ℝ≥0) + 1 by push_cast; rfl,
            arrivalCount_add_shift hcfg.2.2.1 m 1, arrivalCount_add_shift hcfg.2.2.2.1 m 1, hL_eq]
          omega
        rw [hN_succ]; omega
    · have hnotA : ¬ (((m + 1 : ℕ) : ℝ≥0∞) < excursionAboveTime 1 μ₁ μ₂) := fun h ↦
        hm ((Nat.cast_lt.mpr (Nat.lt_succ_self m)).trans h)
      exact ⟨iff_of_false hnotA fun h ↦ (ih_iff.not.mp hm)
        (lt_trans (by exact_mod_cast Nat.lt_succ_self m) h), fun h ↦ absurd h hnotA⟩

private theorem crossing_interval_details {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂)
    (hnoatom : ∀ k : ℕ, μ₁ {(k : ℝ≥0)} = 0 ∧ μ₂ {(k : ℝ≥0)} = 0)
    {m : ℕ} (hm : ((m : ℕ) : ℝ≥0∞) < excursionAboveTime 1 μ₁ μ₂)
    (hle : excursionAboveTime 1 μ₁ μ₂ ≤ ((m + 1 : ℕ) : ℝ≥0∞)) :
    let a : ℝ≥0 := (excursionAboveTime 1 μ₁ μ₂).toNNReal
    (m : ℝ) < (a : ℝ) ∧ (a : ℝ) < ((m + 1 : ℕ) : ℝ) ∧
      ⌈(excursionAboveTime 1 μ₁ μ₂).toReal⌉₊ = m + 1 ∧
      hittingAfter (fun k (x : ℕ → ℤ) ↦ x k) (Set.Iic (0 : ℤ)) 1 (extRelChain 0 μ₁ μ₂) =
        ((m + 1 : ℕ) : WithTop ℕ) := by
  have hne_top : excursionAboveTime 1 μ₁ μ₂ ≠ ⊤ :=
    (lt_of_le_of_lt hle (ENNReal.natCast_lt_top (m + 1))).ne
  set a : ℝ≥0 := (excursionAboveTime 1 μ₁ μ₂).toNNReal
  have ha_coe : (a : ℝ≥0∞) = excursionAboveTime 1 μ₁ μ₂ := ENNReal.coe_toNNReal hne_top
  have hm_lt_a : (m : ℝ≥0) < a := ENNReal.coe_lt_coe.mp (by simpa [ha_coe] using hm)
  have ha_le_m1 : a ≤ ((m + 1 : ℕ) : ℝ≥0) := ENNReal.coe_le_coe.mp (by simpa [ha_coe] using hle)
  obtain ⟨_, hcnt_m⟩ := (survival_and_chain_invariant hcfg hnoatom m).2 hm
  set i := (extRelChain 0 μ₁ μ₂ m).toNat
  have ha_ne_m1 : a ≠ ((m + 1 : ℕ) : ℝ≥0) := by
    intro heq; rw [heq] at ha_coe
    have hle_occ := (excursionAboveTime_le_add_iff_occurrenceTime hcfg hnoatom hm hcnt_m
      (le_rfl : (1 : ℝ≥0) ≤ 1)).mp (by simp [← ha_coe])
    have hcfg_m := isSimpleDisjointConfig_shiftMeasure hcfg m
    have _ := hcfg_m.1; have _ := hcfg_m.2.1; have _ := isLocallyFiniteMeasure_add'
      (shiftMeasure μ₁ m) (shiftMeasure μ₂ m)
    have hintM' := isIntegerValued_add' hcfg_m.2.2.1 hcfg_m.2.2.2.1
    have h0M' : (shiftMeasure μ₁ m + shiftMeasure μ₂ m) {0} = 0 := by
      simp [hcfg_m.2.2.2.2.1, hcfg_m.2.2.2.2.2.1]
    obtain ⟨s, hs1, hscnt⟩ := exists_left_arrivalCount_shift_nat hcfg hnoatom m
    have hs_occ : (shiftMeasure μ₁ m + shiftMeasure μ₂ m).occurrenceTime i ≤ (s : ℝ≥0∞) := by
      rwa [Measure.occurrenceTime_le_iff _ i s, ← natCast_arrivalCount_eq_Iic hintM' h0M' s, hscnt,
        natCast_arrivalCount_eq_Iic hintM' h0M' 1, ← Measure.occurrenceTime_le_iff _ i 1]
    have hle_s := (excursionAboveTime_le_add_iff_occurrenceTime hcfg hnoatom hm hcnt_m hs1.le).mpr
      hs_occ
    rw [← ha_coe] at hle_s
    exact ((add_lt_add_right hs1 (m : ℝ≥0)).trans_eq (by push_cast; rfl)).not_ge
      (ENNReal.coe_le_coe.mp hle_s)
  have hmR : (m : ℝ) < (a : ℝ) := NNReal.coe_lt_coe.mpr hm_lt_a
  have hm1R : (a : ℝ) < ((m + 1 : ℕ) : ℝ) :=
    NNReal.coe_lt_coe.mpr (lt_of_le_of_ne ha_le_m1 ha_ne_m1)
  have hceil : ⌈(excursionAboveTime 1 μ₁ μ₂).toReal⌉₊ = m + 1 := by
    rw [show (excursionAboveTime 1 μ₁ μ₂).toReal = (a : ℝ) by rw [← ha_coe, ENNReal.coe_toReal]]
    exact le_antisymm (Nat.ceil_le.mpr hm1R.le) (Nat.lt_ceil.mpr hmR)
  have hmH := (survival_and_chain_invariant hcfg hnoatom m).1.mp hm
  have hle' := not_lt.mp ((survival_and_chain_invariant hcfg hnoatom (m + 1)).1.not.mp
    (not_lt.mpr hle))
  refine ⟨hmR, hm1R, hceil, ?_⟩
  cases h : hittingAfter (fun k (x : ℕ → ℤ) ↦ x k) (Set.Iic (0 : ℤ)) 1 (extRelChain 0 μ₁ μ₂) with
  | top => rw [h] at hle'; exact absurd hle' (not_le.mpr (WithTop.coe_lt_top (m + 1)))
  | coe k =>
    rw [h, ENat.some_eq_natCast] at hmH hle'
    have hk1 : m < k := Nat.cast_lt.mp hmH; have hk2 : k ≤ m + 1 := Nat.cast_le.mp hle'
    rw [show k = m + 1 by omega, ENat.some_eq_natCast]

private theorem crossing_interval_of_lt_top {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂)
    (hnoatom : ∀ k : ℕ, μ₁ {(k : ℝ≥0)} = 0 ∧ μ₂ {(k : ℝ≥0)} = 0)
    (hlt : excursionAboveTime 1 μ₁ μ₂ < ⊤) :
    let A := excursionAboveTime 1 μ₁ μ₂; let m := ⌈A.toReal⌉₊ - 1
    1 ≤ ⌈A.toReal⌉₊ ∧ ((m : ℕ) : ℝ≥0∞) < A ∧ A ≤ ((m + 1 : ℕ) : ℝ≥0∞) ∧
      ((⌈A.toReal⌉₊ : ℝ) - A.toReal) ∈ Set.Ioo (0 : ℝ) 1 ∧
      ((⌈A.toReal⌉₊ : ℕ) : ℝ≥0∞) =
        ENat.toENNReal (hittingAfter (fun k (x : ℕ → ℤ) ↦ x k) (Set.Iic (0 : ℤ)) 1
          (extRelChain 0 μ₁ μ₂)) := by
  have hreal_pos : 0 < (excursionAboveTime 1 μ₁ μ₂).toReal :=
    ENNReal.toReal_pos (excursionAboveTime_pos hcfg zero_le_one).ne' hlt.ne
  have hceil_pos : 1 ≤ ⌈(excursionAboveTime 1 μ₁ μ₂).toReal⌉₊ :=
    Nat.one_le_ceil_iff.mpr hreal_pos
  set m : ℕ := ⌈(excursionAboveTime 1 μ₁ μ₂).toReal⌉₊ - 1
  have hm_ltR : (m : ℝ) < (excursionAboveTime 1 μ₁ μ₂).toReal := by
    by_contra! hle
    exact (Nat.ceil_le.mpr hle).not_gt (by omega : m < ⌈(excursionAboveTime 1 μ₁ μ₂).toReal⌉₊)
  have hm_lt : ((m : ℕ) : ℝ≥0∞) < excursionAboveTime 1 μ₁ μ₂ := by
    rw [← ENNReal.ofReal_toReal hlt.ne, ← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_lt_ofReal_iff hreal_pos).mpr hm_ltR
  have hle_m1 : excursionAboveTime 1 μ₁ μ₂ ≤ ((m + 1 : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hlt.ne, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal ((Nat.sub_add_cancel hceil_pos).symm ▸ Nat.le_ceil _)
  obtain ⟨hmR, hm1R, hceil, hhit⟩ := crossing_interval_details hcfg hnoatom hm_lt hle_m1
  have ha_toReal : ((excursionAboveTime 1 μ₁ μ₂).toNNReal : ℝ) =
      (excursionAboveTime 1 μ₁ μ₂).toReal := by
    simpa [ENNReal.coe_toReal] using congrArg ENNReal.toReal (ENNReal.coe_toNNReal hlt.ne)
  rw [ha_toReal] at hmR hm1R
  refine ⟨hceil_pos, hm_lt, hle_m1, ?_, ?_⟩
  · rw [hceil]; exact ⟨sub_pos.mpr (by simpa [Nat.cast_add, Nat.cast_one] using hm1R),
      sub_lt_iff_lt_add.mpr (by push_cast; linarith)⟩
  · rw [hceil, hhit]; norm_cast

/-! ### 3. Almost-Sure Finiteness and Time-Rescaling Reduction -/

private theorem ae_hittingAfter_Iic_zero_ne_top' {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlt₁ : (lam₁ : ℝ) < 1)
    (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac (0 : ℤ)) (relChainKernel lam₁ lam₂),
      hittingAfter (fun k ω ↦ ω k) (Set.Iic (0 : ℤ)) 1 ω ≠ ⊤ :=
  Kernel.ae_hittingAfter_one_ne_top_of_meanSetReturnTime_ne_top (relChainKernel lam₁ lam₂)
    measurableSet_Iic
    (relChainKernel_meanSetReturnTime_Iic_zero hlam₁ hlam₂ hlt₁ hgt ▸ ENNReal.ofReal_ne_top)

private theorem measurable_add_measure' :
    Measurable (fun p : Measure ℝ≥0 × Measure ℝ≥0 ↦ p.1 + p.2) :=
  Measure.measurable_measure.mpr fun _ hA ↦
    ((Measure.measurable_coe hA).comp measurable_fst).add
      ((Measure.measurable_coe hA).comp measurable_snd)

private theorem isPoissonRandomMeasure_add_canonicalTwoClass' (lam₁ lam₂ : ℝ≥0) :
    IsPoissonRandomMeasure (canonicalTwoClassMeasure lam₁ lam₂)
      (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ ω.1 + ω.2)
      (((lam₁ + lam₂ : ℝ≥0) : ℝ≥0∞) • nnvolume) := by
  let P := canonicalTwoClassMeasure lam₁ lam₂
  have hM₁ := isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂
  have hM₂ := isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂
  have hindFin : iIndepFun (fun b : Fin 2 ↦ ![Prod.fst, Prod.snd] b) P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S s hs
    have h12 := indepFun_iff_measure_inter_preimage_eq_mul.mp (indepFun_canonicalTwoClass lam₁ lam₂)
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · have hS : S = Finset.univ := by ext i; fin_cases i <;> simp [h0, h1]
      subst hS; simp only [Finset.mem_univ, iInter_true, Fin.prod_univ_two]
      rw [show (⋂ i : Fin 2, ![Prod.fst, Prod.snd] i ⁻¹' s i) =
        Prod.fst ⁻¹' s 0 ∩ Prod.snd ⁻¹' s 1 by ext ⟨x, y⟩; simp [Fin.forall_fin_two]]
      exact h12 (s 0) (s 1) (hs 0 (Finset.mem_univ 0)) (hs 1 (Finset.mem_univ 1))
    · simp [(by ext i; fin_cases i <;> simp [h0, h1] : S = {0})]
    · simp [(by ext i; fin_cases i <;> simp [h0, h1] : S = {1})]
    · simp [(by ext i; fin_cases i <;> simp [h0, h1] : S = ∅)]
  have hs := isPoissonRandomMeasure_finsetSum (s := (Finset.univ : Finset (Fin 2)))
    (N := fun b : Fin 2 ↦ ![Prod.fst, Prod.snd] b)
    (Λ := fun b : Fin 2 ↦ ((![lam₁, lam₂] b : ℝ≥0) : ℝ≥0∞) • nnvolume)
    (fun b _ ↦ by fin_cases b <;> simpa using ‹_›) (hindFin.precomp Subtype.val_injective)
  simpa [Fin.sum_univ_two, add_smul, ENNReal.coe_add] using hs

private theorem map_excursionAboveTime_eq_of_add_eq {lam₁ lam₂ μ₁ μ₂ : ℝ≥0}
    (hsum : lam₁ + lam₂ = μ₁ + μ₂) (β : ℝ) (hβ : 0 ≤ β) :
    (canonicalTwoClassMeasure lam₁ lam₂).map (fun ω ↦ excursionAboveTime β ω.1 ω.2) =
      (canonicalTwoClassMeasure μ₁ μ₂).map (fun ω ↦ excursionAboveTime β ω.1 ω.2) := by
  let f : Measure ℝ≥0 → ℝ≥0∞ := fun M ↦
    ⨅ q : {q : ℚ // 0 < q},
      if β * (q.1 : ℝ) < (arrivalCount M (Real.toNNReal (q.1 : ℝ)) : ℝ)
      then (Real.toNNReal (q.1 : ℝ) : ℝ≥0∞) else ⊤
  have hf_meas : Measurable f := by
    refine Measurable.iInf fun q ↦ ?_
    have hm : Measurable (fun M : Measure ℝ≥0 ↦
        (arrivalCount M (Real.toNNReal (q.1 : ℝ)) : ℝ)) := by
      rw [show (fun M : Measure ℝ≥0 ↦ (arrivalCount M (Real.toNNReal (q.1 : ℝ)) : ℝ)) =
        fun M ↦ (⌊(M (Set.Ioc 0 (Real.toNNReal (q.1 : ℝ)))).toNNReal⌋₊ : ℝ) by
          ext M; rw [arrivalCount_def]]
      exact Measurable.of_discrete.comp
        ((Measure.measurable_coe measurableSet_Ioc).ennreal_toNNReal.nat_floor)
    exact Measurable.ite (measurableSet_lt measurable_const hm) measurable_const measurable_const
  have hae_eq (a b : ℝ≥0) :
      (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ excursionAboveTime β ω.1 ω.2) =ᵐ[
        canonicalTwoClassMeasure a b] fun ω ↦ f (ω.1 + ω.2) := by
    filter_upwards [ae_isSimpleDisjointConfig (isPoissonRandomMeasure_fst_canonicalTwoClass a b)
      (isPoissonRandomMeasure_snd_canonicalTwoClass a b) (indepFun_canonicalTwoClass a b)] with ω hc
    apply le_antisymm
    · refine le_iInf fun q ↦ ?_; split_ifs with hq
      · refine sInf_le ⟨Real.toNNReal (q.1 : ℝ), ⟨Real.toNNReal_pos.mpr (Rat.cast_pos.mpr q.2), ?_⟩,
          rfl⟩
        rw [Real.coe_toNNReal _ (Rat.cast_nonneg.mpr q.2.le), arrivalCount_sum_eq hc]; exact hq
      · exact le_top
    · refine le_sInf ?_; rintro _ ⟨u, ⟨_, hu_lt⟩, rfl⟩
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have _ := hc.1; have _ := hc.2.1; have _ := isLocallyFiniteMeasure_add' ω.1 ω.2
      obtain ⟨δ, hδ_pos, hconst⟩ :=
        exists_right_const_count (isIntegerValued_add' hc.2.2.1 hc.2.2.2.1) u
      let gap : ℝ := ((arrivalCount ω.1 u + arrivalCount ω.2 u : ℕ) : ℝ) - β * (u : ℝ)
      have hgap : 0 < gap := sub_pos.mpr hu_lt
      let bound : ℝ := min ((u : ℝ) + min (δ : ℝ) (ε : ℝ)) ((u : ℝ) + gap / (2 * (β + 1)))
      obtain ⟨q, huq, hqb⟩ := exists_rat_btwn (lt_min
        (by linarith [lt_min (NNReal.coe_pos.mpr hδ_pos) (NNReal.coe_pos.mpr hε)])
        (by linarith [show 0 < gap / (2 * (β + 1)) by positivity]) : (u : ℝ) < bound)
      have hq_pos : (0 : ℚ) < q := by exact_mod_cast (lt_of_le_of_lt u.coe_nonneg huq)
      let qnn : ℝ≥0 := Real.toNNReal (q : ℝ)
      have hq_le_δ : qnn ≤ u + δ := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity), NNReal.coe_add]
        linarith [hqb.trans_le (min_le_left _ _), min_le_left (δ : ℝ) (ε : ℝ)]
      have hq_cond : β * (q : ℝ) < (arrivalCount (ω.1 + ω.2) qnn : ℝ) := by
        rw [hconst qnn ⟨(Real.le_toNNReal_iff_coe_le (by positivity)).mpr huq.le, hq_le_δ⟩,
          ← arrivalCount_sum_eq hc u]
        have hβ_mul : β * (q : ℝ) ≤ β * ((u : ℝ) + gap / (2 * (β + 1))) :=
          mul_le_mul_of_nonneg_left (hqb.trans_le (min_le_right _ _)).le hβ
        have hβ_div : β * (gap / (2 * (β + 1))) ≤ gap / 2 :=
          (show β * (gap / (2 * (β + 1))) = (β / (β + 1)) * (gap / 2) by field_simp) ▸
            (mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr (by linarith))
              (by positivity)).trans_eq (one_mul _)
        linarith
      refine ((iInf_le _ ⟨q, hq_pos⟩).trans (by rw [ite_eq_left hq_cond])).trans ?_
      rw [← ENNReal.coe_add, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
        Real.coe_toNNReal _ (by positivity), NNReal.coe_add]
      linarith [hqb.trans_le (min_le_left _ _), min_le_right (δ : ℝ) (ε : ℝ)]
  have hcomp (ν : Measure (Measure ℝ≥0 × Measure ℝ≥0)) :
      ν.map (fun ω ↦ f (ω.1 + ω.2)) = (ν.map (fun ω ↦ ω.1 + ω.2)).map f :=
    (Measure.map_map hf_meas measurable_add_measure').symm
  rw [Measure.map_congr (hae_eq lam₁ lam₂), Measure.map_congr (hae_eq μ₁ μ₂),
    hcomp (canonicalTwoClassMeasure lam₁ lam₂), hcomp (canonicalTwoClassMeasure μ₁ μ₂)]
  congr 1
  have h1 := isPoissonRandomMeasure_add_canonicalTwoClass' lam₁ lam₂; rw [hsum] at h1
  exact (h1.identDistrib (isPoissonRandomMeasure_add_canonicalTwoClass' μ₁ μ₂)).map_eq

private theorem measurable_hittingAfter_Iic_zero :
    Measurable (fun x : ℕ → ℤ ↦
      hittingAfter (fun k (y : ℕ → ℤ) ↦ y k) (Set.Iic (0 : ℤ)) 1 x) := by
  refine measurable_to_countable' fun w ↦ ?_
  have hle (m : ℕ) : MeasurableSet
      {x : ℕ → ℤ | hittingAfter (fun k y ↦ y k) (Set.Iic (0 : ℤ)) 1 x ≤ (m : WithTop ℕ)} := by
    have heq : {x : ℕ → ℤ | hittingAfter (fun k y ↦ y k) (Set.Iic (0 : ℤ)) 1 x ≤
        (m : WithTop ℕ)} = ⋃ j ∈ Finset.Icc 1 m, {x : ℕ → ℤ | x j ≤ 0} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc]
      rw [← WithTop.coe_natCast m, hittingAfter_le_iff]; simp [Set.mem_Icc]
    rw [heq]; exact MeasurableSet.biUnion (Finset.Icc 1 m).countable_toSet fun j _ ↦
      (measurable_pi_apply j) measurableSet_Iic
  cases w with
  | top =>
    have heq : (fun x : ℕ → ℤ ↦ hittingAfter (fun k y ↦ y k) (Set.Iic (0 : ℤ)) 1 x) ⁻¹' {⊤} =
        ⋂ m : ℕ, {x : ℕ → ℤ | hittingAfter (fun k y ↦ y k) (Set.Iic (0 : ℤ)) 1 x ≤
          (m : WithTop ℕ)}ᶜ := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_compl_iff,
        Set.mem_ofPred_eq, not_le, WithTop.eq_top_iff_forall_gt]
      exact forall_congr' fun _ ↦ Iff.rfl
    rw [heq]; exact MeasurableSet.iInter fun m ↦ (hle m).compl
  | coe k =>
    rw [ENat.some_eq_natCast]
    have heq : (fun x : ℕ → ℤ ↦ hittingAfter (fun k y ↦ y k) (Set.Iic (0 : ℤ)) 1 x) ⁻¹'
          {(k : WithTop ℕ)} =
        {x : ℕ → ℤ | hittingAfter (fun k y ↦ y k) (Set.Iic (0 : ℤ)) 1 x ≤ (k : WithTop ℕ)} \
          ⋃ j ∈ Finset.range k, {x : ℕ → ℤ |
            hittingAfter (fun k y ↦ y k) (Set.Iic (0 : ℤ)) 1 x ≤ (j : WithTop ℕ)} := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
        Set.mem_iUnion, Finset.mem_range, exists_prop, not_exists, not_and, not_le]
      refine ⟨fun h ↦ ⟨h.le, fun j hj ↦ by rw [h]; exact_mod_cast hj⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
      cases hw : hittingAfter (fun k (y : ℕ → ℤ) ↦ y k) (Set.Iic (0 : ℤ)) 1 x with
      | top => rw [hw] at h1; exact absurd h1 (not_le.mpr (WithTop.coe_lt_top _))
      | coe j =>
        rw [hw, ENat.some_eq_natCast] at h1 h2
        have hj1 : j ≤ k := by exact_mod_cast h1
        have hj2 : k ≤ j := not_lt.mp fun hjk ↦ lt_irrefl _ (h2 j hjk)
        exact congrArg Nat.cast (by omega : j = k)
    rw [heq]; exact (hle k).diff (MeasurableSet.biUnion (Finset.range k).countable_toSet
      fun j _ ↦ hle j)

private theorem ae_excursionAboveTime_lt_top_unit_pos {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlt₁ : (lam₁ : ℝ) < 1)
    (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    ∀ᵐ ω ∂canonicalTwoClassMeasure lam₁ lam₂, excursionAboveTime 1 ω.1 ω.2 < ⊤ := by
  have hchain := hasLaw_extRelChain lam₁ lam₂ 0
  have hae_hit : ∀ᵐ ω ∂canonicalTwoClassMeasure lam₁ lam₂,
      hittingAfter (fun k x ↦ x k) (Set.Iic (0 : ℤ)) 1 (extRelChain 0 ω.1 ω.2) ≠ ⊤ := by
    rw [ae_iff]
    have h0 := ae_iff.mp (ae_hittingAfter_Iic_zero_ne_top' hlam₁ hlam₂ hlt₁ hgt)
    simp only [Classical.not_not] at h0 ⊢
    exact (hchain.measure_eq
      (measurable_hittingAfter_Iic_zero (measurableSet_singleton ⊤))).trans h0
  filter_upwards [ae_config_no_nat_atoms lam₁ lam₂, hae_hit] with ω ⟨hcfg, hnoatom⟩ hne
  by_contra hge
  have htop : excursionAboveTime 1 ω.1 ω.2 = ⊤ := top_unique (not_lt.mp hge)
  apply hne; rw [WithTop.eq_top_iff_forall_gt]; intro m
  exact (survival_and_chain_invariant hcfg hnoatom m).1.mp (htop ▸ ENNReal.natCast_lt_top m)

private theorem map_mul_excursionAboveTime_reduce {lam₁ lam₂ : ℝ≥0} {β : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    ∃ μ₁ μ₂ : ℝ≥0, 0 < μ₁ ∧ 0 < μ₂ ∧ (μ₁ : ℝ) < 1 ∧ 1 < ((μ₁ + μ₂ : ℝ≥0) : ℝ) ∧
      ((μ₁ + μ₂ : ℝ≥0) : ℝ) = ((lam₁ + lam₂ : ℝ≥0) : ℝ) / β ∧
      (canonicalTwoClassMeasure lam₁ lam₂).map
          (fun ω ↦ ENNReal.ofReal β * excursionAboveTime β ω.1 ω.2) =
        (canonicalTwoClassMeasure μ₁ μ₂).map (fun ω ↦ excursionAboveTime 1 ω.1 ω.2) := by
  let c : ℝ≥0 := ⟨β, hβ₀.le⟩; have hc : 0 < c := NNReal.coe_pos.mp hβ₀
  have hc_coe : (c : ℝ) = β := rfl
  let r' : ℝ≥0 := (lam₁ + lam₂) / c
  have hr'_gt1 : 1 < (r' : ℝ) := (NNReal.coe_div _ _).symm ▸ (one_lt_div hβ₀).mpr hβ₂
  let μ₁ : ℝ≥0 := 1 / 2; let μ₂ : ℝ≥0 := r' - 1 / 2
  have hle_half : (1 / 2 : ℝ≥0) ≤ r' := by rw [← NNReal.coe_le_coe]; push_cast; linarith
  have hμ_sum : lam₁ / c + lam₂ / c = μ₁ + μ₂ := by
    apply NNReal.coe_injective; rw [NNReal.coe_add, NNReal.coe_add, NNReal.coe_sub hle_half]
    dsimp [μ₁, μ₂, r']; ring
  have hμ₂_pos : 0 < μ₂ := by rw [← NNReal.coe_pos, NNReal.coe_sub hle_half]; push_cast; linarith
  have hsumR : ((μ₁ + μ₂ : ℝ≥0) : ℝ) = ((lam₁ + lam₂ : ℝ≥0) : ℝ) / β := by
    rw [← hμ_sum]; push_cast; rw [hc_coe]; ring
  have heq_mul : (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
        ENNReal.ofReal β * excursionAboveTime β ω.1 ω.2) =
      fun ω ↦ excursionAboveTime 1 (scaleMeasure ω.1 c) (scaleMeasure ω.2 c) := by
    ext ω; rw [← hc_coe, ENNReal.ofReal_coe_nnreal, hc_coe,
      ← excursionAboveTime_scaleMeasure ω.1 ω.2 hc β, hc_coe, div_self hβ₀.ne']
  refine ⟨μ₁, μ₂, by norm_num, hμ₂_pos, by norm_num [μ₁], hsumR ▸ hr'_gt1, hsumR, ?_⟩
  rw [heq_mul, ← map_excursionAboveTime_eq_of_add_eq hμ_sum 1 zero_le_one]
  exact ((HasLaw.comp ⟨aemeasurable_excursionAboveTime (lam₁ / c) (lam₂ / c) zero_le_one, rfl⟩
    (hasLaw_scalePair_canonicalTwoClass' lam₁ lam₂ c hc)).map_eq)

/-- When `β < lam₁ + lam₂` (`0 ≤ β`), the duration `excursionAboveTime β` spent above the
`β`-line is almost surely finite under `canonicalTwoClassMeasure lam₁ lam₂`. -/
theorem ae_excursionAboveTime_lt_top {lam₁ lam₂ : ℝ≥0} {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₂ : β < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    ∀ᵐ ω ∂canonicalTwoClassMeasure lam₁ lam₂, excursionAboveTime β ω.1 ω.2 < ⊤ := by
  rcases eq_or_lt_of_le hβ₀ with rfl | hβ_pos
  · have hae_occ := (isPoissonRandomMeasure_add_canonicalTwoClass' lam₁ lam₂)
      |>.ae_forall_occurrenceTime_pos_lt_top (NNReal.coe_pos.mp hβ₂)
    filter_upwards [ae_isSimpleDisjointConfig
      (isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂)
      (isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂)
      (indepFun_canonicalTwoClass lam₁ lam₂), hae_occ] with ω hcfg hocc
    have _ := hcfg.1; have _ := hcfg.2.1; have _ := isLocallyFiniteMeasure_add' ω.1 ω.2
    let u₀ : ℝ≥0 := ((ω.1 + ω.2).occurrenceTime 0).toNNReal
    have hu₀_coe : (u₀ : ℝ≥0∞) = (ω.1 + ω.2).occurrenceTime 0 := ENNReal.coe_toNNReal (hocc 0).2.ne
    have hcnt_pos : 1 ≤ arrivalCount ω.1 u₀ + arrivalCount ω.2 u₀ := by
      rw [arrivalCount_sum_eq hcfg u₀]
      exact_mod_cast (by
        rw [natCast_arrivalCount_eq_Iic (isIntegerValued_add' hcfg.2.2.1 hcfg.2.2.2.1)
          (by simp [hcfg.2.2.2.2.1, hcfg.2.2.2.2.2.1]) u₀,
          ← (ω.1 + ω.2).occurrenceTime_le_iff 0 u₀, hu₀_coe] :
        ((0 : ℕ) : ℝ≥0∞) + 1 ≤ (arrivalCount (ω.1 + ω.2) u₀ : ℝ≥0∞))
    exact lt_of_le_of_lt (sInf_le ⟨u₀, ⟨ENNReal.coe_pos.mp (hu₀_coe ▸ (hocc 0).1), by
      rw [zero_mul]; exact_mod_cast hcnt_pos⟩, rfl⟩) ENNReal.coe_lt_top
  · obtain ⟨μ₁, μ₂, hμ₁, hμ₂, hlt₁, hgt, _, hmap⟩ :=
      map_mul_excursionAboveTime_reduce hβ_pos hβ₂
    obtain ⟨g₁, hg₁_meas, hg₁_ae⟩ := aemeasurable_excursionAboveTime lam₁ lam₂ hβ_pos.le
    obtain ⟨g₂, hg₂_meas, hg₂_ae⟩ := aemeasurable_excursionAboveTime μ₁ μ₂ zero_le_one
    have hg_eq : (canonicalTwoClassMeasure lam₁ lam₂).map (fun ω ↦ ENNReal.ofReal β * g₁ ω) =
        (canonicalTwoClassMeasure μ₁ μ₂).map g₂ := by
      rw [← Measure.map_congr (hg₁_ae.mono fun _ h ↦ congrArg (ENNReal.ofReal β * ·) h),
        hmap, Measure.map_congr hg₂_ae]
    have hg₂_lt : ∀ᵐ ω ∂canonicalTwoClassMeasure μ₁ μ₂, g₂ ω < ⊤ :=
      (ae_excursionAboveTime_lt_top_unit_pos hμ₁ hμ₂ hlt₁ hgt).mp
        (hg₂_ae.mono fun ω h1 h2 ↦ h1 ▸ h2)
    have hnull : (canonicalTwoClassMeasure lam₁ lam₂) {ω | ENNReal.ofReal β * g₁ ω = ⊤} = 0 := by
      rw [show {ω | ENNReal.ofReal β * g₁ ω = ⊤} = (fun ω ↦ ENNReal.ofReal β * g₁ ω) ⁻¹' {⊤}
        from rfl, ← Measure.map_apply (hg₁_meas.const_mul _) (measurableSet_singleton ⊤),
        hg_eq, Measure.map_apply hg₂_meas (measurableSet_singleton ⊤)]
      change (canonicalTwoClassMeasure μ₁ μ₂) {a | g₂ a = ⊤} = 0
      simpa only [Classical.not_not] using ae_iff.mp (hg₂_lt.mono fun _ h ↦ h.ne)
    have hae_ne : ∀ᵐ ω ∂canonicalTwoClassMeasure lam₁ lam₂, ENNReal.ofReal β * g₁ ω ≠ ⊤ :=
      ae_iff.mpr (by simpa only [ne_eq, Classical.not_not] using hnull)
    have hae_mul : ∀ᵐ ω ∂canonicalTwoClassMeasure lam₁ lam₂,
        ENNReal.ofReal β * excursionAboveTime β ω.1 ω.2 < ⊤ := by
      filter_upwards [hg₁_ae, hae_ne] with ω h1 h2; rw [h1]; exact lt_top_iff_ne_top.mpr h2
    filter_upwards [ae_isSimpleDisjointConfig
      (isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂)
      (isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂)
      (indepFun_canonicalTwoClass lam₁ lam₂), hae_mul] with ω hcfg hlt
    rw [ENNReal.mul_lt_top_iff] at hlt
    exact (hlt.resolve_right (not_or.mpr ⟨(ENNReal.ofReal_pos.mpr hβ_pos).ne',
      (excursionAboveTime_pos hcfg hβ_pos.le).ne'⟩)).2

/-! ### 4. Fractional Crossing Overshoot Law and Density -/

private theorem measurable_restrict_nnreal' {s : Set ℝ≥0} (hs : MeasurableSet s) :
    Measurable (fun μ : Measure ℝ≥0 ↦ μ.restrict s) :=
  Measure.measurable_measure.mpr fun _ hA ↦ by
    simpa only [Measure.restrict_apply hA] using Measure.measurable_coe (hA.inter hs)

private theorem measurable_shiftMeasure' (a : ℝ≥0) :
    Measurable (fun μ : Measure ℝ≥0 ↦ shiftMeasure μ a) := by
  rw [show (fun μ : Measure ℝ≥0 ↦ shiftMeasure μ a) =
      fun μ ↦ (μ.restrict (Set.Ioi a)).map (fun x : ℝ≥0 ↦ x - a) by ext μ; rw [shiftMeasure_def]]
  exact (Measure.measurable_map _ (measurable_id.sub_const a)).comp
    (measurable_restrict_nnreal' measurableSet_Ioi)

private theorem isSimpleDisjointConfig_restrict' {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {s : Set ℝ≥0} (hs : MeasurableSet s) :
    IsSimpleDisjointConfig (μ₁.restrict s) (μ₂.restrict s) := by
  have _ := hcfg.1; have _ := hcfg.2.1
  have hint_res (μ : Measure ℝ≥0) (hint : μ.IsIntegerValued) : (μ.restrict s).IsIntegerValued := by
    rw [Measure.isIntegerValued_def]; intro A hA hfin
    rw [Measure.restrict_apply hA] at hfin ⊢; exact hint.exists_eq_natCast (hA.inter hs) hfin
  refine ⟨inferInstance, inferInstance, hint_res μ₁ hcfg.2.2.1, hint_res μ₂ hcfg.2.2.2.1,
    le_antisymm ((Measure.restrict_le_self _).trans hcfg.2.2.2.2.1.le) bot_le,
    le_antisymm ((Measure.restrict_le_self _).trans hcfg.2.2.2.2.2.1.le) bot_le,
    fun x ↦ (Measure.restrict_le_self _).trans (hcfg.2.2.2.2.2.2.1 x),
    fun x ↦ (Measure.restrict_le_self _).trans (hcfg.2.2.2.2.2.2.2.1 x), fun x ↦
    (hcfg.2.2.2.2.2.2.2.2 x).elim
      (fun h ↦ Or.inl (le_antisymm ((Measure.restrict_le_self _).trans h.le) bot_le))
      (fun h ↦ Or.inr (le_antisymm ((Measure.restrict_le_self _).trans h.le) bot_le))⟩

private theorem arrivalEvents_shiftMeasure_restrict_Ioc' {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {i n : ℕ} (hi : i + 1 ≤ n) :
    arrivalEvents (shiftMeasure (μ₁.restrict (Set.Ioc 0 n)) i)
        (shiftMeasure (μ₂.restrict (Set.Ioc 0 n)) i) 1 =
      arrivalEvents (shiftMeasure μ₁ i) (shiftMeasure μ₂ i) 1 := by
  have hcfg1 := isSimpleDisjointConfig_shiftMeasure
    (isSimpleDisjointConfig_restrict' hcfg (s := Set.Ioc 0 (n : ℝ≥0)) measurableSet_Ioc) i
  have hcfg2 := isSimpleDisjointConfig_shiftMeasure hcfg i
  have hp1 := pairwise_lt_arrivalEvents hcfg1 1; have hp2 := pairwise_lt_arrivalEvents hcfg2 1
  have hperm : List.Perm
      (arrivalEvents (shiftMeasure (μ₁.restrict (Set.Ioc 0 n)) i)
        (shiftMeasure (μ₂.restrict (Set.Ioc 0 n)) i) 1)
      (arrivalEvents (shiftMeasure μ₁ i) (shiftMeasure μ₂ i) 1) := by
    rw [List.perm_ext_iff_of_nodup
      (hp1.imp fun h ↦ Prod.ext_iff.not.mpr (not_and.mpr fun h1 _ ↦ h.ne h1))
      (hp2.imp fun h ↦ Prod.ext_iff.not.mpr (not_and.mpr fun h1 _ ↦ h.ne h1))]
    rintro ⟨u, b⟩; rw [mem_arrivalEvents_iff hcfg1, mem_arrivalEvents_iff hcfg2]
    refine and_congr_right fun ⟨hu0, hu1⟩ ↦ ?_
    have hui_mem : u + (i : ℝ≥0) ∈ Set.Ioc (0 : ℝ≥0) n :=
      ⟨add_pos_of_pos_of_nonneg hu0 bot_le,
        (add_le_add hu1 le_rfl).trans (by exact_mod_cast (by omega : 1 + i ≤ n))⟩
    have hsing (μ : Measure ℝ≥0) :
        shiftMeasure (μ.restrict (Set.Ioc 0 n)) i {u} = shiftMeasure μ i {u} := by
      simp only [shiftMeasure_singleton, hu0.ne', ↓reduceIte,
        Measure.restrict_apply (measurableSet_singleton (u + (i : ℝ≥0))),
        Set.singleton_inter_of_mem hui_mem]
    cases b <;> simp only [Bool.cond_false, Bool.cond_true, hsing]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ False.elim (lt_asymm h1 h2)) hp1 hp2

private theorem extRelChain_restrict_Ioc' (z₀ : ℤ) {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {i n : ℕ} (hi : i ≤ n) :
    extRelChain z₀ (μ₁.restrict (Set.Ioc 0 n)) (μ₂.restrict (Set.Ioc 0 n)) i =
      extRelChain z₀ μ₁ μ₂ i := by
  induction i with
  | zero => rfl
  | succ k ih =>
    rw [extRelChain_succ, extRelChain_succ, ih (by omega),
      arrivalEvents_shiftMeasure_restrict_Ioc' hcfg hi]

private noncomputable def approxChain' (z₀ : ℤ) : ℕ → Measure ℝ≥0 × Measure ℝ≥0 → ℤ
  | 0, _ => z₀
  | m + 1, p => unitRelApprox (approxChain' z₀ m p) (shiftMeasure p.1 m, shiftMeasure p.2 m)

private theorem measurable_approxChain' (z₀ : ℤ) (m : ℕ) : Measurable (approxChain' z₀ m) := by
  induction m with
  | zero => exact measurable_const
  | succ k ih =>
    have hcur : Measurable (fun q : ℤ × (Measure ℝ≥0 × Measure ℝ≥0) ↦
        unitRelApprox q.1 q.2) := by
      intro s hs
      rw [show (fun q : ℤ × (Measure ℝ≥0 × Measure ℝ≥0) ↦ unitRelApprox q.1 q.2) ⁻¹' s =
          ⋃ d : ℤ, ({d} : Set ℤ) ×ˢ (unitRelApprox d ⁻¹' s) by ext ⟨d, x⟩; simp]
      exact MeasurableSet.iUnion fun d ↦
        (measurableSet_singleton d).prod ((measurable_unitRelApprox d) hs)
    exact hcur.comp (ih.prodMk (((measurable_shiftMeasure' k).comp measurable_fst).prodMk
      ((measurable_shiftMeasure' k).comp measurable_snd)))

private theorem approxChain'_eq (z₀ : ℤ) (m : ℕ)
    {p : Measure ℝ≥0 × Measure ℝ≥0} (hcfg : IsSimpleDisjointConfig p.1 p.2) :
    approxChain' z₀ m p = extRelChain z₀ p.1 p.2 m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [approxChain', extRelChain_succ, ih,
      unitRelApprox_eq_of_isSimpleDisjointConfig _ (isSimpleDisjointConfig_shiftMeasure hcfg k)]

private theorem hasLaw_shiftPair_canonicalTwoClass' (lam₁ lam₂ a : ℝ≥0) :
    HasLaw (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ (shiftMeasure ω.1 a, shiftMeasure ω.2 a))
      (canonicalTwoClassMeasure lam₁ lam₂) (canonicalTwoClassMeasure lam₁ lam₂) :=
  hasLaw_pair_canonicalTwoClass
    (isPoissonRandomMeasure_shiftMeasure (isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂) a)
    (isPoissonRandomMeasure_shiftMeasure (isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂) a)
    ((indepFun_canonicalTwoClass lam₁ lam₂).comp
      (measurable_shiftMeasure' a) (measurable_shiftMeasure' a))

private theorem gammaMeasure_real_Iic_eq_integral {a r x : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hx : 0 ≤ x) :
    (gammaMeasure a r).real (Set.Iic x) = ∫ t in (0 : ℝ)..x, gammaPDFReal a r t := by
  have heq : (gammaMeasure a r) (Set.Iic x) = (gammaMeasure a r) (Set.Ioc 0 x) :=
    measure_congr ((ae_pos_gammaMeasure a r).mono fun _ ht ↦ ⟨fun h ↦ ⟨ht, h⟩, (·.2)⟩)
  rw [measureReal_def, heq, ← measureReal_def, gammaMeasure_eq_withDensity_ofReal a r,
    measureReal_withDensity_ofReal
      ((ae_restrict_mem measurableSet_Ioc).mono fun t _ ↦ gammaPDFReal_nonneg ha hr t)
      measurableSet_Ioc (integrable_gammaPDFReal ha hr).integrableOn.aemeasurable,
    intervalIntegral.integral_of_le hx]

private theorem hasSum_gammaPDFReal_series {r : ℝ} (hr : 1 < r) {x : ℝ} (hx : 0 ≤ x) :
    HasSum
      (fun i : ℕ ↦ (excursionRoot 0 r 1 / r) ^ i *
        ∫ t in (0 : ℝ)..x, gammaPDFReal ((i : ℝ) + 1) r t)
      (∫ t in (0 : ℝ)..x, r * Real.exp (-excursionRate 0 r 1 * t)) := by
  set ν : ℝ := excursionRoot 0 r 1; set κ : ℝ := excursionRate 0 r 1; set q : ℝ := ν / r
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hν_mem := excursionRoot_mem_Ioo le_rfl zero_lt_one (by simpa using hr)
  have hq_nn : 0 ≤ q := div_nonneg hν_mem.1.le hr_pos.le
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) x)
  let F : ℕ → ℝ → ℝ := fun i t ↦ q ^ i * gammaPDFReal ((i : ℝ) + 1) r t
  have hae : ∀ᵐ t ∂μ, t ∈ Set.Ioc (0 : ℝ) x := ae_restrict_mem measurableSet_Ioc
  have h_lim : ∀ᵐ t ∂μ, HasSum (fun i ↦ F i t) (r * Real.exp (-κ * t)) :=
    hae.mono fun t ht ↦ by
      have hexp : HasSum (fun i : ℕ ↦ (ν * t) ^ i / (i ! : ℝ)) (Real.exp (ν * t)) := by
        rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (ν * t)
      have hmul := hexp.mul_left (r * Real.exp (-(r * t)))
      rw [show r * Real.exp (-(r * t)) * Real.exp (ν * t) = r * Real.exp (-κ * t) by
        rw [mul_assoc, ← Real.exp_add]; congr 2
        have : κ = r - ν := by simp only [κ, ν, excursionRate_def, zero_add, one_mul]
        rw [this]; ring] at hmul
      refine hmul.congr_fun fun i ↦ ?_; dsimp [F]
      have hgam : gammaPDFReal ((i : ℝ) + 1) r t =
          r ^ (i + 1) / (i ! : ℝ) * t ^ i * Real.exp (-(r * t)) := by
        simpa [Nat.cast_add, Nat.cast_one] using
          gammaPDFReal_nat_eq (k := i + 1) (by omega) (r := r) ht.1.le
      rw [hgam]; dsimp [q]; rw [div_pow, mul_pow, pow_succ]; field_simp [hr_pos.ne']
  have hsum := hasSum_integral_of_dominated_convergence F
    (fun i ↦ (measurable_const.mul (measurable_gammaPDFReal ((i : ℝ) + 1) r)).aestronglyMeasurable)
    (fun i ↦ hae.mono fun t _ ↦ le_of_eq (Real.norm_of_nonneg (mul_nonneg (pow_nonneg hq_nn i)
      (gammaPDFReal_nonneg (a := (i : ℝ) + 1) (by positivity) hr_pos t))))
    (h_lim.mono fun _ hu ↦ hu.summable)
    ((by fun_prop : Continuous (fun t : ℝ ↦ r * Real.exp (-κ * t))).integrableOn_Ioc.congr
      (h_lim.mono fun _ hu ↦ hu.tsum_eq.symm)) h_lim
  have hsum' : HasSum (fun i : ℕ ↦ ∫ t in (0 : ℝ)..x, F i t)
      (∫ t in (0 : ℝ)..x, r * Real.exp (-κ * t)) := by
    simp_rw [intervalIntegral.integral_of_le hx]; exact hsum
  exact hsum'.congr_fun fun i ↦ by dsimp [F]; rw [intervalIntegral.integral_const_mul]

private theorem ae_excursionAboveTime_overshoot_unit {lam₁ lam₂ : ℝ≥0}
    (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    ∀ᵐ ω ∂canonicalTwoClassMeasure lam₁ lam₂,
      0 < excursionAboveTime 1 ω.1 ω.2 ∧ excursionAboveTime 1 ω.1 ω.2 < ⊤ ∧
        ((⌈(excursionAboveTime 1 ω.1 ω.2).toReal⌉₊ : ℝ) -
          (excursionAboveTime 1 ω.1 ω.2).toReal) ∈ Set.Ioo (0 : ℝ) 1 := by
  filter_upwards [ae_config_no_nat_atoms lam₁ lam₂,
    ae_excursionAboveTime_lt_top zero_le_one (by simpa using hgt)] with ω ⟨hcfg, hnoatom⟩ hlt
  exact ⟨excursionAboveTime_pos hcfg zero_le_one, hlt,
    (crossing_interval_of_lt_top hcfg hnoatom hlt).2.2.2.1⟩

private theorem aemeasurable_ceil_sub_excursionAboveTime (lam₁ lam₂ : ℝ≥0) :
    AEMeasurable (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
        (⌈(excursionAboveTime 1 ω.1 ω.2).toReal⌉₊ : ℝ) -
          (excursionAboveTime 1 ω.1 ω.2).toReal)
      (canonicalTwoClassMeasure lam₁ lam₂) :=
  have h1 := ENNReal.measurable_toReal.comp_aemeasurable
    (aemeasurable_excursionAboveTime lam₁ lam₂ zero_le_one)
  ((Monotone.measurable fun _ _ h ↦ Nat.cast_le.mpr (Nat.ceil_mono h)).comp_aemeasurable h1).sub h1

private theorem measurable_overshootDensity_ite (lam₁ lam₂ : ℝ≥0) :
    Measurable (fun v : ℝ ↦
      if v ∈ Set.Ioc (0 : ℝ) 1 then excursionOvershootDensity lam₁ lam₂ v else 0) := by
  refine Measurable.ite measurableSet_Ioc ?_ measurable_const
  rw [show excursionOvershootDensity lam₁ lam₂ = fun v ↦ ((lam₁ + lam₂ : ℝ≥0) : ℝ) *
    Real.exp (-excursionRate 0 ((lam₁ + lam₂ : ℝ≥0) : ℝ) 1 * (1 - v)) from
      funext (excursionOvershootDensity_def lam₁ lam₂)]
  fun_prop

private theorem prob_ge_ceil_sub_excursionAboveTime_Ioo {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlt₁ : (lam₁ : ℝ) < 1)
    (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (canonicalTwoClassMeasure lam₁ lam₂)
        {ω | u ≤ (⌈(excursionAboveTime 1 ω.1 ω.2).toReal⌉₊ : ℝ) -
          (excursionAboveTime 1 ω.1 ω.2).toReal} =
      ENNReal.ofReal (∫ v in u..1, excursionOvershootDensity lam₁ lam₂ v) := by
  let P := canonicalTwoClassMeasure lam₁ lam₂; let r : ℝ≥0 := lam₁ + lam₂
  have hr_pos : 0 < r := add_pos hlam₁ hlam₂; have hr_posR : (0 : ℝ) < (r : ℝ) := hr_pos
  let v_nn : ℝ≥0 := (1 - u).toNNReal
  have hv_coe : (v_nn : ℝ) = 1 - u := Real.coe_toNNReal _ (sub_nonneg.mpr hu.2.le)
  have hv_lt1 : v_nn < 1 := by rw [← NNReal.coe_lt_coe, hv_coe, NNReal.coe_one]; linarith [hu.1]
  let R (m : ℕ) (ω : Measure ℝ≥0 × Measure ℝ≥0) :=
    (ω.1.restrict (Set.Ioc 0 (m : ℝ≥0)), ω.2.restrict (Set.Ioc 0 (m : ℝ≥0)))
  let S (m : ℕ) (ω : Measure ℝ≥0 × Measure ℝ≥0) :=
    (shiftMeasure ω.1 (m : ℝ≥0), shiftMeasure ω.2 (m : ℝ≥0))
  let B (m i : ℕ) : Set (Measure ℝ≥0 × Measure ℝ≥0) :=
    (⋂ k ∈ Finset.Icc 1 m, {p | 1 ≤ approxChain' 0 k p}) ∩ {p | approxChain' 0 m p = (i : ℤ)}
  let C_set (i : ℕ) : Set (Measure ℝ≥0 × Measure ℝ≥0) :=
    {p | (p.1 + p.2).occurrenceTime i ≤ (v_nn : ℝ≥0∞)}
  let E_ev (p : ℕ × ℕ) : Set (Measure ℝ≥0 × Measure ℝ≥0) :=
    R p.1 ⁻¹' B p.1 p.2 ∩ S p.1 ⁻¹' C_set p.2
  have hB_meas (m i : ℕ) : MeasurableSet (B m i) :=
    (MeasurableSet.biInter (Finset.Icc 1 m).countable_toSet fun k _ ↦
      (measurable_approxChain' 0 k) measurableSet_Ici).inter
        ((measurable_approxChain' 0 m) (measurableSet_singleton (i : ℤ)))
  have hC_meas (i : ℕ) : MeasurableSet (C_set i) :=
    ((Measure.measurable_occurrenceTime i).comp measurable_add_measure') measurableSet_Iic
  have hE_meas (p : ℕ × ℕ) : MeasurableSet (E_ev p) :=
    ((hB_meas p.1 p.2).preimage (((measurable_restrict_nnreal' measurableSet_Ioc).comp
      measurable_fst).prodMk ((measurable_restrict_nnreal' measurableSet_Ioc).comp
      measurable_snd))).inter ((hC_meas p.2).preimage (((measurable_shiftMeasure' p.1).comp
      measurable_fst).prodMk ((measurable_shiftMeasure' p.1).comp measurable_snd)))
  have hR_eq {ω : Measure ℝ≥0 × Measure ℝ≥0} (hcfg : IsSimpleDisjointConfig ω.1 ω.2)
      {k m : ℕ} (hk : k ≤ m) : approxChain' 0 k (R m ω) = extRelChain 0 ω.1 ω.2 k := by
    rw [approxChain'_eq 0 k (isSimpleDisjointConfig_restrict' hcfg measurableSet_Ioc)]
    exact extRelChain_restrict_Ioc' 0 hcfg hk
  have hBm_iff {ω : Measure ℝ≥0 × Measure ℝ≥0} (hcfg : IsSimpleDisjointConfig ω.1 ω.2)
      (hnoatom : ∀ k : ℕ, ω.1 {(k : ℝ≥0)} = 0 ∧ ω.2 {(k : ℝ≥0)} = 0) {m i : ℕ} :
      R m ω ∈ B m i ↔
        ((m : ℕ) : ℝ≥0∞) < excursionAboveTime 1 ω.1 ω.2 ∧ extRelChain 0 ω.1 ω.2 m = (i : ℤ) := by
    have hhit : (∀ k ∈ Finset.Icc 1 m, 1 ≤ approxChain' 0 k (R m ω)) ↔
        ((m : ℕ) : WithTop ℕ) <
          hittingAfter (fun k (x : ℕ → ℤ) ↦ x k) (Set.Iic (0 : ℤ)) 1 (extRelChain 0 ω.1 ω.2) := by
      rw [← not_le, ← WithTop.coe_natCast m, hittingAfter_le_iff]
      simp only [Set.mem_Icc, Finset.mem_Icc, not_exists, not_and, Set.mem_Iic, not_le]
      exact forall₂_congr fun k ⟨_, hkm⟩ ↦ by rw [hR_eq hcfg hkm]; omega
    simp only [B, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [hhit, hR_eq hcfg le_rfl, (survival_and_chain_invariant hcfg hnoatom m).1]
  have hE_mem_iff {ω : Measure ℝ≥0 × Measure ℝ≥0} (hcfg : IsSimpleDisjointConfig ω.1 ω.2)
      (hnoatom : ∀ k : ℕ, ω.1 {(k : ℝ≥0)} = 0 ∧ ω.2 {(k : ℝ≥0)} = 0) {m i : ℕ} :
      ω ∈ E_ev (m, i) ↔
        ((m : ℕ) : ℝ≥0∞) < excursionAboveTime 1 ω.1 ω.2 ∧
          excursionAboveTime 1 ω.1 ω.2 ≤ (((m : ℝ≥0) + v_nn : ℝ≥0) : ℝ≥0∞) ∧
          extRelChain 0 ω.1 ω.2 m = (i : ℤ) := by
    constructor
    · rintro ⟨hBω, hCω⟩; obtain ⟨hmA, hXm⟩ := (hBm_iff hcfg hnoatom).mp hBω
      obtain ⟨_, hcnt⟩ := (survival_and_chain_invariant hcfg hnoatom m).2 hmA
      exact ⟨hmA, (excursionAboveTime_le_add_iff_occurrenceTime hcfg hnoatom hmA
        ((by rw [hXm]; simp : (extRelChain 0 ω.1 ω.2 m).toNat = i) ▸ hcnt)
        hv_lt1.le).mpr hCω, hXm⟩
    · rintro ⟨hmA, hle_occ, hXm⟩
      obtain ⟨_, hcnt⟩ := (survival_and_chain_invariant hcfg hnoatom m).2 hmA
      exact ⟨(hBm_iff hcfg hnoatom).mpr ⟨hmA, hXm⟩, (excursionAboveTime_le_add_iff_occurrenceTime
        hcfg hnoatom hmA ((by rw [hXm]; simp : (extRelChain 0 ω.1 ω.2 m).toNat = i) ▸ hcnt)
        hv_lt1.le).mp hle_occ⟩
  have hdisj : Pairwise (Function.onFun (AEDisjoint P) E_ev) := by
    rintro ⟨m₁, i₁⟩ ⟨m₂, i₂⟩ hne; change P (E_ev (m₁, i₁) ∩ E_ev (m₂, i₂)) = 0
    have hae0 : ∀ᵐ ω ∂P, ω ∉ E_ev (m₁, i₁) ∩ E_ev (m₂, i₂) := by
      filter_upwards [ae_config_no_nat_atoms lam₁ lam₂] with ω ⟨hcfg, hnoatom⟩ ⟨h1, h2⟩
      obtain ⟨hm1, hle1, hX1⟩ := (hE_mem_iff hcfg hnoatom).mp h1
      obtain ⟨hm2, hle2, hX2⟩ := (hE_mem_iff hcfg hnoatom).mp h2
      have h12 : m₁ < m₂ + 1 := Nat.cast_lt.mp (hm1.trans (lt_of_le_of_lt hle2
        (ENNReal.coe_lt_coe.mpr ((add_lt_add_right hv_lt1 _).trans_eq (by push_cast; rfl)))))
      have h21 : m₂ < m₁ + 1 := Nat.cast_lt.mp (hm2.trans (lt_of_le_of_lt hle1
        (ENNReal.coe_lt_coe.mpr ((add_lt_add_right hv_lt1 _).trans_eq (by push_cast; rfl)))))
      have hm_eq : m₁ = m₂ := by omega
      subst hm_eq; exact hne (Prod.ext rfl (Int.ofNat.inj (hX1.symm.trans hX2)))
    simpa only [Classical.not_not, Set.ofPred_mem_eq] using ae_iff.mp hae0
  have hae_set : {ω : Measure ℝ≥0 × Measure ℝ≥0 |
      u ≤ (⌈(excursionAboveTime 1 ω.1 ω.2).toReal⌉₊ : ℝ) -
        (excursionAboveTime 1 ω.1 ω.2).toReal} =ᵐ[P] ⋃ p : ℕ × ℕ, E_ev p := by
    filter_upwards [ae_config_no_nat_atoms lam₁ lam₂,
      ae_excursionAboveTime_overshoot_unit hgt] with ω ⟨hcfg, hnoatom⟩ ⟨_, hlt, _⟩
    simp only [Set.mem_iUnion]; refine ⟨fun hu_le ↦ ?_, fun ⟨⟨m, i⟩, hmem⟩ ↦ ?_⟩
    · obtain ⟨hceil_pos, hm_lt, _, _, _⟩ := crossing_interval_of_lt_top hcfg hnoatom hlt
      set m : ℕ := ⌈(excursionAboveTime 1 ω.1 ω.2).toReal⌉₊ - 1
      have hceil : ⌈(excursionAboveTime 1 ω.1 ω.2).toReal⌉₊ = m + 1 :=
        (Nat.sub_add_cancel hceil_pos).symm
      obtain ⟨hXm_nn, _⟩ := (survival_and_chain_invariant hcfg hnoatom m).2 hm_lt
      rw [hceil] at hu_le
      have hle_mv : excursionAboveTime 1 ω.1 ω.2 ≤ (((m : ℝ≥0) + v_nn : ℝ≥0) : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_toReal hlt.ne, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by
          rw [NNReal.coe_add, NNReal.coe_natCast, hv_coe]; push_cast at hu_le ⊢; linarith)
      exact ⟨(m, (extRelChain 0 ω.1 ω.2 m).toNat), (hE_mem_iff hcfg hnoatom).mpr
        ⟨hm_lt, hle_mv, (Int.toNat_of_nonneg hXm_nn).symm⟩⟩
    · obtain ⟨hmA, hle_mv, _⟩ := (hE_mem_iff hcfg hnoatom).mp hmem
      have hle_m1 : excursionAboveTime 1 ω.1 ω.2 ≤ ((m + 1 : ℕ) : ℝ≥0∞) := hle_mv.trans
        (ENNReal.coe_le_coe.mpr ((add_le_add_right hv_lt1.le _).trans_eq (by push_cast; rfl)))
      obtain ⟨_, _, hceil, _⟩ := crossing_interval_details hcfg hnoatom hmA hle_m1
      have hle_real : (excursionAboveTime 1 ω.1 ω.2).toReal ≤ ((m : ℝ≥0) + v_nn : ℝ≥0) := by
        have := ENNReal.toReal_mono ENNReal.coe_ne_top hle_mv; rwa [ENNReal.coe_toReal] at this
      rw [NNReal.coe_add, NNReal.coe_natCast, hv_coe] at hle_real; rw [hceil]; push_cast; linarith
  have hBm_eq (m i : ℕ) :
      P (R m ⁻¹' B m i) = (markovChainLaw (Measure.dirac 0) (relChainKernel lam₁ lam₂))
        {x : ℕ → ℤ | ((m : ℕ) : WithTop ℕ) <
          hittingAfter (fun k y ↦ y k) (Set.Iic (0 : ℤ)) 1 x ∧ x m = (i : ℤ)} := by
    have hae_B : (R m ⁻¹' B m i) =ᵐ[P] {ω : Measure ℝ≥0 × Measure ℝ≥0 |
        ((m : ℕ) : WithTop ℕ) <
          hittingAfter (fun k y ↦ y k) (Set.Iic (0 : ℤ)) 1 (extRelChain 0 ω.1 ω.2) ∧
          extRelChain 0 ω.1 ω.2 m = (i : ℤ)} :=
      (ae_config_no_nat_atoms lam₁ lam₂).mono fun _ ⟨hcfg, hnoatom⟩ ↦ ((hBm_iff hcfg
        hnoatom).trans (and_congr_left fun _ ↦ (survival_and_chain_invariant hcfg hnoatom m).1))
    rw [measure_congr hae_B]
    exact (hasLaw_extRelChain lam₁ lam₂ 0).measure_eq ((measurable_hittingAfter_Iic_zero
      measurableSet_Ioi).inter ((measurable_pi_apply m) (measurableSet_singleton (i : ℤ))))
  have hS_eq (m i : ℕ) :
      P (S m ⁻¹' C_set i) = ENNReal.ofReal
        (∫ t in (0 : ℝ)..(1 - u), gammaPDFReal ((i : ℝ) + 1) (r : ℝ) t) := by
    have hpre : P (S m ⁻¹' C_set i) = P (C_set i) :=
      (hasLaw_shiftPair_canonicalTwoClass' lam₁ lam₂ m).measure_eq (hC_meas i)
    have hAdd := isPoissonRandomMeasure_add_canonicalTwoClass' lam₁ lam₂
    have hae_C : C_set i =ᵐ[P]
        {ω : Measure ℝ≥0 × Measure ℝ≥0 | ((ω.1 + ω.2).occurrenceTime i).toReal ≤ (1 - u)} := by
      filter_upwards [hAdd.ae_forall_occurrenceTime_pos_lt_top hr_pos] with ω hocc
      simp only [C_set, Set.mem_ofPred_eq, ← hv_coe]
      refine ⟨fun hle ↦ by exact_mod_cast ENNReal.toReal_mono ENNReal.coe_ne_top hle,
        fun hle ↦ ?_⟩
      rw [← ENNReal.ofReal_toReal (hocc i).2.ne, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hle
    have hprob_g := isProbabilityMeasure_gammaMeasure (a := (i : ℝ) + 1) (by positivity) hr_posR
    rw [hpre, measure_congr hae_C, (hAdd.hasLaw_toReal_occurrenceTime hr_pos i).measure_eq
      measurableSet_Iic]
    change (gammaMeasure ((i : ℝ) + 1) (r : ℝ)) (Set.Iic (1 - u)) = _
    rw [← ENNReal.ofReal_toReal (measure_ne_top (gammaMeasure ((i : ℝ) + 1) (r : ℝ))
      (Set.Iic (1 - u))), ← measureReal_def,
      gammaMeasure_real_Iic_eq_integral (by positivity) hr_posR (sub_nonneg.mpr hu.2.le)]
  rw [measure_congr hae_set, measure_iUnion₀ hdisj (fun p ↦ (hE_meas p).nullMeasurableSet),
    tsum_prod', tsum_comm]
  have hind (m : ℕ) : IndepFun (R m) (S m) P :=
    indepFun_restrict_Ioc_shiftMeasure (isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂)
      (isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂)
      (indepFun_canonicalTwoClass lam₁ lam₂) m
  have hq_nn : 0 ≤ excursionRoot 0 (r : ℝ) 1 / (r : ℝ) :=
    div_nonneg (excursionRoot_mem_Ioo le_rfl zero_lt_one
      (by rw [zero_add]; exact hgt)).1.le hr_posR.le
  have hterm (i : ℕ) : (∑' m : ℕ, P (E_ev (m, i))) =
      ENNReal.ofReal ((excursionRoot 0 (r : ℝ) 1 / (r : ℝ)) ^ i *
        ∫ t in (0 : ℝ)..(1 - u), gammaPDFReal ((i : ℝ) + 1) (r : ℝ) t) := by
    have hind_m (m : ℕ) : P (E_ev (m, i)) = P (R m ⁻¹' B m i) * P (S m ⁻¹' C_set i) :=
      (indepFun_iff_measure_inter_preimage_eq_mul.mp (hind m)) _ _ (hB_meas m i) (hC_meas i)
    simp_rw [hind_m, hS_eq _ i, ENNReal.tsum_mul_right, hBm_eq]
    have hsum_exc : (∑' m : ℕ, (markovChainLaw (Measure.dirac 0) (relChainKernel lam₁ lam₂))
        {x : ℕ → ℤ | ((m : ℕ) : WithTop ℕ) <
          hittingAfter (fun k y ↦ y k) (Set.Iic (0 : ℤ)) 1 x ∧ x m = (i : ℤ)}) =
        ENNReal.ofReal ((excursionRoot 0 (r : ℝ) 1 / (r : ℝ)) ^ i) := by
      simp_rw [← Set.mem_singleton_iff (b := (i : ℤ))]
      rw [← Kernel.excursionSetMeasure_apply (relChainKernel lam₁ lam₂) (Set.Iic (0 : ℤ)) 0
        (measurableSet_singleton (i : ℤ))]
      exact relChainKernel_excursionSetMeasure_Iic_zero hlam₁ hlam₂ hlt₁ hgt i
    rw [hsum_exc, ← ENNReal.ofReal_mul (pow_nonneg hq_nn i)]
  simp_rw [hterm]
  have hsum := hasSum_gammaPDFReal_series (hgt : 1 < (r : ℝ)) (sub_nonneg.mpr hu.2.le)
  have hnn (i : ℕ) : 0 ≤ (excursionRoot 0 (r : ℝ) 1 / (r : ℝ)) ^ i *
      ∫ t in (0 : ℝ)..(1 - u), gammaPDFReal ((i : ℝ) + 1) (r : ℝ) t :=
    mul_nonneg (pow_nonneg hq_nn i) (intervalIntegral.integral_nonneg (sub_nonneg.mpr hu.2.le)
      fun t _ ↦ gammaPDFReal_nonneg (by positivity) hr_posR t)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable, hsum.tsum_eq]
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun v ↦ excursionOvershootDensity lam₁ lam₂ v) (a := (0 : ℝ)) (b := 1 - u) 1
  simp only [sub_zero, sub_sub_cancel, excursionOvershootDensity_def] at hcomp
  simpa only [excursionOvershootDensity_def] using congrArg ENNReal.ofReal hcomp

/-- Exact probability law of the fractional crossing overshoot `⌈A⌉ - A` at the first crossing
above the `1`-line (`0 < lam₁ < 1 < lam₁ + lam₂`): it has density
`excursionOvershootDensity lam₁ lam₂` on `(0, 1]`. -/
theorem hasLaw_ceil_sub_excursionAboveTime {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlt₁ : (lam₁ : ℝ) < 1)
    (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    HasLaw (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
        (⌈(excursionAboveTime 1 ω.1 ω.2).toReal⌉₊ : ℝ) -
          (excursionAboveTime 1 ω.1 ω.2).toReal)
      (volume.withDensity (fun v : ℝ ↦ ENNReal.ofReal
        (if v ∈ Set.Ioc (0 : ℝ) 1 then excursionOvershootDensity lam₁ lam₂ v else 0)))
      (canonicalTwoClassMeasure lam₁ lam₂) := by
  let P := canonicalTwoClassMeasure lam₁ lam₂
  let ov : Measure ℝ≥0 × Measure ℝ≥0 → ℝ := fun ω ↦
    (⌈(excursionAboveTime 1 ω.1 ω.2).toReal⌉₊ : ℝ) - (excursionAboveTime 1 ω.1 ω.2).toReal
  let ρ : ℝ → ℝ := (Set.Ioc (0 : ℝ) 1).indicator (excursionOvershootDensity lam₁ lam₂)
  rw [show (fun v : ℝ ↦ ENNReal.ofReal
      (if v ∈ Set.Ioc (0 : ℝ) 1 then excursionOvershootDensity lam₁ lam₂ v else 0)) =
    fun v ↦ ENNReal.ofReal (ρ v) from funext fun v ↦ congrArg ENNReal.ofReal
      (Set.indicator_apply (Set.Ioc (0 : ℝ) 1) _ v).symm]
  let μ₀ : Measure ℝ := volume.withDensity (fun v ↦ ENNReal.ofReal (ρ v))
  have hov_ae : AEMeasurable ov P := aemeasurable_ceil_sub_excursionAboveTime lam₁ lam₂
  refine ⟨hov_ae, Measure.ext_of_Ici (P.map ov) μ₀ fun u ↦ ?_⟩
  rw [Measure.map_apply_of_aemeasurable hov_ae measurableSet_Ici]
  change P {ω | u ≤ ov ω} = μ₀ (Set.Ici u)
  have hρ_nn : ∀ v, 0 ≤ ρ v :=
    Set.indicator_nonneg fun w _ ↦ excursionOvershootDensity_nonneg lam₁ lam₂ w
  have hρ_int : Integrable ρ volume := (integrable_indicator_iff measurableSet_Ioc).mpr
    (integrableOn_excursionOvershootDensity lam₁ lam₂)
  have hμ₀_Ici (a : ℝ) : μ₀ (Set.Ici a) = ENNReal.ofReal (∫ v in Set.Ici a, ρ v) := by
    have hne : μ₀ (Set.Ici a) ≠ ⊤ := by
      dsimp only [μ₀]; rw [withDensity_apply _ measurableSet_Ici]
      refine ((setLIntegral_le_lintegral (Set.Ici a) _).trans_lt ?_).ne
      rw [← ofReal_integral_eq_lintegral_ofReal hρ_int (Eventually.of_forall hρ_nn)]
      exact ENNReal.ofReal_lt_top
    rw [← ENNReal.ofReal_toReal hne, ← measureReal_def,
      measureReal_withDensity_ofReal (Eventually.of_forall hρ_nn) measurableSet_Ici
        hρ_int.integrableOn.aemeasurable]
  have hae_ov := ae_excursionAboveTime_overshoot_unit hgt
  rcases le_or_gt u 0 with hu0 | hu0
  · have hae1 : {ω | u ≤ ov ω} =ᵐ[P] Set.univ :=
      eventuallyEqSet_univ.mpr (hae_ov.mono fun _ hω ↦ hu0.trans hω.2.2.1.le)
    have hint_eq : ∫ v in Set.Ici u, ρ v =
        ∫ v in Set.Ioc (0 : ℝ) 1, excursionOvershootDensity lam₁ lam₂ v := by
      rw [← integral_indicator measurableSet_Ici, Set.indicator_indicator,
        Set.inter_eq_right.mpr fun _ (hx : _ ∈ Set.Ioc (0 : ℝ) 1) ↦ hu0.trans hx.1.le,
        integral_indicator measurableSet_Ioc]
    rw [measure_congr hae1, measure_univ, hμ₀_Ici, hint_eq,
      ← intervalIntegral.integral_of_le zero_le_one, integral_excursionOvershootDensity_eq_one hgt,
      ENNReal.ofReal_one]
  · rcases le_or_gt 1 u with hu1 | hu1
    · have hae0 : {ω | u ≤ ov ω} =ᵐ[P] (∅ : Set (Measure ℝ≥0 × Measure ℝ≥0)) :=
        eventuallyEqSet_empty.mpr (hae_ov.mono fun _ hω ↦ (hω.2.2.2.trans_le hu1).not_ge)
      have hnull_int : volume (Set.Ici u ∩ Set.Ioc (0 : ℝ) 1) = 0 :=
        measure_mono_null (fun _ ⟨h1, h2⟩ ↦ by
          rw [Set.mem_singleton_iff]; linarith [Set.mem_Ici.mp h1, h2.2]) Real.volume_singleton
      have hint0 : ∫ v in Set.Ici u, ρ v = 0 := by
        rw [← integral_indicator measurableSet_Ici, Set.indicator_indicator,
          integral_indicator (measurableSet_Ici.inter measurableSet_Ioc),
          Measure.restrict_eq_zero.mpr hnull_int, integral_zero_measure]
      rw [measure_congr hae0, measure_empty, hμ₀_Ici, hint0, ENNReal.ofReal_zero]
    · rw [prob_ge_ceil_sub_excursionAboveTime_Ioo hlam₁ hlam₂ hlt₁ hgt ⟨hu0, hu1⟩, hμ₀_Ici]
      congr 1
      rw [intervalIntegral.integral_of_le hu1.le, ← integral_indicator measurableSet_Ici,
        Set.indicator_indicator, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae
        ((by rw [ae_iff]; simp : ∀ᵐ v : ℝ ∂volume, v ≠ u).mono fun v hvu ↦ ?_)
      have heq : v ∈ Set.Ici u ∩ Set.Ioc (0 : ℝ) 1 ↔ v ∈ Set.Ioc u 1 :=
        ⟨fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne h1 hvu.symm, h2.2⟩, fun h ↦ ⟨h.1.le, ⟨hu0.trans h.1, h.2⟩⟩⟩
      simp only [Set.indicator_apply, heq]

/-- The fractional crossing overshoot `⌈A⌉ - A` at `β = 1` admits a Lebesgue probability density
function when `0 < lam₁ < 1 < lam₁ + lam₂`. -/
theorem hasPDF_ceil_sub_excursionAboveTime {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlt₁ : (lam₁ : ℝ) < 1)
    (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    HasPDF (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
        (⌈(excursionAboveTime 1 ω.1 ω.2).toReal⌉₊ : ℝ) -
          (excursionAboveTime 1 ω.1 ω.2).toReal)
      (canonicalTwoClassMeasure lam₁ lam₂) volume :=
  hasPDF_of_hasLaw_withDensity
    (ENNReal.measurable_ofReal.comp (measurable_overshootDensity_ite lam₁ lam₂)).aemeasurable
    (hasLaw_ceil_sub_excursionAboveTime hlam₁ hlam₂ hlt₁ hgt)

/-- Exact CDF of the fractional crossing overshoot `⌈A⌉ - A` on `(0, u]` for `u ∈ [0, 1]`:
`P(⌈A⌉ - A ∈ (0, u]) = ∫ v in 0..u, excursionOvershootDensity lam₁ lam₂ v`. -/
theorem prob_ceil_sub_excursionAboveTime_Ioc {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlt₁ : (lam₁ : ℝ) < 1)
    (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (canonicalTwoClassMeasure lam₁ lam₂).real
        {ω | ((⌈(excursionAboveTime 1 ω.1 ω.2).toReal⌉₊ : ℝ) -
          (excursionAboveTime 1 ω.1 ω.2).toReal) ∈ Set.Ioc (0 : ℝ) u} =
      ∫ v in (0 : ℝ)..u, excursionOvershootDensity lam₁ lam₂ v := by
  have hlaw := hasLaw_ceil_sub_excursionAboveTime hlam₁ hlam₂ hlt₁ hgt
  rw [hlaw.measureReal_eq (p := fun v ↦ v ∈ Set.Ioc (0 : ℝ) u) measurableSet_Ioc,
    Set.ofPred_mem_eq, measureReal_withDensity_ofReal _ measurableSet_Ioc _]
  · rw [intervalIntegral.integral_of_le hu.1]
    exact setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ite_eq_left ⟨hv.1, hv.2.trans hu.2⟩
  · exact (ae_restrict_mem measurableSet_Ioc).mono fun v hv ↦ by
      dsimp only; rw [ite_eq_left ⟨hv.1, hv.2.trans hu.2⟩]
      exact excursionOvershootDensity_nonneg lam₁ lam₂ v
  · exact (((integrableOn_excursionOvershootDensity lam₁ lam₂).mono_set
      (Set.Ioc_subset_Ioc_right hu.2)).congr_fun
      (fun v hv ↦ (ite_eq_left ⟨hv.1, hv.2.trans hu.2⟩).symm) measurableSet_Ioc).aemeasurable

/-! ### 5. Expected Above-Line Excursion Duration `𝔼[A] = 1 / κ` -/

private theorem lintegral_ceil_excursionAboveTime_unit_pos {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlt₁ : (lam₁ : ℝ) < 1)
    (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    ∫⁻ ω : Measure ℝ≥0 × Measure ℝ≥0,
        ((⌈(excursionAboveTime 1 ω.1 ω.2).toReal⌉₊ : ℕ) : ℝ≥0∞)
        ∂canonicalTwoClassMeasure lam₁ lam₂ =
      ENNReal.ofReal
        (((lam₁ + lam₂ : ℝ≥0) : ℝ) / excursionRate 0 ((lam₁ + lam₂ : ℝ≥0) : ℝ) 1) := by
  let P := canonicalTwoClassMeasure lam₁ lam₂
  let F : (ℕ → ℤ) → ℝ≥0∞ :=
    fun x ↦ ENat.toENNReal (hittingAfter (fun k y ↦ y k) (Set.Iic (0 : ℤ)) 1 x)
  have hae_eq : ∀ᵐ ω ∂P,
      ((⌈(excursionAboveTime 1 ω.1 ω.2).toReal⌉₊ : ℕ) : ℝ≥0∞) = F (extRelChain 0 ω.1 ω.2) := by
    filter_upwards [ae_config_no_nat_atoms lam₁ lam₂,
      ae_excursionAboveTime_overshoot_unit hgt] with ω ⟨hcfg, hnoatom⟩ ⟨_, hlt, _⟩
    exact (crossing_interval_of_lt_top hcfg hnoatom hlt).2.2.2.2
  have hchain := hasLaw_extRelChain lam₁ lam₂ 0
  have hmeas_F : Measurable F :=
    (Measurable.of_discrete (f := fun w : WithTop ℕ ↦ ENat.toENNReal w)).comp
      measurable_hittingAfter_Iic_zero
  rw [lintegral_congr_ae hae_eq,
    (lintegral_map' hmeas_F.aemeasurable hchain.aemeasurable).symm, hchain.map_eq]
  exact (Kernel.meanSetReturnTime_def (relChainKernel lam₁ lam₂) (Set.Iic (0 : ℤ)) 0).symm ▸
    relChainKernel_meanSetReturnTime_Iic_zero hlam₁ hlam₂ hlt₁ hgt

private theorem integrable_toReal_excursionAboveTime_unit_pos {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlt₁ : (lam₁ : ℝ) < 1)
    (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    Integrable (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
      (excursionAboveTime 1 ω.1 ω.2).toReal) (canonicalTwoClassMeasure lam₁ lam₂) := by
  have hae_A := ENNReal.measurable_toReal.comp_aemeasurable
    (aemeasurable_excursionAboveTime lam₁ lam₂ zero_le_one)
  have hceil_int : Integrable (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
      (⌈(excursionAboveTime 1 ω.1 ω.2).toReal⌉₊ : ℝ)) (canonicalTwoClassMeasure lam₁ lam₂) := by
    refine ⟨((Monotone.measurable fun _ _ h ↦
      Nat.cast_le.mpr (Nat.ceil_mono h)).comp_aemeasurable hae_A).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
        ‖(⌈(excursionAboveTime 1 ω.1 ω.2).toReal⌉₊ : ℝ)‖ₑ) =
        fun ω ↦ ((⌈(excursionAboveTime 1 ω.1 ω.2).toReal⌉₊ : ℕ) : ℝ≥0∞) by ext ω; simp,
      lintegral_ceil_excursionAboveTime_unit_pos hlam₁ hlam₂ hlt₁ hgt]
    exact ENNReal.ofReal_lt_top
  exact hceil_int.mono' hae_A.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact Nat.le_ceil _)

private theorem integral_excursionAboveTime_unit_pos {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlt₁ : (lam₁ : ℝ) < 1)
    (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    ∫ ω : Measure ℝ≥0 × Measure ℝ≥0, (excursionAboveTime 1 ω.1 ω.2).toReal
        ∂canonicalTwoClassMeasure lam₁ lam₂ =
      1 / excursionRate 0 ((lam₁ + lam₂ : ℝ≥0) : ℝ) 1 := by
  let P := canonicalTwoClassMeasure lam₁ lam₂
  let A_r : Measure ℝ≥0 × Measure ℝ≥0 → ℝ := fun ω ↦ (excursionAboveTime 1 ω.1 ω.2).toReal
  let C_r : Measure ℝ≥0 × Measure ℝ≥0 → ℝ := fun ω ↦ (⌈A_r ω⌉₊ : ℝ)
  let ov : Measure ℝ≥0 × Measure ℝ≥0 → ℝ := fun ω ↦ C_r ω - A_r ω
  have hA_int := integrable_toReal_excursionAboveTime_unit_pos hlam₁ hlam₂ hlt₁ hgt
  have hov_law := hasLaw_ceil_sub_excursionAboveTime hlam₁ hlam₂ hlt₁ hgt
  have hov_int : Integrable ov P := Integrable.of_bound hov_law.aemeasurable.aestronglyMeasurable 1
    ((ae_excursionAboveTime_overshoot_unit hgt).mono fun _ hω ↦
      by rw [Real.norm_of_nonneg hω.2.2.1.le]; exact hω.2.2.2.le)
  have hC_int : Integrable C_r P :=
    (show C_r = fun ω ↦ A_r ω + ov ω by ext ω; dsimp [A_r, C_r, ov]; ring) ▸ hA_int.add hov_int
  have hC_eq : ∫ ω, C_r ω ∂P =
      ((lam₁ + lam₂ : ℝ≥0) : ℝ) / excursionRate 0 ((lam₁ + lam₂ : ℝ≥0) : ℝ) 1 := by
    have hfm : AEMeasurable (fun ω ↦ ((⌈A_r ω⌉₊ : ℕ) : ℝ≥0∞)) P :=
      (Measurable.of_discrete.comp (Monotone.measurable fun _ _ h ↦ Nat.ceil_mono h))
        |>.comp_aemeasurable (ENNReal.measurable_toReal.comp_aemeasurable
          (aemeasurable_excursionAboveTime lam₁ lam₂ zero_le_one))
    rw [show C_r = fun ω ↦ ((⌈A_r ω⌉₊ : ℕ) : ℝ≥0∞).toReal by ext ω; simp [C_r],
      integral_toReal hfm (Eventually.of_forall fun _ ↦ ENNReal.natCast_lt_top _),
      lintegral_ceil_excursionAboveTime_unit_pos hlam₁ hlam₂ hlt₁ hgt,
      ENNReal.toReal_ofReal (div_nonneg (lam₁ + lam₂).coe_nonneg
        (excursionRate_pos le_rfl zero_lt_one (by simpa using hgt)).le)]
  have hov_eq : ∫ ω, ov ω ∂P =
      (((lam₁ + lam₂ : ℝ≥0) : ℝ) - 1) / excursionRate 0 ((lam₁ + lam₂ : ℝ≥0) : ℝ) 1 := by
    let ρ : ℝ → ℝ := fun v ↦
      if v ∈ Set.Ioc (0 : ℝ) 1 then excursionOvershootDensity lam₁ lam₂ v else 0
    have hρ_nn : ∀ v, 0 ≤ ρ v := fun v ↦ by
      dsimp only [ρ]
      split_ifs <;> [exact excursionOvershootDensity_nonneg lam₁ lam₂ v; exact le_rfl]
    rw [hov_law.integral_eq, integral_withDensity_ofReal
      (measurable_overshootDensity_ite lam₁ lam₂).aemeasurable (Eventually.of_forall hρ_nn),
      show (fun v : ℝ ↦ ρ v • v) = (Set.Ioc (0 : ℝ) 1).indicator
        (fun v ↦ v * excursionOvershootDensity lam₁ lam₂ v) by
      ext v; dsimp [ρ]; by_cases hv : v ∈ Set.Ioc (0 : ℝ) 1 <;> simp [hv, mul_comm],
      integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact integral_mul_excursionOvershootDensity_eq hgt
  have hκ_pos : 0 < excursionRate 0 ((lam₁ + lam₂ : ℝ≥0) : ℝ) 1 :=
    excursionRate_pos le_rfl zero_lt_one (by simpa using hgt)
  change ∫ ω, A_r ω ∂P = _
  rw [show A_r = fun ω ↦ C_r ω - ov ω by ext ω; dsimp [A_r, C_r, ov]; ring,
    integral_sub hC_int hov_int, hC_eq, hov_eq]
  field_simp [hκ_pos.ne']; ring

private theorem identDistrib_mul_excursionAboveTime_reduce {lam₁ lam₂ : ℝ≥0} {β : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    ∃ μ₁ μ₂ : ℝ≥0, 0 < μ₁ ∧ 0 < μ₂ ∧ (μ₁ : ℝ) < 1 ∧ 1 < ((μ₁ + μ₂ : ℝ≥0) : ℝ) ∧
      ((μ₁ + μ₂ : ℝ≥0) : ℝ) = ((lam₁ + lam₂ : ℝ≥0) : ℝ) / β ∧
      IdentDistrib
        (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ β * (excursionAboveTime β ω.1 ω.2).toReal)
        (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ (excursionAboveTime 1 ω.1 ω.2).toReal)
        (canonicalTwoClassMeasure lam₁ lam₂) (canonicalTwoClassMeasure μ₁ μ₂) := by
  obtain ⟨μ₁, μ₂, hμ₁, hμ₂, hlt₁, hgt, hsumR, hmap⟩ := map_mul_excursionAboveTime_reduce hβ₀ hβ₂
  let gL : Measure ℝ≥0 × Measure ℝ≥0 → ℝ≥0∞ :=
    fun ω ↦ ENNReal.ofReal β * excursionAboveTime β ω.1 ω.2
  let gR : Measure ℝ≥0 × Measure ℝ≥0 → ℝ≥0∞ := fun ω ↦ excursionAboveTime 1 ω.1 ω.2
  have hm_L : AEMeasurable gL (canonicalTwoClassMeasure lam₁ lam₂) :=
    measurable_const.aemeasurable.mul (aemeasurable_excursionAboveTime lam₁ lam₂ hβ₀.le)
  have hm_R : AEMeasurable gR (canonicalTwoClassMeasure μ₁ μ₂) :=
    aemeasurable_excursionAboveTime μ₁ μ₂ zero_le_one
  refine ⟨μ₁, μ₂, hμ₁, hμ₂, hlt₁, hgt, hsumR, ⟨(ENNReal.measurable_toReal.comp_aemeasurable
      (aemeasurable_excursionAboveTime lam₁ lam₂ hβ₀.le)).const_mul β,
    ENNReal.measurable_toReal.comp_aemeasurable hm_R, ?_⟩⟩
  rw [show (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
      β * (excursionAboveTime β ω.1 ω.2).toReal) = ENNReal.toReal ∘ gL by
    ext ω; simp [gL, ENNReal.toReal_mul, ENNReal.toReal_ofReal hβ₀.le],
    ← ENNReal.measurable_toReal.aemeasurable.map_map_of_aemeasurable hm_L]
  change ((canonicalTwoClassMeasure lam₁ lam₂).map gL).map ENNReal.toReal =
    (canonicalTwoClassMeasure μ₁ μ₂).map (ENNReal.toReal ∘ gR)
  rw [← ENNReal.measurable_toReal.aemeasurable.map_map_of_aemeasurable hm_R, hmap]

/-- When `0 < β < lam₁ + lam₂`, `(excursionAboveTime β ·.1 ·.2).toReal` is integrable under
`canonicalTwoClassMeasure lam₁ lam₂`. -/
theorem integrable_toReal_excursionAboveTime {lam₁ lam₂ : ℝ≥0} {β : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    Integrable (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
      (excursionAboveTime β ω.1 ω.2).toReal) (canonicalTwoClassMeasure lam₁ lam₂) := by
  obtain ⟨μ₁, μ₂, hμ₁, hμ₂, hlt₁, hgt, _, hident⟩ :=
    identDistrib_mul_excursionAboveTime_reduce hβ₀ hβ₂
  have hmul_int := hident.integrable_iff.mpr
    (integrable_toReal_excursionAboveTime_unit_pos hμ₁ hμ₂ hlt₁ hgt)
  rw [show (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ (excursionAboveTime β ω.1 ω.2).toReal) =
      fun ω ↦ β⁻¹ * (β * (excursionAboveTime β ω.1 ω.2).toReal) by
    ext ω; field_simp [hβ₀.ne']]
  exact hmul_int.const_mul β⁻¹

/-- Hodge's expected above-line excursion duration formula for any `0 < β < lam₁ + lam₂`:
`𝔼[excursionAboveTime β] = 1 / excursionRate 0 (lam₁ + lam₂) β`. -/
theorem integral_excursionAboveTime_of_lt {lam₁ lam₂ : ℝ≥0} {β : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    ∫ ω : Measure ℝ≥0 × Measure ℝ≥0, (excursionAboveTime β ω.1 ω.2).toReal
        ∂canonicalTwoClassMeasure lam₁ lam₂ =
      1 / excursionRate 0 ((lam₁ + lam₂ : ℝ≥0) : ℝ) β := by
  obtain ⟨μ₁, μ₂, hμ₁, hμ₂, hlt₁, hgt, hsumR, hident⟩ :=
    identDistrib_mul_excursionAboveTime_reduce hβ₀ hβ₂
  have heq_mul : ∫ ω : Measure ℝ≥0 × Measure ℝ≥0,
        β * (excursionAboveTime β ω.1 ω.2).toReal ∂canonicalTwoClassMeasure lam₁ lam₂ =
      1 / excursionRate 0 (((lam₁ + lam₂ : ℝ≥0) : ℝ) / β) 1 := by
    rw [hident.integral_eq, integral_excursionAboveTime_unit_pos hμ₁ hμ₂ hlt₁ hgt, hsumR]
  rw [integral_const_mul] at heq_mul
  have hκ_pos : 0 < excursionRate 0 (((lam₁ + lam₂ : ℝ≥0) : ℝ) / β) 1 :=
    excursionRate_pos le_rfl zero_lt_one (by rw [zero_add]; exact (one_lt_div hβ₀).mpr hβ₂)
  rw [show (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ (excursionAboveTime β ω.1 ω.2).toReal) =
      fun ω ↦ β⁻¹ * (β * (excursionAboveTime β ω.1 ω.2).toReal) by
    ext ω; field_simp [hβ₀.ne'], integral_const_mul, integral_const_mul, heq_mul,
    excursionRate_eq_mul_zero_unit le_rfl hβ₀ (by simpa using hβ₂)]
  simp only [zero_add]; field_simp [hβ₀.ne', hκ_pos.ne']

/-- Hodge's expected above-line excursion duration formula for `lam₁ < β < lam₁ + lam₂`:
`𝔼[excursionAboveTime β] = 1 / excursionRate lam₁ lam₂ β`. -/
theorem integral_excursionAboveTime {lam₁ lam₂ : ℝ≥0} {β : ℝ}
    (hβ₁ : (lam₁ : ℝ) < β) (hβ₂ : β < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    ∫ ω : Measure ℝ≥0 × Measure ℝ≥0, (excursionAboveTime β ω.1 ω.2).toReal
        ∂canonicalTwoClassMeasure lam₁ lam₂ =
      1 / excursionRate (lam₁ : ℝ) (lam₂ : ℝ) β := by
  have hβ₀ : 0 < β := lam₁.coe_nonneg.trans_lt hβ₁
  have hroot : excursionRate (lam₁ : ℝ) (lam₂ : ℝ) β =
      excursionRate 0 ((lam₁ + lam₂ : ℝ≥0) : ℝ) β := by
    rw [excursionRate_def, excursionRate_def, zero_add]
    congr 2
    refine excursionRoot_eq_of le_rfl hβ₀ (by simpa using hβ₂)
      (excursionRoot_mem_Ioo lam₁.coe_nonneg hβ₁ (by simpa [NNReal.coe_add] using hβ₂)) ?_
    simpa [NNReal.coe_add] using
      excursionRoot_spec lam₁.coe_nonneg hβ₁ (by simpa [NNReal.coe_add] using hβ₂)
  rw [hroot]
  exact integral_excursionAboveTime_of_lt hβ₀ hβ₂

end Papers.arxiv_2403_11443
