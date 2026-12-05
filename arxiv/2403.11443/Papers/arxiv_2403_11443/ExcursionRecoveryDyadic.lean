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

public import PaperLib.Statistics.Sequential.WaldIdentity
public import Papers.arxiv_2403_11443.ExcursionMoments
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2403_11443.RegimeBounds
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Independence

/-!
# Dyadic Poisson-Increment Stopping and Fixed-Overshoot Recovery Time

This module establishes the dyadic Poisson-increment Wald stopping infrastructure and the
fixed-overshoot below-line recovery time analysis (`𝔼[B_y] = y / (β - lam₁)`) for Banerjee,
Erera, and Toriello (`arXiv:2403.11443v1`, Section 2.5), under standard Lean axioms:

- **Exponential tail-sum domination and counting measure helpers**: shift/sum integer-valued
  and locally finite helpers, `arrivalCount_add_shift`, `setLIntegral_comp_shiftPair`, and
  `lintegral_toENNReal_ne_top_of_exp_tail`.
- **Dyadic Poisson increments & Wald stopping identity**: `dyadicCell`, `dyadicRestrict`,
  `dyadicIncr`, `partialSumProcess_dyadicIncr`, `isStoppingTime_hittingAfter_dyadic`, and
  `integral_stoppedValue_dyadicIncr`.
- **Fixed-overshoot recovery duration `B_y`**: `ae_excursionBelowTimeFrom_lt_top`,
  `integrable_toReal_excursionBelowTimeFrom`, and `integral_excursionBelowTimeFrom`.

## Main declarations

- `Papers.«arxiv-2403.11443».dyadicCell`, `Papers.«arxiv-2403.11443».dyadicRestrict`,
  `Papers.«arxiv-2403.11443».dyadicIncr`,
  `Papers.«arxiv-2403.11443».integral_stoppedValue_dyadicIncr`.
- `Papers.«arxiv-2403.11443».ae_excursionBelowTimeFrom_lt_top`,
  `Papers.«arxiv-2403.11443».integrable_toReal_excursionBelowTimeFrom`,
  `Papers.«arxiv-2403.11443».integral_excursionBelowTimeFrom`.

## Source correspondence

- `_main.tex` (`arXiv:2403.11443v1`), Section 2.5 (lines 432–443).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2403_11443

/-! ### 1. Exponential Tail-Sum Domination and Counting Measure Helpers -/

private theorem summable_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℕ ↦ Real.exp (-c * (k : ℝ))) := by
  have hpow : (fun k : ℕ ↦ Real.exp (-c * (k : ℝ))) = fun k : ℕ ↦ (Real.exp (-c)) ^ k := by
    ext k; rw [← Real.exp_nat_mul]; ring_nf
  rw [hpow]
  exact summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))

private theorem summable_add_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) (d : ℕ) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + (d : ℝ)) * Real.exp (-c * (k : ℝ))) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((summable_exp_neg_mul (half_pos hc)).mul_left ((2 / c) * Real.exp ((c / 2) * (d : ℝ))))
  have h1 : (c / 2) * ((k : ℝ) + (d : ℝ)) ≤ Real.exp ((c / 2) * ((k : ℝ) + (d : ℝ))) := by
    linarith [Real.add_one_le_exp ((c / 2) * ((k : ℝ) + (d : ℝ)))]
  have hlin : (k : ℝ) + (d : ℝ) ≤ (2 / c) * Real.exp ((c / 2) * ((k : ℝ) + (d : ℝ))) := by
    calc (k : ℝ) + (d : ℝ) = (2 / c) * ((c / 2) * ((k : ℝ) + (d : ℝ))) := by
          field_simp [hc.ne']
      _ ≤ (2 / c) * Real.exp ((c / 2) * ((k : ℝ) + (d : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  calc ((k : ℝ) + (d : ℝ)) * Real.exp (-c * (k : ℝ))
      ≤ ((2 / c) * Real.exp ((c / 2) * ((k : ℝ) + (d : ℝ)))) * Real.exp (-c * (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
    _ = ((2 / c) * Real.exp ((c / 2) * (d : ℝ))) * Real.exp (-(c / 2) * (k : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add, mul_add]; congr 2; ring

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

/-- Sum of two locally finite measures on `ℝ≥0` is locally finite. -/
theorem isLocallyFiniteMeasure_add' (μ₁ μ₂ : Measure ℝ≥0)
    [IsLocallyFiniteMeasure μ₁] [IsLocallyFiniteMeasure μ₂] :
    IsLocallyFiniteMeasure (μ₁ + μ₂) :=
  ⟨fun x ↦ ⟨Set.Iic (x + 1), Iic_mem_nhds (lt_add_one x),
    ENNReal.add_lt_top.mpr ⟨measure_Iic_lt_top, measure_Iic_lt_top⟩⟩⟩

/-- Sum of two integer-valued measures on `ℝ≥0` is integer-valued. -/
theorem isIntegerValued_add' {μ₁ μ₂ : Measure ℝ≥0}
    (hint₁ : μ₁.IsIntegerValued) (hint₂ : μ₂.IsIntegerValued) :
    (μ₁ + μ₂).IsIntegerValued := by
  rw [Measure.isIntegerValued_def]; intro A hA hfin
  simp only [FunLike.coe_add, Pi.add_apply] at hfin ⊢
  obtain ⟨n₁, hn₁⟩ := hint₁.exists_eq_natCast hA (lt_of_le_of_lt le_self_add hfin)
  obtain ⟨n₂, hn₂⟩ := hint₂.exists_eq_natCast hA (lt_of_le_of_lt le_add_self hfin)
  exact ⟨n₁ + n₂, by rw [hn₁, hn₂, Nat.cast_add]⟩

/-- Additive decomposition of `arrivalCount` at `a + b` via `shiftMeasure`. -/
theorem arrivalCount_add_shift {μ : Measure ℝ≥0} [IsLocallyFiniteMeasure μ]
    (hint : μ.IsIntegerValued) (a b : ℝ≥0) :
    arrivalCount μ (a + b) = arrivalCount μ a + arrivalCount (shiftMeasure μ a) b := by
  have _ := isLocallyFiniteMeasure_shift' μ a; have hs := isIntegerValued_shift' hint a
  have hsplit : Set.Ioc 0 (a + b) = Set.Ioc 0 a ∪ Set.Ioc a (a + b) :=
    (Set.Ioc_union_Ioc_eq_Ioc (bot_le : (0 : ℝ≥0) ≤ a) (le_add_of_nonneg_right b.coe_nonneg)).symm
  exact_mod_cast (by
    rw [Nat.cast_add, natCast_arrivalCount_eq hint (a + b), natCast_arrivalCount_eq hint a,
      natCast_arrivalCount_eq hs b, shiftMeasure_Ioc, zero_add, add_comm b a, hsplit,
      measure_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc] :
    (arrivalCount μ (a + b) : ℝ≥0∞) =
      ((arrivalCount μ a + arrivalCount (shiftMeasure μ a) b : ℕ) : ℝ≥0∞))

/-- Zero measure on `(a, b]` when `arrivalCount μ b = arrivalCount μ a`. -/
theorem arrivalCount_Ioc_zero_of_eq {μ : Measure ℝ≥0} [IsLocallyFiniteMeasure μ]
    (hint : μ.IsIntegerValued) {a b : ℝ≥0} (hab : a ≤ b)
    (heq : arrivalCount μ b = arrivalCount μ a) : μ (Set.Ioc a b) = 0 := by
  have hsplit : Set.Ioc 0 b = Set.Ioc 0 a ∪ Set.Ioc a b :=
    (Set.Ioc_union_Ioc_eq_Ioc (bot_le : (0 : ℝ≥0) ≤ a) hab).symm
  have h1 : (arrivalCount μ b : ℝ≥0∞) = arrivalCount μ a := congrArg Nat.cast heq
  rw [natCast_arrivalCount_eq hint b, natCast_arrivalCount_eq hint a, hsplit,
    measure_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc, add_comm] at h1
  have hsub := ENNReal.eq_sub_of_add_eq
    (lt_of_le_of_lt (measure_mono Set.Ioc_subset_Iic_self) measure_Iic_lt_top).ne h1
  rwa [tsub_self] at hsub

/-- Arrival count of `μ₁ + μ₂` equals the sum of individual arrival counts. -/
theorem arrivalCount_sum_eq' {μ₁ μ₂ : Measure ℝ≥0} [IsLocallyFiniteMeasure μ₁]
    [IsLocallyFiniteMeasure μ₂] (hint₁ : μ₁.IsIntegerValued) (hint₂ : μ₂.IsIntegerValued)
    (t : ℝ≥0) : arrivalCount μ₁ t + arrivalCount μ₂ t = arrivalCount (μ₁ + μ₂) t := by
  have _ := isLocallyFiniteMeasure_add' μ₁ μ₂
  exact_mod_cast (by
    rw [Nat.cast_add, natCast_arrivalCount_eq hint₁ t, natCast_arrivalCount_eq hint₂ t,
      natCast_arrivalCount_eq (isIntegerValued_add' hint₁ hint₂) t]; rfl :
    ((arrivalCount μ₁ t + arrivalCount μ₂ t : ℕ) : ℝ≥0∞) = (arrivalCount (μ₁ + μ₂) t : ℝ≥0∞))

/-- Measurability of `arrivalCount · t` on `Measure ℝ≥0`. -/
theorem measurable_arrivalCount' (t : ℝ≥0) :
    Measurable (fun μ : Measure ℝ≥0 ↦ arrivalCount μ t) :=
  ((Measure.measurable_coe (measurableSet_Ioc (a := (0 : ℝ≥0)) (b := t))).comp
    measurable_id).ennreal_toNNReal.nat_floor

private theorem measurable_restrict_nnreal' {s : Set ℝ≥0} (hs : MeasurableSet s) :
    Measurable (fun μ : Measure ℝ≥0 ↦ μ.restrict s) :=
  Measure.measurable_measure.mpr fun _ hA ↦ by
    simpa only [Measure.restrict_apply hA] using Measure.measurable_coe (hA.inter hs)

/-- Measurability of `shiftMeasure · a` on `Measure ℝ≥0`. -/
theorem measurable_shiftMeasure' (a : ℝ≥0) :
    Measurable (fun μ : Measure ℝ≥0 ↦ shiftMeasure μ a) := by
  rw [show (fun μ : Measure ℝ≥0 ↦ shiftMeasure μ a) =
      fun μ ↦ (μ.restrict (Set.Ioi a)).map (fun x : ℝ≥0 ↦ x - a) by ext μ; rw [shiftMeasure_def]]
  exact (Measure.measurable_map _ (measurable_id.sub_const a)).comp
    (measurable_restrict_nnreal' measurableSet_Ioi)

/-- Shift invariance of `canonicalTwoClassMeasure`. -/
theorem hasLaw_shiftPair' (lam₁ lam₂ a : ℝ≥0) :
    HasLaw (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ (shiftMeasure ω.1 a, shiftMeasure ω.2 a))
      (canonicalTwoClassMeasure lam₁ lam₂) (canonicalTwoClassMeasure lam₁ lam₂) :=
  hasLaw_pair_canonicalTwoClass
    (isPoissonRandomMeasure_shiftMeasure (isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂) a)
    (isPoissonRandomMeasure_shiftMeasure (isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂) a)
    ((indepFun_canonicalTwoClass lam₁ lam₂).comp
      (measurable_shiftMeasure' a) (measurable_shiftMeasure' a))

/-- Superposition `ω.1 + ω.2` under `canonicalTwoClassMeasure` is Poisson with sum rate. -/
theorem isPoissonRandomMeasure_add' (lam₁ lam₂ : ℝ≥0) :
    IsPoissonRandomMeasure (canonicalTwoClassMeasure lam₁ lam₂)
      (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ ω.1 + ω.2)
      (((lam₁ + lam₂ : ℝ≥0) : ℝ≥0∞) • nnvolume) := by
  have hP₁ := isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂
  have hP₂ := isPoissonRandomMeasure_snd_canonicalTwoClass lam₁ lam₂
  let _ := nnvolume.isLocallyFiniteMeasure_smul (c := (lam₁ : ℝ≥0∞)) ENNReal.coe_ne_top
  let _ := nnvolume.isLocallyFiniteMeasure_smul (c := (lam₂ : ℝ≥0∞)) ENNReal.coe_ne_top
  have hindFin : iIndepFun (fun b : Fin 2 ↦ ![Prod.fst, Prod.snd] b)
      (canonicalTwoClassMeasure lam₁ lam₂) := by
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
  simpa [Fin.sum_univ_two, add_smul, ENNReal.coe_add] using isPoissonRandomMeasure_finsetSum
    (s := (Finset.univ : Finset (Fin 2))) (N := fun b : Fin 2 ↦ ![Prod.fst, Prod.snd] b)
    (Λ := fun b : Fin 2 ↦ ((![lam₁, lam₂] b : ℝ≥0) : ℝ≥0∞) • nnvolume)
    (fun b _ ↦ by fin_cases b <;> [simpa using hP₁; simpa using hP₂])
    (hindFin.precomp Subtype.val_injective)

/-- Right-continuity (local constancy on `[u, u + δ]`) of `arrivalCount`. -/
theorem exists_right_const_count' {μ : Measure ℝ≥0} [IsLocallyFiniteMeasure μ]
    (hint : μ.IsIntegerValued) (u : ℝ≥0) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ t ∈ Set.Icc u (u + δ), arrivalCount μ t = arrivalCount μ u := by
  let S : ℕ → Set ℝ≥0 := fun n ↦ Set.Ioc u (u + 1 / ((n : ℝ≥0) + 1))
  have hanti : Antitone S := fun _ _ hmn ↦ Set.Ioc_subset_Ioc_right
    (add_le_add_right (one_div_le_one_div_of_le (by positivity) (by gcongr)) u)
  have hinter : (⋂ n, S n) = ∅ := by
    ext z; simp only [S, Set.mem_iInter, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false,
      not_forall]
    by_cases huz : u < z
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (NNReal.coe_lt_coe.mpr huz))
      exact ⟨n, fun hz ↦ by
        have : (z : ℝ) ≤ (u : ℝ) + 1 / ((n : ℝ) + 1) := by exact_mod_cast hz.2
        linarith⟩
    · exact ⟨0, fun hz ↦ huz hz.1⟩
  have htend := tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Ioc.nullMeasurableSet)
    hanti ⟨0, (measure_mono (μ := μ) Set.Ioc_subset_Iic_self).trans_lt measure_Iic_lt_top |>.ne⟩
  rw [hinter, measure_empty] at htend
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp htend) (1 / 2) (by norm_num)
  obtain ⟨m, hm⟩ := hint.exists_eq_natCast measurableSet_Ioc ((hN N le_rfl).trans_lt (by norm_num))
  have hm0 : m = 0 := by
    by_contra hne
    exact ((hm ▸ Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hne)).trans (hN N le_rfl)).not_gt
      (by norm_num)
  refine ⟨1 / ((N : ℝ≥0) + 1), by positivity, fun t ht ↦ ?_⟩
  have hIoc0 : μ (Set.Ioc u t) = 0 := le_antisymm
    ((measure_mono (Set.Ioc_subset_Ioc_right ht.2)).trans (hm.trans (by simp [hm0])).le) bot_le
  have hsplit : Set.Ioc 0 t = Set.Ioc 0 u ∪ Set.Ioc u t :=
    (Set.Ioc_union_Ioc_eq_Ioc (bot_le : (0 : ℝ≥0) ≤ u) ht.1).symm
  exact_mod_cast (by
    rw [natCast_arrivalCount_eq hint t, natCast_arrivalCount_eq hint u, hsplit,
      measure_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc, hIoc0, add_zero] :
    (arrivalCount μ t : ℝ≥0∞) = (arrivalCount μ u : ℝ≥0∞))

/-- Finiteness of `lintegral` of exponentially decaying tail-weighted indicators. -/
theorem lintegral_tsum_indicator_add_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet (E k))
    {K₀ : ℕ} {c : ℝ} (hc : 0 < c) (htail : ∀ k ≥ K₀, P.real (E k) ≤ Real.exp (-c * (k : ℝ)))
    (d : ℕ) :
    ∫⁻ ω, (∑' k : ℕ, (E k).indicator (fun _ ↦ ((k + d : ℕ) : ℝ≥0∞)) ω) ∂P < ⊤ := by
  rw [lintegral_tsum (fun k ↦ (measurable_const.indicator (hE k)).aemeasurable)]
  let b : ℕ → ℝ := fun k ↦ if k < K₀ then ((k + d : ℕ) : ℝ) else
    ((k + d : ℕ) : ℝ) * Real.exp (-c * (k : ℝ))
  have hsumm : Summable b := by
    rw [← summable_nat_add_iff K₀]
    refine ((summable_nat_add_iff K₀).mpr (summable_add_mul_exp_neg_mul hc d)).congr fun m ↦ ?_
    dsimp [b]; rw [ite_eq_right (not_lt.mpr (by omega))]; push_cast; rfl
  refine lt_of_le_of_lt (tsum_le_tsum (fun k ↦ ?_))
    ((ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by dsimp [b]; split_ifs <;> positivity)
      hsumm) ▸ ENNReal.ofReal_lt_top)
  rw [lintegral_indicator_const (hE k), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_toReal (measure_ne_top P (E k)), ← measureReal_def,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  dsimp only [b]; split_ifs with hk
  · refine mul_le_of_le_one_right (Nat.cast_nonneg _) ?_
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  · exact mul_le_mul_of_nonneg_left (htail k (not_lt.mp hk)) (Nat.cast_nonneg _)

/-- Product factorization for `lintegral` of shifted pairs on `Ioc 0 a`-restricted events. -/
theorem setLIntegral_comp_shiftPair {lam₁ lam₂ : ℝ≥0} (a : ℝ≥0)
    {U : Set (Measure ℝ≥0 × Measure ℝ≥0)} (hU : MeasurableSet U)
    {f : Measure ℝ≥0 × Measure ℝ≥0 → ℝ≥0∞} (hf : Measurable f) :
    let P := canonicalTwoClassMeasure lam₁ lam₂
    let R := fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
      (ω.1.restrict (Set.Ioc 0 a), ω.2.restrict (Set.Ioc 0 a))
    ∫⁻ ω in R ⁻¹' U, f (shiftMeasure ω.1 a, shiftMeasure ω.2 a) ∂P =
      P (R ⁻¹' U) * ∫⁻ q, f q ∂P := by
  intro P R
  let S := fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ (shiftMeasure ω.1 a, shiftMeasure ω.2 a)
  have hR_meas : Measurable R :=
    ((measurable_restrict_nnreal' measurableSet_Ioc).comp measurable_fst).prodMk
      ((measurable_restrict_nnreal' measurableSet_Ioc).comp measurable_snd)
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
  let G : (Measure ℝ≥0 × Measure ℝ≥0) × (Measure ℝ≥0 × Measure ℝ≥0) → ℝ≥0∞ :=
    fun z ↦ (U ×ˢ Set.univ).indicator (fun w ↦ f w.2) z
  have hG_meas : Measurable G := (hf.comp measurable_snd).indicator (hU.prod MeasurableSet.univ)
  rw [← lintegral_indicator (hU.preimage hR_meas),
    show (R ⁻¹' U).indicator (fun ω ↦ f (S ω)) = fun ω ↦ G (R ω, S ω) by
      ext ω; by_cases hω : R ω ∈ U <;> simp [G, hω],
    ← lintegral_map hG_meas (hR_meas.prodMk hS_meas), hmap_RS,
    lintegral_prod _ hG_meas.aemeasurable]
  have hslice : ∀ p : Measure ℝ≥0 × Measure ℝ≥0,
      ∫⁻ q : Measure ℝ≥0 × Measure ℝ≥0, G (p, q) ∂P =
        U.indicator (fun _ ↦ ∫⁻ q, f q ∂P) p := by
    intro p; by_cases hp : p ∈ U
    · simp [G, Set.indicator_of_mem hp, Set.mk_mem_prod hp (Set.mem_univ _)]
    · have hnot : ∀ q : Measure ℝ≥0 × Measure ℝ≥0, (p, q) ∉ U ×ˢ Set.univ := fun q h ↦ hp h.1
      simp [G, hp, hnot]
  simp_rw [hslice]
  rw [lintegral_indicator_const hU, Measure.map_apply hR_meas hU, mul_comm]

/-- Exact `lintegral` of `arrivalCount` for a homogeneous Poisson random measure. -/
theorem lintegral_arrivalCount_eq' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℝ≥0} {r : ℝ≥0}
    (hM : IsPoissonRandomMeasure P M ((r : ℝ≥0∞) • nnvolume)) (u : ℝ≥0) :
    ∫⁻ ω, (arrivalCount (M ω) u : ℝ≥0∞) ∂P = ENNReal.ofReal ((r : ℝ) * (u : ℝ)) := by
  have hint := integrable_arrivalCount hM u
  have hlaw := (hasLaw_arrivalCount hM u).integral_comp (f := (Nat.cast : ℕ → ℝ))
    Measurable.of_discrete.aestronglyMeasurable
  rw [integral_natCast_poissonMeasure, NNReal.coe_mul] at hlaw
  rw [show (fun ω ↦ (arrivalCount (M ω) u : ℝ≥0∞)) =
      fun ω ↦ ENNReal.ofReal (arrivalCount (M ω) u : ℝ) by ext; simp,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)]
  exact congrArg ENNReal.ofReal hlaw

/-- Finiteness of `lintegral` of `ENat.toENNReal (τ ω)` under exponential tail decay. -/
theorem lintegral_toENNReal_ne_top_of_exp_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → WithTop ℕ} (hτ : Measurable τ)
    {K₀ : ℕ} {c : ℝ} (hc : 0 < c)
    (htail : ∀ k ≥ K₀, P {ω | (k : WithTop ℕ) < τ ω} ≤ ENNReal.ofReal (Real.exp (-c * (k : ℝ)))) :
    ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤ := by
  rw [lintegral_toENNReal_eq_tsum_measure_gt P hτ]
  let b : ℕ → ℝ := fun k ↦ if k < K₀ then 1 else Real.exp (-c * (k : ℝ))
  have hsumm : Summable b := by
    rw [← summable_nat_add_iff K₀]
    refine ((summable_nat_add_iff K₀).mpr (summable_exp_neg_mul hc)).congr fun m ↦ ?_
    dsimp [b]; rw [ite_eq_right (not_lt.mpr (by omega))]
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((tsum_le_tsum fun k ↦ ?_).trans
    (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by dsimp [b]; split_ifs <;> positivity) hsumm).symm.le)
  dsimp only [b]; split_ifs with hk
  · simpa using prob_le_one
  · exact htail k (not_lt.mp hk)

private theorem tendsto_one_div_two_pow :
    Tendsto (fun n : ℕ ↦ ((1 / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
  simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 : ℝ) / 2 < 1)

/-- Existence of `N` such that `1 / 2 ^ n < δ` for all `n ≥ N`. -/
theorem one_div_two_pow_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ((1 / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) < δ := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 : (N : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.add_le_add_right hn 1).trans (Nat.lt_pow_self (n := n) (by decide : 1 < 2))
  simpa using (one_div_le_one_div_of_le (by positivity) h1).trans_lt hN

/-- Convergence of dyadic cell right-endpoint approximations to `a`. -/
theorem tendsto_squeeze_dyadic_cell {f : ℕ → ℝ} {a : ℝ}
    (N : ℕ) (h_ev : ∀ n ≥ N, a ≤ f n ∧ f n < a + ((1 / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ)) :
    Tendsto f atTop (𝓝 a) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using tendsto_const_nhds.add tendsto_one_div_two_pow)
    (eventually_atTop.mpr ⟨N, fun n hn ↦ (h_ev n hn).1⟩)
    (eventually_atTop.mpr ⟨N, fun n hn ↦ (h_ev n hn).2.le⟩)

/-! ### 2. Dyadic Poisson Increments and Wald Stopping Identity -/

/-- Half-open dyadic interval `(k * h, (k + 1) * h]` on `ℝ≥0`. -/
noncomputable def dyadicCell (h : ℝ≥0) (k : ℕ) : Set ℝ≥0 :=
  Set.Ioc ((k : ℝ≥0) * h) (((k + 1 : ℕ) : ℝ≥0) * h)

/-- Definitional unfolding of `dyadicCell`. -/
theorem dyadicCell_def (h : ℝ≥0) (k : ℕ) :
    dyadicCell h k = Set.Ioc ((k : ℝ≥0) * h) (((k + 1 : ℕ) : ℝ≥0) * h) := by rfl

/-- Measure `M ω` restricted to the `k`-th dyadic cell of width `h`. -/
noncomputable def dyadicRestrict {Ω : Type*} (M : Ω → Measure ℝ≥0)
    (h : ℝ≥0) (k : ℕ) (ω : Ω) : Measure ℝ≥0 :=
  (M ω).restrict (dyadicCell h k)

/-- Integer-valued increment count of `M ω` on the `k`-th dyadic cell of width `h`. -/
noncomputable def dyadicIncr {Ω : Type*} (M : Ω → Measure ℝ≥0)
    (h : ℝ≥0) (k : ℕ) (ω : Ω) : ℝ :=
  (⌊(M ω (dyadicCell h k)).toNNReal⌋₊ : ℝ)

/-- Definitional unfolding of `dyadicIncr`. -/
theorem dyadicIncr_def {Ω : Type*} (M : Ω → Measure ℝ≥0)
    (h : ℝ≥0) (k : ℕ) (ω : Ω) :
    dyadicIncr M h k ω = (⌊(M ω (dyadicCell h k)).toNNReal⌋₊ : ℝ) := by rfl

/-- Measurability of `dyadicRestrict M h k`. -/
theorem measurable_dyadicRestrict {Ω : Type*} [MeasurableSpace Ω] {M : Ω → Measure ℝ≥0}
    (hM : Measurable M) (h : ℝ≥0) (k : ℕ) : Measurable (dyadicRestrict M h k) :=
  (measurable_restrict_nnreal' measurableSet_Ioc).comp hM

/-- Partial sums of `dyadicIncr M h` equal `arrivalCount (M ω) (m * h)`. -/
theorem partialSumProcess_dyadicIncr {Ω : Type*} {M : Ω → Measure ℝ≥0} {ω : Ω}
    [IsLocallyFiniteMeasure (M ω)] (hint : (M ω).IsIntegerValued) (h : ℝ≥0) (m : ℕ) :
    partialSumProcess (dyadicIncr M h) m ω = (arrivalCount (M ω) ((m : ℝ≥0) * h) : ℝ) := by
  induction m with
  | zero => simp [arrivalCount_zero]
  | succ m ih =>
    rw [partialSumProcess_succ, ih]
    have hab : (m : ℝ≥0) * h ≤ ((m + 1 : ℕ) : ℝ≥0) * h := by gcongr; exact Nat.le_succ m
    have h1 : M ω (Set.Ioc 0 ((m : ℝ≥0) * h)) < ∞ :=
      lt_of_le_of_lt (measure_mono Set.Ioc_subset_Iic_self) measure_Iic_lt_top
    have h2 : M ω (dyadicCell h m) < ∞ :=
      lt_of_le_of_lt (measure_mono Set.Ioc_subset_Iic_self) measure_Iic_lt_top
    obtain ⟨n₁, hn₁⟩ := hint.exists_eq_natCast measurableSet_Ioc h1
    obtain ⟨n₂, hn₂⟩ := hint.exists_eq_natCast measurableSet_Ioc h2
    have hsum : M ω (Set.Ioc 0 (((m + 1 : ℕ) : ℝ≥0) * h)) = ((n₁ + n₂ : ℕ) : ℝ≥0∞) := by
      rw [(Set.Ioc_union_Ioc_eq_Ioc (by positivity : (0 : ℝ≥0) ≤ (m : ℝ≥0) * h) hab).symm,
        measure_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc, hn₁, hn₂, Nat.cast_add]
    have hnat : arrivalCount (M ω) (((m + 1 : ℕ) : ℝ≥0) * h) =
        arrivalCount (M ω) ((m : ℝ≥0) * h) + ⌊(M ω (dyadicCell h m)).toNNReal⌋₊ := by
      simp only [arrivalCount_def, dyadicCell_def, hsum, hn₁, hn₂, ENNReal.toNNReal_natCast,
        Nat.floor_natCast]
    rw [dyadicIncr_def]; push_cast; exact_mod_cast hnat.symm

/-- First hitting time of `f (partialSumProcess (dyadicIncr M h) m) m` is a stopping time. -/
theorem isStoppingTime_hittingAfter_dyadic {Ω : Type*} [MeasurableSpace Ω]
    {M : Ω → Measure ℝ≥0} (hM : Measurable M) (h : ℝ≥0) {f : ℝ → ℕ → ℝ}
    (hf : ∀ m, Measurable (fun x ↦ f x m)) {s : Set ℝ} (hs : MeasurableSet s) (m₀ : ℕ) :
    IsStoppingTime (prefixFiltration (dyadicRestrict M h) (measurable_dyadicRestrict hM h))
      (hittingAfter (fun m ω ↦ f (partialSumProcess (dyadicIncr M h) m ω) m) s m₀) := by
  refine Adapted.isStoppingTime_hittingAfter (StronglyAdapted.adapted fun m ↦ ?_) hs
  have hsum : StronglyAdapted (prefixFiltration (dyadicRestrict M h)
      (measurable_dyadicRestrict hM h)) (partialSumProcess (dyadicIncr M h)) := by
    refine stronglyAdapted_partialSumProcess fun k ↦ ?_
    have hcomp : dyadicIncr M h k =
        (fun μ : Measure ℝ≥0 ↦ (⌊(μ (dyadicCell h k)).toNNReal⌋₊ : ℝ)) ∘ dyadicRestrict M h k := by
      ext ω; simp [dyadicIncr, dyadicRestrict, Measure.restrict_apply_self]
    rw [hcomp]
    exact ((Measurable.of_discrete.comp ((Measure.measurable_coe measurableSet_Ioc).ennreal_toNNReal
      |>.nat_floor)).comp (measurable_prefixFiltration_succ _ _ k)).stronglyMeasurable
  exact (hf m).stronglyMeasurable.comp_measurable (hsum m).measurable

/-- Wald stopping identity for stopped dyadic Poisson-increment partial sums. -/
theorem integral_stoppedValue_dyadicIncr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℝ≥0} {r : ℝ≥0}
    (hM : IsPoissonRandomMeasure P M ((r : ℝ≥0∞) • nnvolume)) (h : ℝ≥0) {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime (prefixFiltration (dyadicRestrict M h)
      (measurable_dyadicRestrict hM.measurable h)) τ)
    (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤) :
    Integrable (fun ω ↦ ((τ ω).untopA : ℝ)) P ∧
      ∫ ω, ((τ ω).untopA : ℝ) ∂P = (∫⁻ ω, ENat.toENNReal (τ ω) ∂P).toReal ∧
      Integrable (stoppedValue (partialSumProcess (dyadicIncr M h)) τ) P ∧
      ∫ ω, stoppedValue (partialSumProcess (dyadicIncr M h)) τ ω ∂P =
        ((r : ℝ) * (h : ℝ)) * ∫ ω, ((τ ω).untopA : ℝ) ∂P := by
  have hprob := hM.isProbabilityMeasure
  let hR_meas := measurable_dyadicRestrict hM.measurable h
  let ℱ := prefixFiltration (dyadicRestrict M h) hR_meas
  have hτ_ae : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := hτ.ae_ne_top_of_lintegral_toENNReal_ne_top hτ_int
  have hae_eq : (fun ω ↦ (ENat.toENNReal (τ ω)).toReal) =ᵐ[P] fun ω ↦ ((τ ω).untopA : ℝ) :=
    hτ_ae.mono fun ω hfin ↦ by
      lift τ ω to ℕ using hfin with k hk
      change (ENat.toENNReal (k : ℕ∞)).toReal = (k : ℝ)
      rw [ENat.toENNReal_coe, ENNReal.toReal_natCast]
  have huntop_int : Integrable (fun ω ↦ ((τ ω).untopA : ℝ)) P :=
    (integrable_toReal_of_lintegral_ne_top
      ((Measurable.of_discrete).comp hτ.measurable').aemeasurable hτ_int).congr hae_eq
  have huntop_eq : ∫ ω, ((τ ω).untopA : ℝ) ∂P = (∫⁻ ω, ENat.toENNReal (τ ω) ∂P).toReal := by
    rw [integral_congr_ae hae_eq.symm]
    refine integral_toReal ((Measurable.of_discrete).comp hτ.measurable').aemeasurable
      (hτ_ae.mono fun ω hfin ↦ ?_)
    lift τ ω to ℕ using hfin with k
    change ENat.toENNReal (k : ℕ∞) < ⊤
    rw [ENat.toENNReal_coe]
    exact ENNReal.natCast_lt_top k
  have hdisj : Pairwise (fun j k ↦ Disjoint (dyadicCell h j) (dyadicCell h k)) := fun j k hne ↦ by
    simp only [dyadicCell_def]
    exact hne.lt_or_gt.elim
      (fun hjk ↦ Set.Ioc_disjoint_Ioc_of_le (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.succ_le_of_lt hjk)) bot_le))
      (fun hkj ↦ (Set.Ioc_disjoint_Ioc_of_le (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.succ_le_of_lt hkj)) bot_le)).symm)
  let f : ℕ → Measure ℝ≥0 → ℝ := fun _ μ ↦ (⌊(μ (dyadicCell h 0)).toNNReal⌋₊ : ℝ)
  have hf (k : ℕ) : Measurable (fun μ : Measure ℝ≥0 ↦ (⌊(μ (dyadicCell h k)).toNNReal⌋₊ : ℝ)) :=
    Measurable.of_discrete.comp
      ((Measure.measurable_coe measurableSet_Ioc).ennreal_toNNReal.nat_floor)
  have hcomp (k : ℕ) : dyadicIncr M h k =
      (fun μ : Measure ℝ≥0 ↦ (⌊(μ (dyadicCell h k)).toNNReal⌋₊ : ℝ)) ∘ dyadicRestrict M h k := by
    ext ω; simp [dyadicIncr, dyadicRestrict, Measure.restrict_apply_self]
  have hX_meas (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (dyadicIncr M h k) := by
    rw [hcomp k]
    exact ((hf k).comp (measurable_prefixFiltration_succ _ hR_meas k)).stronglyMeasurable
  have hindep (k : ℕ) : Indep (ℱ k) (MeasurableSpace.comap (dyadicIncr M h k) inferInstance) P := by
    refine indep_of_indep_of_le_right
      ((hM.iIndepFun_restrict (fun _ ↦ measurableSet_Ioc) hdisj).indep_prefixFiltration hR_meas k)
      ?_
    rw [hcomp k, ← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono (hf k).comap_le
  have hsub_len (k : ℕ) : (((k + 1 : ℕ) : ℝ≥0) * h) - ((k : ℝ≥0) * h) = h := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) h.coe_nonneg)]
    push_cast; ring
  have hlaw_nat (k : ℕ) :
      HasLaw (fun ω ↦ ⌊(M ω (dyadicCell h k)).toNNReal⌋₊) (poissonMeasure (r * h)) P := by
    have hl := hM.hasLaw_nat_count_Ioc_smul_nnvolume ((k : ℝ≥0) * h) (((k + 1 : ℕ) : ℝ≥0) * h)
    rwa [hsub_len k] at hl
  have hlaw_R (k : ℕ) :
      HasLaw (dyadicIncr M h k) ((poissonMeasure (r * h)).map (Nat.cast : ℕ → ℝ)) P := by
    rw [show dyadicIncr M h k = (Nat.cast : ℕ → ℝ) ∘ fun ω ↦ ⌊(M ω (dyadicCell h k)).toNNReal⌋₊
      from funext fun ω ↦ by rw [dyadicIncr_def]; rfl]
    exact (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
      HasLaw (Nat.cast : ℕ → ℝ) ((poissonMeasure (r * h)).map (Nat.cast : ℕ → ℝ))
        (poissonMeasure (r * h))).comp (hlaw_nat k)
  have hident (k : ℕ) : IdentDistrib (dyadicIncr M h k) (dyadicIncr M h 0) P P :=
    ⟨(hlaw_R k).aemeasurable, (hlaw_R 0).aemeasurable, by rw [(hlaw_R k).map_eq, (hlaw_R 0).map_eq]⟩
  have hX0_int : Integrable (dyadicIncr M h 0) P := by
    have heq0 : dyadicIncr M h 0 = fun ω ↦ (arrivalCount (M ω) h : ℝ) := by
      ext ω; simp [dyadicIncr, dyadicCell, arrivalCount_def]
    rw [heq0]; exact integrable_arrivalCount hM h
  have hX0_eq : ∫ ω, dyadicIncr M h 0 ω ∂P = (r : ℝ) * (h : ℝ) := by
    change ∫ ω, ((Nat.cast : ℕ → ℝ) ∘ fun ω ↦ ⌊(M ω (dyadicCell h 0)).toNNReal⌋₊) ω ∂P = _
    rw [(hlaw_nat 0).integral_comp Measurable.of_discrete.aestronglyMeasurable,
      integral_natCast_poissonMeasure, NNReal.coe_mul]
  refine ⟨huntop_int, huntop_eq,
    integrable_stoppedValue_partialSumProcess_of_indep hX_meas hindep hident hX0_int hτ hτ_int, ?_⟩
  rw [integral_stoppedValue_partialSumProcess_of_indep hX_meas hindep hident hX0_int hτ hτ_int,
    hX0_eq, huntop_eq]

/-- Floor dyadic cell properties prior to a finite `hittingAfter` stopping time. -/
theorem dyadic_floor_mem {Ω : Type*} {D : ℕ → Ω → ℝ} {s : Set ℝ} {m₀ n : ℕ} {ω : Ω}
    (hσ_ne : hittingAfter D s m₀ ω ≠ ⊤)
    (ht2 : 2 ≤ ((hittingAfter D s m₀ ω).untopA : ℝ) * ((1 / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ))
    (hm₀ : m₀ ≤ (⌊((hittingAfter D s m₀ ω).untopA : ℝ) *
      ((1 / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ)⌋₊ - 1) * 2 ^ n) :
    let h : ℝ≥0 := 1 / (2 : ℝ≥0) ^ n
    let T : ℝ := ((hittingAfter D s m₀ ω).untopA : ℝ) * (h : ℝ)
    let M : ℕ := ⌊T⌋₊ - 1
    1 ≤ M ∧ (M : ℝ) < T ∧ T < ((M + 2 : ℕ) : ℝ) ∧
      ((hittingAfter D s m₀ ω).untopA : ℝ≥0) * h ≤ ((M + 2 : ℕ) : ℝ≥0) ∧
      ((M * 2 ^ n : ℕ) : ℝ≥0) * h = (M : ℝ≥0) ∧ D (M * 2 ^ n) ω ∉ s := by
  intro h T M
  have hfloor2 : 2 ≤ ⌊T⌋₊ := Nat.le_floor ht2
  have hM1 : 1 ≤ M := by omega
  have hM_lt : (M : ℝ) < T := by
    have h1 : ((M + 1 : ℕ) : ℝ) ≤ T := (Nat.sub_add_cancel (by omega : 1 ≤ ⌊T⌋₊)) ▸
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) h.coe_nonneg)
    push_cast at h1; linarith
  have hT_lt : T < ((M + 2 : ℕ) : ℝ) := by
    have h2 : ⌊T⌋₊ + 1 = M + 2 := by omega
    have hlt := Nat.lt_floor_add_one T; rw [← Nat.cast_one, ← Nat.cast_add, h2] at hlt; exact hlt
  have ht_le : ((hittingAfter D s m₀ ω).untopA : ℝ≥0) * h ≤ ((M + 2 : ℕ) : ℝ≥0) := by
    rw [← NNReal.coe_le_coe]; exact hT_lt.le
  have hmul : ((M * 2 ^ n : ℕ) : ℝ≥0) * h = (M : ℝ≥0) := by
    apply NNReal.coe_injective
    simp only [h, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
      NNReal.coe_ofNat, NNReal.coe_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  have hlt_σ : ((M * 2 ^ n : ℕ) : WithTop ℕ) < hittingAfter D s m₀ ω := by
    lift hittingAfter D s m₀ ω to ℕ using hσ_ne with k hk
    change ((M * 2 ^ n : ℕ) : WithTop ℕ) < (k : WithTop ℕ)
    rw [Nat.cast_lt]
    have hk_eq : (hittingAfter D s m₀ ω).untopA = k := by rw [← hk]; rfl
    have hM_lt' : (M : ℝ) < (k : ℝ) / (2 : ℝ) ^ n := by
      simpa [T, hk_eq, h, div_eq_mul_inv] using hM_lt
    rw [lt_div_iff₀ (by positivity)] at hM_lt'
    exact_mod_cast hM_lt'
  exact ⟨hM1, hM_lt, hT_lt, ht_le, hmul, notMem_of_lt_hittingAfter hlt_σ hm₀⟩

/-! ### 3. Fixed-Overshoot Below-Line Recovery Time `𝔼[B_y] = y / (β - lam₁)` -/

private theorem belowFrom_tail_prob {lam₁ lam₂ : ℝ≥0} {β y : ℝ}
    (hβ₁ : (lam₁ : ℝ) < β) (hy : 0 < y) {t : ℝ≥0}
    (ht : 2 * y / (β - (lam₁ : ℝ)) ≤ (t : ℝ)) :
    (canonicalTwoClassMeasure lam₁ lam₂).real
        {ω | β * (t : ℝ) - (arrivalCount ω.1 t : ℝ) < y} ≤
      Real.exp (-((β - (lam₁ : ℝ)) ^ 2 / (8 * β)) * (t : ℝ)) := by
  have hβ₀ : 0 < β := lam₁.coe_nonneg.trans_lt hβ₁
  have hgap : 0 < β - (lam₁ : ℝ) := sub_pos.mpr hβ₁
  have ht_pos : 0 < (t : ℝ) := lt_of_lt_of_le (div_pos (mul_pos zero_lt_two hy) hgap) ht
  let x : ℝ := (β - (lam₁ : ℝ)) * (t : ℝ) - y
  have hx_ge : (β - (lam₁ : ℝ)) / 2 * (t : ℝ) ≤ x := by
    have h1 : 2 * y ≤ (t : ℝ) * (β - (lam₁ : ℝ)) := (div_le_iff₀ hgap).mp ht
    dsimp [x]; linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (mul_pos (half_pos hgap) ht_pos) hx_ge
  let P := canonicalTwoClassMeasure lam₁ lam₂
  let S : Set ℕ := {m : ℕ | ((lam₁ * t : ℝ≥0) : ℝ) + x ≤ (m : ℝ)}
  have hsub : {ω : Measure ℝ≥0 × Measure ℝ≥0 | β * (t : ℝ) - (arrivalCount ω.1 t : ℝ) < y} ⊆
      (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ arrivalCount ω.1 t) ⁻¹' S := fun ω hω ↦ by
    change ((lam₁ * t : ℝ≥0) : ℝ) + ((β - (lam₁ : ℝ)) * (t : ℝ) - y) ≤ (arrivalCount ω.1 t : ℝ)
    rw [NNReal.coe_mul]; linarith [show β * (t : ℝ) - (arrivalCount ω.1 t : ℝ) < y from hω]
  have hpre := (hasLaw_arrivalCount (isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂) t)
    |>.measureReal_eq (p := fun m : ℕ ↦ ((lam₁ * t : ℝ≥0) : ℝ) + x ≤ (m : ℝ))
      MeasurableSet.of_discrete
  have hsum_le : ((lam₁ * t : ℝ≥0) : ℝ) + x ≤ β * (t : ℝ) := by
    rw [NNReal.coe_mul]; dsimp [x]; linarith
  have hexp_le : -x ^ 2 / (2 * (((lam₁ * t : ℝ≥0) : ℝ) + x)) ≤
      -((β - (lam₁ : ℝ)) ^ 2 / (8 * β)) * (t : ℝ) := by
    have hcalc : -(((β - (lam₁ : ℝ)) / 2 * (t : ℝ)) ^ 2) / (2 * (β * (t : ℝ))) =
        -((β - (lam₁ : ℝ)) ^ 2 / (8 * β)) * (t : ℝ) := by field_simp [hβ₀.ne', ht_pos.ne']; ring
    rw [← hcalc, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (by positivity) hx_ge 2)
      (by positivity) (by linarith)
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    (hpre.le.trans ((poissonMeasure_real_Ici_le_exp (lam₁ * t) hx_pos).trans
      (Real.exp_le_exp.mpr hexp_le)))

private theorem lintegral_excursionBelowTimeFrom_lt_top {lam₁ lam₂ : ℝ≥0} {β y : ℝ}
    (hβ₁ : (lam₁ : ℝ) < β) (hy : 0 < y)
    {g : (Measure ℝ≥0 × Measure ℝ≥0) → ℝ≥0∞} (hg_meas : Measurable g)
    (hg_ae : (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦ excursionBelowTimeFrom β y ω.1) =ᵐ[
      canonicalTwoClassMeasure lam₁ lam₂] g) :
    ∫⁻ ω, g ω ∂canonicalTwoClassMeasure lam₁ lam₂ < ⊤ := by
  let P := canonicalTwoClassMeasure lam₁ lam₂
  have hβ₀ : 0 < β := lam₁.coe_nonneg.trans_lt hβ₁
  let c : ℝ := (β - (lam₁ : ℝ)) ^ 2 / (8 * β)
  have hc : 0 < c :=
    div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hβ₁.ne')) (mul_pos (by norm_num) hβ₀)
  let K₀ : ℕ := ⌈2 * y / (β - (lam₁ : ℝ))⌉₊ + 1
  let τ : (Measure ℝ≥0 × Measure ℝ≥0) → WithTop ℕ := fun ω ↦
    if g ω = ⊤ then ⊤ else ((⌈(g ω).toReal⌉₊ : ℕ) : WithTop ℕ)
  have hτ_meas : Measurable τ := Measurable.ite (hg_meas (measurableSet_singleton ⊤))
    measurable_const (Measurable.of_discrete.comp
      ((Monotone.measurable fun _ _ h ↦ Nat.ceil_mono h).comp hg_meas.ennreal_toReal))
  have hgt_iff (k : ℕ) (ω : Measure ℝ≥0 × Measure ℝ≥0) :
      (k : WithTop ℕ) < τ ω ↔ (k : ℝ≥0∞) < g ω := by
    dsimp only [τ]; split_ifs with hgtop
    · simp [hgtop]
    · rw [Nat.cast_lt, Nat.lt_ceil]; constructor
      · intro hlt; rw [← ENNReal.ofReal_toReal hgtop, ← ENNReal.ofReal_natCast]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (Nat.cast_nonneg k) hlt)).mpr hlt
      · intro hlt; simpa [ENNReal.toReal_natCast] using ENNReal.toReal_strict_mono hgtop hlt
  have hle_τ (ω : Measure ℝ≥0 × Measure ℝ≥0) : g ω ≤ ENat.toENNReal (τ ω) := by
    dsimp only [τ]; split_ifs with hgtop
    · simp only [hgtop, top_le_iff]; change ENat.toENNReal (⊤ : ℕ∞) = ⊤; simp
    · calc g ω = ENNReal.ofReal (g ω).toReal := (ENNReal.ofReal_toReal hgtop).symm
        _ ≤ ENNReal.ofReal (⌈(g ω).toReal⌉₊ : ℝ) := ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
        _ = (⌈(g ω).toReal⌉₊ : ℝ≥0∞) := ENNReal.ofReal_natCast _
        _ = ENat.toENNReal (⌈(g ω).toReal⌉₊ : ℕ∞) := by rw [ENat.toENNReal_coe]
  have hlt : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤ := by
    refine lintegral_toENNReal_ne_top_of_exp_tail hτ_meas hc (K₀ := K₀) fun k hk ↦ ?_
    have hsub : {ω | (k : WithTop ℕ) < τ ω} ≤ᵐ[P]
        {ω | β * (k : ℝ) - (arrivalCount ω.1 k : ℝ) < y} :=
      hg_ae.mono fun ω hω hlt ↦ by
        change β * (k : ℝ) - (arrivalCount ω.1 k : ℝ) < y
        by_contra! hge
        exact (hω.symm ▸ (hgt_iff k ω).mp hlt).not_ge (sInf_le ⟨(k : ℝ≥0), hge, by simp⟩)
    refine (measure_mono_ae hsub).trans ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
    have hk_le : 2 * y / (β - (lam₁ : ℝ)) ≤ ((k : ℝ≥0) : ℝ) :=
      (Nat.le_ceil _).trans (by
        simpa using (Nat.cast_le (α := ℝ).mpr
          (by dsimp [K₀] at hk; omega : ⌈2 * y / (β - (lam₁ : ℝ))⌉₊ ≤ k)))
    exact ENNReal.ofReal_le_ofReal
      ((belowFrom_tail_prob (t := (k : ℝ≥0)) hβ₁ hy hk_le).trans_eq (by simp [c]))
  exact (lintegral_mono hle_τ).trans_lt (lt_top_iff_ne_top.mpr hlt)

/-- Almost-sure finiteness of fixed-overshoot below-line recovery time `excursionBelowTimeFrom β y`
whenever `lam₁ < β` and `0 ≤ y`. -/
theorem ae_excursionBelowTimeFrom_lt_top {lam₁ lam₂ : ℝ≥0} {β y : ℝ}
    (hβ₁ : (lam₁ : ℝ) < β) (hy : 0 ≤ y) :
    ∀ᵐ ω ∂canonicalTwoClassMeasure lam₁ lam₂, excursionBelowTimeFrom β y ω.1 < ⊤ := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · exact Eventually.of_forall fun ω ↦ by
      rw [excursionBelowTimeFrom_nonpos le_rfl]; exact ENNReal.zero_lt_top
  · have hae_g := aemeasurable_excursionBelowTimeFrom lam₁ lam₂ (lam₁.coe_nonneg.trans_lt hβ₁) hy
    filter_upwards [hae_g.ae_eq_mk, ae_lt_top hae_g.measurable_mk
      (lintegral_excursionBelowTimeFrom_lt_top hβ₁ hy_pos hae_g.measurable_mk
        hae_g.ae_eq_mk).ne] with ω hω hlt
    rwa [hω]

/-- Integrability of `(excursionBelowTimeFrom β y ·.1).toReal` under
`canonicalTwoClassMeasure lam₁ lam₂` whenever `lam₁ < β` and `0 ≤ y`. -/
theorem integrable_toReal_excursionBelowTimeFrom {lam₁ lam₂ : ℝ≥0} {β y : ℝ}
    (hβ₁ : (lam₁ : ℝ) < β) (hy : 0 ≤ y) :
    Integrable (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
      (excursionBelowTimeFrom β y ω.1).toReal) (canonicalTwoClassMeasure lam₁ lam₂) := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · have hzero : (fun ω : Measure ℝ≥0 × Measure ℝ≥0 ↦
        (excursionBelowTimeFrom β 0 ω.1).toReal) = 0 := funext fun ω ↦ by
      rw [excursionBelowTimeFrom_nonpos le_rfl, ENNReal.toReal_zero, Pi.zero_apply]
    rw [hzero]; exact integrable_zero _ _ _
  · have hae_g := aemeasurable_excursionBelowTimeFrom lam₁ lam₂ (lam₁.coe_nonneg.trans_lt hβ₁) hy
    exact (integrable_toReal_of_lintegral_ne_top hae_g.measurable_mk.aemeasurable
      (lintegral_excursionBelowTimeFrom_lt_top hβ₁ hy_pos hae_g.measurable_mk
        hae_g.ae_eq_mk).ne).congr
      (hae_g.ae_eq_mk.mono fun ω hω ↦ congrArg ENNReal.toReal hω.symm)

/-- Expected fixed-overshoot recovery time below the `β`-line: for `0 ≤ lam₁ < β` and `0 ≤ y`,
`𝔼[excursionBelowTimeFrom β y] = y / (β - lam₁)`. -/
theorem integral_excursionBelowTimeFrom {lam₁ lam₂ : ℝ≥0} {β y : ℝ}
    (hβ₁ : (lam₁ : ℝ) < β) (hy : 0 ≤ y) :
    ∫ ω : Measure ℝ≥0 × Measure ℝ≥0, (excursionBelowTimeFrom β y ω.1).toReal
        ∂canonicalTwoClassMeasure lam₁ lam₂ =
      y / (β - (lam₁ : ℝ)) := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp [excursionBelowTimeFrom_nonpos le_rfl]
  · let P := canonicalTwoClassMeasure lam₁ lam₂
    let _ := nnvolume.isLocallyFiniteMeasure_smul (c := (lam₁ : ℝ≥0∞)) ENNReal.coe_ne_top
    have hM₁ := isPoissonRandomMeasure_fst_canonicalTwoClass lam₁ lam₂
    have hβ₀ : 0 < β := lam₁.coe_nonneg.trans_lt hβ₁
    have hgap : 0 < β - (lam₁ : ℝ) := sub_pos.mpr hβ₁
    let c : ℝ := (β - (lam₁ : ℝ)) ^ 2 / (8 * β)
    have hc : 0 < c := div_pos (sq_pos_of_ne_zero hgap.ne') (mul_pos (by norm_num) hβ₀)
    let K₀ : ℕ := ⌈2 * y / (β - (lam₁ : ℝ))⌉₊ + 1
    let E : ℕ → Set (Measure ℝ≥0 × Measure ℝ≥0) := fun k ↦
      {ω | β * (k : ℝ) - (arrivalCount ω.1 k : ℝ) < y}
    have hE_meas (k : ℕ) : MeasurableSet (E k) :=
      measurableSet_lt (measurable_const.sub (Measurable.of_discrete.comp
        ((measurable_arrivalCount' k).comp measurable_fst))) measurable_const
    have htail : ∀ k ≥ K₀, P.real (E k) ≤ Real.exp (-c * (k : ℝ)) := fun k hk ↦ by
      have hk_le : 2 * y / (β - (lam₁ : ℝ)) ≤ ((k : ℝ≥0) : ℝ) :=
        (Nat.le_ceil _).trans (by
          simpa using (Nat.cast_le (α := ℝ).mpr
            (by dsimp [K₀] at hk; omega : ⌈2 * y / (β - (lam₁ : ℝ))⌉₊ ≤ k)))
      exact (belowFrom_tail_prob (t := (k : ℝ≥0)) hβ₁ hy_pos hk_le).trans_eq (by simp [c])
    let F_t : (Measure ℝ≥0 × Measure ℝ≥0) → ℝ≥0∞ := fun ω ↦
      ∑' M : ℕ, (E M).indicator (fun _ ↦ ((M + 2 : ℕ) : ℝ≥0∞)) ω
    have hFt_meas : Measurable F_t := Measurable.tsum fun M ↦
      (measurable_const (a := ((M + 2 : ℕ) : ℝ≥0∞))).indicator (hE_meas M)
    let G_t : (Measure ℝ≥0 × Measure ℝ≥0) → ℝ≥0∞ := fun ω ↦ 2 + F_t ω
    have hGt_meas : Measurable G_t :=
      Measurable.add (f := fun _ ↦ (2 : ℝ≥0∞)) (g := F_t) measurable_const hFt_meas
    have hGt_lt : ∫⁻ ω, G_t ω ∂P < ⊤ := by
      rw [lintegral_add_left (f := fun _ ↦ (2 : ℝ≥0∞)) measurable_const F_t,
        lintegral_const, measure_univ, mul_one]
      exact ENNReal.add_lt_top.mpr
        ⟨by norm_num, lintegral_tsum_indicator_add_lt_top hE_meas hc htail 2⟩
    have hGt_int : Integrable (fun ω ↦ (G_t ω).toReal) P :=
      integrable_toReal_of_lintegral_ne_top hGt_meas.aemeasurable hGt_lt.ne
    let h (n : ℕ) : ℝ≥0 := 1 / (2 : ℝ≥0) ^ n
    have hh_pos (n : ℕ) : 0 < h n := by positivity
    let X (n : ℕ) := dyadicIncr (Prod.fst : Measure ℝ≥0 × Measure ℝ≥0 → Measure ℝ≥0) (h n)
    let D (n m : ℕ) (ω : Measure ℝ≥0 × Measure ℝ≥0) : ℝ :=
      β * ((m : ℝ) * (h n : ℝ)) - partialSumProcess (X n) m ω
    let σ (n : ℕ) : (Measure ℝ≥0 × Measure ℝ≥0) → WithTop ℕ := hittingAfter (D n) (Set.Ici y) 0
    have hσ_stop (n : ℕ) := isStoppingTime_hittingAfter_dyadic hM₁.measurable (h n)
      (f := fun x m ↦ β * ((m : ℝ) * (h n : ℝ)) - x)
      (fun _ ↦ measurable_const.sub measurable_id) (s := Set.Ici y) (measurableSet_Ici (a := y)) 0
    have hσ_int (n : ℕ) : ∫⁻ ω, ENat.toENNReal (σ n ω) ∂P ≠ ⊤ := by
      refine lintegral_toENNReal_ne_top_of_exp_tail (hσ_stop n).measurable'
        (mul_pos hc (NNReal.coe_pos.mpr (hh_pos n))) (K₀ := K₀ * 2 ^ n) fun k hk ↦ ?_
      have hsub : {ω | (k : WithTop ℕ) < σ n ω} ≤ᵐ[P]
          {ω | β * (((k : ℝ≥0) * h n : ℝ≥0) : ℝ) -
            (arrivalCount ω.1 ((k : ℝ≥0) * h n) : ℝ) < y} := by
        filter_upwards [hM₁.ae_isLocallyFiniteMeasure, hM₁.ae_isIntegerValued]
          with ω _ hint hlt
        have hmem := notMem_of_lt_hittingAfter hlt (Nat.zero_le k)
        simp only [D, X, Set.mem_Ici, not_le] at hmem
        change β * ((k : ℝ) * (h n : ℝ)) -
          partialSumProcess (dyadicIncr Prod.fst (h n)) k ω < y at hmem
        rw [partialSumProcess_dyadicIncr hint (h n) k] at hmem
        simpa [NNReal.coe_mul] using hmem
      have hk_ge : 2 * y / (β - (lam₁ : ℝ)) ≤ (((k : ℝ≥0) * h n : ℝ≥0) : ℝ) := by
        have hK0 : 2 * y / (β - (lam₁ : ℝ)) ≤ (K₀ : ℝ) :=
          (Nat.le_ceil _).trans (by dsimp [K₀]; push_cast; linarith)
        have hKn : (K₀ : ℝ) ≤ (k : ℝ) * (h n : ℝ) := by
          have hk' : (K₀ : ℝ) * (2 : ℝ) ^ n ≤ (k : ℝ) := by exact_mod_cast hk
          have hh' : (h n : ℝ) = 1 / (2 : ℝ) ^ n := by simp [h]
          rw [hh', mul_one_div, le_div_iff₀ (by positivity)]; exact hk'
        simpa [NNReal.coe_mul] using hK0.trans hKn
      refine (measure_mono_ae hsub).trans ?_
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal ((belowFrom_tail_prob (lam₂ := lam₂) hβ₁ hy_pos hk_ge).trans_eq
        (by dsimp only [c]; rw [NNReal.coe_mul, NNReal.coe_natCast]; field_simp [hβ₀.ne']))
    let T_n (n : ℕ) (ω : Measure ℝ≥0 × Measure ℝ≥0) : ℝ := ((σ n ω).untopA : ℝ) * (h n : ℝ)
    let C_n (n : ℕ) (ω : Measure ℝ≥0 × Measure ℝ≥0) : ℝ :=
      stoppedValue (partialSumProcess (X n)) (σ n) ω
    have hW (n : ℕ) := integral_stoppedValue_dyadicIncr hM₁ (h n) (hσ_stop n) (hσ_int n)
    have hT_int (n : ℕ) : Integrable (T_n n) P := (hW n).1.mul_const (h n : ℝ)
    have hC_int (n : ℕ) : Integrable (C_n n) P := (hW n).2.2.1
    have hW_eq (n : ℕ) : ∫ ω, C_n n ω ∂P = (lam₁ : ℝ) * ∫ ω, T_n n ω ∂P := by
      dsimp only [C_n, T_n]; rw [(hW n).2.2.2, integral_mul_const]; ring
    have hT_dom (n : ℕ) : ∀ᵐ ω ∂P, ‖T_n n ω‖ ≤ (G_t ω).toReal := by
      filter_upwards [(hσ_stop n).ae_ne_top_of_lintegral_toENNReal_ne_top (hσ_int n),
        hM₁.ae_isLocallyFiniteMeasure, hM₁.ae_isIntegerValued,
        ae_lt_top hGt_meas hGt_lt.ne] with ω hσ_ne _ hint hGt_top
      have hTn_nn : 0 ≤ T_n n ω := mul_nonneg (Nat.cast_nonneg _) (h n).coe_nonneg
      rw [Real.norm_of_nonneg hTn_nn]
      rcases lt_or_ge (T_n n ω) 2 with ht2 | ht2
      · exact ht2.le.trans (by simpa using ENNReal.toReal_mono hGt_top.ne (le_self_add : 2 ≤ G_t ω))
      · obtain ⟨_, _, hT_lt, _, hmul, hmem⟩ := dyadic_floor_mem (n := n) hσ_ne ht2 (Nat.zero_le _)
        set M : ℕ := ⌊T_n n ω⌋₊ - 1
        simp only [Set.mem_Ici, not_le] at hmem
        rw [partialSumProcess_dyadicIncr hint (h n), hmul] at hmem
        have hM_mul : ((M * 2 ^ n : ℕ) : ℝ) * (h n : ℝ) = (M : ℝ) := by simp [h]
        rw [hM_mul] at hmem
        have hωE : ω ∈ E M := hmem
        have hle_G : ((M + 2 : ℕ) : ℝ≥0∞) ≤ G_t ω :=
          ((Set.indicator_of_mem hωE (fun _ ↦ ((M + 2 : ℕ) : ℝ≥0∞))).symm.trans_le
            (le_tsum (fun i ↦ (E i).indicator (fun _ ↦ ((i + 2 : ℕ) : ℝ≥0∞)) ω) M)).trans
            le_add_self
        have hleR := ENNReal.toReal_mono hGt_top.ne hle_G
        simp only [ENNReal.toReal_natCast] at hleR; exact hT_lt.le.trans hleR
    have hC_dom (n : ℕ) : ∀ᵐ ω ∂P, ‖C_n n ω‖ ≤ β * (G_t ω).toReal := by
      filter_upwards [(hσ_stop n).ae_ne_top_of_lintegral_toENNReal_ne_top (hσ_int n),
        hM₁.ae_isLocallyFiniteMeasure, hM₁.ae_isIntegerValued,
        hT_dom n] with ω hσ_ne _ hint hTω
      have hCn_eq : C_n n ω = (arrivalCount ω.1 (((σ n ω).untopA : ℝ≥0) * h n) : ℝ) :=
        partialSumProcess_dyadicIncr hint (h n) (σ n ω).untopA
      have hmem : y ≤ D n (σ n ω).untopA ω := hittingAfter_mem_set_of_ne_top hσ_ne
      dsimp only [D] at hmem
      have hC_le : C_n n ω ≤ β * T_n n ω := by dsimp [C_n, T_n, stoppedValue]; linarith
      rw [Real.norm_of_nonneg (hCn_eq ▸ Nat.cast_nonneg _)]
      have hT_le : T_n n ω ≤ (G_t ω).toReal := by
        simpa [T_n, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (h n).coe_nonneg)] using hTω
      exact hC_le.trans (mul_le_mul_of_nonneg_left hT_le hβ₀.le)
    have hae_lim : ∀ᵐ ω ∂P,
        Tendsto (fun n ↦ T_n n ω) atTop (𝓝 (excursionBelowTimeFrom β y ω.1).toReal) ∧
        Tendsto (fun n ↦ C_n n ω) atTop
          (𝓝 (β * (excursionBelowTimeFrom β y ω.1).toReal - y)) := by
      filter_upwards [hM₁.ae_isLocallyFiniteMeasure, hM₁.ae_isIntegerValued,
        ae_excursionBelowTimeFrom_lt_top (lam₂ := lam₂) hβ₁ hy_pos.le] with ω _ hint hB_lt
      set v : ℝ≥0 := (excursionBelowTimeFrom β y ω.1).toNNReal
      have hv_eq : (v : ℝ≥0∞) = excursionBelowTimeFrom β y ω.1 := ENNReal.coe_toNNReal hB_lt.ne
      have hv_real : (v : ℝ) = (excursionBelowTimeFrom β y ω.1).toReal := by
        rw [← hv_eq, ENNReal.coe_toReal]
      obtain ⟨_, _, hspec⟩ := excursionBelowTimeFrom_spec hint hβ₀ hy_pos hB_lt.ne
      rw [← hv_eq] at hspec; simp only [ENNReal.toNNReal_coe] at hspec
      obtain ⟨δ, hδ_pos, hconst⟩ := exists_right_const_count' hint v
      obtain ⟨N, hN⟩ := one_div_two_pow_lt (NNReal.coe_pos.mpr hδ_pos)
      have h_ev : ∀ n ≥ N, (v : ℝ) ≤ T_n n ω ∧ T_n n ω < (v : ℝ) + (h n : ℝ) ∧
          C_n n ω = β * (v : ℝ) - y := by
        intro n hn
        let k₀ : ℕ := ⌈(v : ℝ) / (h n : ℝ)⌉₊
        have hk₀_le : (v : ℝ) ≤ (k₀ : ℝ) * (h n : ℝ) :=
          (div_le_iff₀ (NNReal.coe_pos.mpr (hh_pos n))).mp (Nat.le_ceil _)
        have hk₀_lt : (k₀ : ℝ) * (h n : ℝ) < (v : ℝ) + (h n : ℝ) := by
          have h1 : (k₀ : ℝ) < (v : ℝ) / (h n : ℝ) + 1 :=
            Nat.ceil_lt_add_one (div_nonneg v.coe_nonneg (h n).coe_nonneg)
          rwa [← lt_div_iff₀ (NNReal.coe_pos.mpr (hh_pos n)), add_div,
            div_self (NNReal.coe_pos.mpr (hh_pos n)).ne']
        have hk₀_mem : ((k₀ : ℝ≥0) * h n) ∈ Set.Icc v (v + δ) := by
          refine ⟨by rw [← NNReal.coe_le_coe]; simpa using hk₀_le, ?_⟩
          rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast]
          linarith [hN n hn]
        have hD_ge : y ≤ D n k₀ ω := by
          dsimp only [D, X]; rw [partialSumProcess_dyadicIncr hint (h n) k₀, hconst _ hk₀_mem]
          nlinarith [mul_le_mul_of_nonneg_left hk₀_le hβ₀.le, hspec]
        have hσ_le : σ n ω ≤ (k₀ : WithTop ℕ) := hittingAfter_le_of_mem (Nat.zero_le k₀) hD_ge
        have hmem_σ := hittingAfter_mem_set_of_ne_top (ne_top_of_le_ne_top WithTop.coe_ne_top hσ_le)
        simp only [D, X, Set.mem_Ici] at hmem_σ
        rw [partialSumProcess_dyadicIncr hint (h n) _] at hmem_σ
        have hv_le_T : v ≤ ((σ n ω).untopA : ℝ≥0) * h n := by
          have hle_inf : excursionBelowTimeFrom β y ω.1 ≤
              ((((σ n ω).untopA : ℝ≥0) * h n : ℝ≥0) : ℝ≥0∞) :=
            sInf_le ⟨((σ n ω).untopA : ℝ≥0) * h n, by simpa [NNReal.coe_mul] using hmem_σ, rfl⟩
          rwa [← hv_eq, ENNReal.coe_le_coe] at hle_inf
        have hT_le_k₀ : ((σ n ω).untopA : ℝ≥0) * h n ≤ (k₀ : ℝ≥0) * h n :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (WithTop.untopA_le hσ_le)) (h n).coe_nonneg
        have hT_mem : (((σ n ω).untopA : ℝ≥0) * h n) ∈ Set.Icc v (v + δ) :=
          ⟨hv_le_T, hT_le_k₀.trans hk₀_mem.2⟩
        refine ⟨by rw [← NNReal.coe_le_coe] at hv_le_T; simpa [T_n] using hv_le_T,
          (show T_n n ω ≤ (k₀ : ℝ) * (h n : ℝ) by
            rw [← NNReal.coe_le_coe] at hT_le_k₀; simpa [T_n] using hT_le_k₀).trans_lt hk₀_lt, ?_⟩
        dsimp only [C_n, X, stoppedValue]
        rw [partialSumProcess_dyadicIncr hint (h n), hconst _ hT_mem]; linarith [hspec]
      exact ⟨hv_real ▸ tendsto_squeeze_dyadic_cell N fun n hn ↦ ⟨(h_ev n hn).1, (h_ev n hn).2.1⟩,
        hv_real ▸ tendsto_const_nhds.congr'
          (eventually_atTop.mpr ⟨N, fun n hn ↦ (h_ev n hn).2.2.symm⟩)⟩
    have htend_int_T := tendsto_integral_of_dominated_convergence (fun ω ↦ (G_t ω).toReal)
      (fun n ↦ (hT_int n).aestronglyMeasurable) hGt_int hT_dom (hae_lim.mono fun _ h ↦ h.1)
    have htend_int_C := tendsto_integral_of_dominated_convergence (fun ω ↦ β * (G_t ω).toReal)
      (fun n ↦ (hC_int n).aestronglyMeasurable) (hGt_int.const_mul β) hC_dom
      (hae_lim.mono fun _ h ↦ h.2)
    have heq_lim : ∫ ω, (β * (excursionBelowTimeFrom β y ω.1).toReal - y) ∂P =
        (lam₁ : ℝ) * ∫ ω, (excursionBelowTimeFrom β y ω.1).toReal ∂P :=
      tendsto_nhds_unique htend_int_C (by
        simp_rw [hW_eq]; exact tendsto_const_nhds.mul htend_int_T)
    have hB_int := integrable_toReal_excursionBelowTimeFrom (lam₂ := lam₂) hβ₁ hy_pos.le
    rw [integral_sub (hB_int.const_mul β) (integrable_const y), integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul] at heq_lim
    field_simp [hgap.ne']; linarith

end Papers.arxiv_2403_11443
