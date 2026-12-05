module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinlong Du, Harsha Honnappa, "Renewal
   Processes Represented as Doubly Stochastic Poisson Processes", arXiv:2409.18362,
   https://arxiv.org/abs/2409.18362v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2409_18362.AlternatingIntensity
public import Papers.arxiv_2409_18362.CompetingClocks
public import Papers.arxiv_2409_18362.FailureCycleSum
public import Papers.arxiv_2409_18362.PoissonIntervalLaplace

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Renewal.ArrivalMeasure

/-!
# Shifted Laplace Functional and One-Step Expansion for the Alternating DSPP (Section 4.2)

This module defines the shifted Cox Laplace functional `coxShiftedLaplace` for the alternating
two-state intensity `altIntensityPath` and proves the first-cycle / one-step conditioning identity
`coxShiftedLaplace_oneStep`.

## Main declarations

* `Papers.arxiv_2409_18362.coxShiftedLaplace`, `measurable_coxShiftedLaplace`,
  `coxShiftedLaplace_le_one`, `coxShiftedLaplace_oneStep`

## Source correspondence

* Section 4.2 of `main.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Real TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_18362

/-! ### Head-tail splitting of intensity paths and shifted Cox Laplace functional -/

section CoxLaplaceRenewalEquation

private lemma altIntensityPath_Iio_head {lam : ℝ} {u v : ℕ → ℝ≥0} {s : ℝ≥0} (hs : s < u 0) :
    altIntensityPath lam u v s = lam := by
  rw [altIntensityPath_def]
  have hex : ∃ n : ℕ, altCycleStart u v n ≤ s ∧ s < altCycleStart u v n + u n :=
    ⟨0, by simp [hs]⟩
  split_ifs
  rfl

private lemma altIntensityPath_Ico_head {lam : ℝ} {u v : ℕ → ℝ≥0} {s : ℝ≥0}
    (hs1 : u 0 ≤ s) (hs2 : s < u 0 + v 0) :
    altIntensityPath lam u v s = 0 := by
  rw [altIntensityPath_def]
  have hnex : ¬ ∃ n : ℕ, altCycleStart u v n ≤ s ∧ s < altCycleStart u v n + u n := by
    rintro ⟨n, h1, h2⟩
    cases n with
    | zero =>
      simp only [altCycleStart_zero, zero_add] at h2
      exact not_lt.mpr hs1 h2
    | succ m =>
      have hge : altCycleStart u v 1 ≤ altCycleStart u v (m + 1) := by
        rw [altCycleStart_eq_sum, altCycleStart_eq_sum]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ (Nat.zero_le m)))
      have h1_eq : altCycleStart u v 1 = u 0 + v 0 := by simp
      rw [h1_eq] at hge
      exact not_lt.mpr (hge.trans h1) hs2
  split_ifs
  rfl

private lemma altIntensityPath_add_head (lam : ℝ) (u v : ℕ → ℝ≥0) (s : ℝ≥0) :
    altIntensityPath lam u v (u 0 + v 0 + s) =
      altIntensityPath lam (fun m ↦ u (m + 1)) (fun m ↦ v (m + 1)) s := by
  have hshift : ∀ n : ℕ, altCycleStart u v (n + 1) =
      u 0 + v 0 + altCycleStart (fun m ↦ u (m + 1)) (fun m ↦ v (m + 1)) n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : altCycleStart u v (n + 2) =
          altCycleStart u v (n + 1) + u (n + 1) + v (n + 1) :=
        altCycleStart_succ u v (n + 1)
      rw [hstep, ih, altCycleStart_succ]
      ring
  rw [altIntensityPath_def, altIntensityPath_def]
  have hiff : (∃ n : ℕ, altCycleStart u v n ≤ u 0 + v 0 + s ∧
      u 0 + v 0 + s < altCycleStart u v n + u n) ↔
      (∃ m : ℕ, altCycleStart (fun j ↦ u (j + 1)) (fun j ↦ v (j + 1)) m ≤ s ∧
        s < altCycleStart (fun j ↦ u (j + 1)) (fun j ↦ v (j + 1)) m + u (m + 1)) := by
    constructor
    · rintro ⟨n, h1, h2⟩
      cases n with
      | zero =>
        simp only [altCycleStart_zero, zero_add] at h2
        have hle0 : u 0 ≤ u 0 + v 0 + s := by rw [add_assoc]; exact le_self_add
        exact (not_lt.mpr hle0 h2).elim
      | succ m =>
        rw [hshift m] at h1 h2
        refine ⟨m, (add_le_add_iff_left (u 0 + v 0)).mp h1, ?_⟩
        have h2' : u 0 + v 0 + s <
            u 0 + v 0 + (altCycleStart (fun j ↦ u (j + 1)) (fun j ↦ v (j + 1)) m + u (m + 1)) := by
          simpa only [add_assoc] using h2
        exact (add_lt_add_iff_left (u 0 + v 0)).mp h2'
    · rintro ⟨m, h1, h2⟩
      refine ⟨m + 1, ?_, ?_⟩
      · rw [hshift m]
        exact add_le_add le_rfl h1
      · rw [hshift m]
        have h2' : u 0 + v 0 + s <
            u 0 + v 0 + (altCycleStart (fun j ↦ u (j + 1)) (fun j ↦ v (j + 1)) m + u (m + 1)) := by
          rw [add_comm (u 0 + v 0), add_comm (u 0 + v 0)]
          exact add_lt_add_left h2 (u 0 + v 0)
        simpa only [add_assoc] using h2'
  by_cases h : ∃ m : ℕ, altCycleStart (fun j ↦ u (j + 1)) (fun j ↦ v (j + 1)) m ≤ s ∧
      s < altCycleStart (fun j ↦ u (j + 1)) (fun j ↦ v (j + 1)) m + u (m + 1)
  · have h' := hiff.mpr h
    split_ifs
    rfl
  · have h' := mt hiff.mp h
    split_ifs
    rfl

private lemma nnvolume_map_add_left (a : ℝ≥0) :
    TauCeti.nnvolume.map (fun s : ℝ≥0 ↦ a + s) = TauCeti.nnvolume.restrict (Set.Ici a) := by
  have hsup : ∀ (μ : Measure ℝ≥0) (s : Set ℝ≥0), MeasurableSet s →
      μ s = ⨆ n : ℕ, (μ.restrict (Set.Iic (n : ℝ≥0))) s := by
    intro μ s hs
    have hunion : s = ⋃ n : ℕ, (s ∩ Set.Iic (n : ℝ≥0)) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Iic]
      exact ⟨fun hx ↦ ⟨(exists_nat_ge x).choose, hx, (exists_nat_ge x).choose_spec⟩,
        fun ⟨_, hx, _⟩ ↦ hx⟩
    have hmono : Monotone fun n : ℕ ↦ s ∩ Set.Iic (n : ℝ≥0) := fun m n hmn x hx ↦
      ⟨hx.1, Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hmn) hx.2⟩
    conv_lhs => rw [hunion]
    rw [hmono.measure_iUnion]
    refine iSup_congr fun n ↦ ?_
    rw [Measure.restrict_apply hs]
  refine Measure.ext fun s hs ↦ ?_
  rw [hsup _ s hs, hsup _ s hs]
  refine iSup_congr fun n ↦ ?_
  have hfin1 : IsFiniteMeasure
      ((TauCeti.nnvolume.map (fun s : ℝ≥0 ↦ a + s)).restrict (Set.Iic (n : ℝ≥0))) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Measure.map_apply (by fun_prop) measurableSet_Iic]
    calc TauCeti.nnvolume ((fun s : ℝ≥0 ↦ a + s) ⁻¹' Set.Iic (n : ℝ≥0))
        ≤ TauCeti.nnvolume (Set.Iic (n : ℝ≥0)) :=
          measure_mono fun x hx ↦ le_trans (le_add_self : x ≤ a + x) hx
      _ < ∞ := by simp
  have hfin2 : IsFiniteMeasure
      ((TauCeti.nnvolume.restrict (Set.Ici a)).restrict (Set.Iic (n : ℝ≥0))) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Iic]
    calc TauCeti.nnvolume (Set.Iic (n : ℝ≥0) ∩ Set.Ici a)
        ≤ TauCeti.nnvolume (Set.Iic (n : ℝ≥0)) := measure_mono Set.inter_subset_left
      _ < ∞ := by simp
  have heq_n :
      (TauCeti.nnvolume.map (fun s : ℝ≥0 ↦ a + s)).restrict (Set.Iic (n : ℝ≥0)) =
      (TauCeti.nnvolume.restrict (Set.Ici a)).restrict (Set.Iic (n : ℝ≥0)) := by
    refine Measure.ext_of_Iic _ _ fun x ↦ ?_
    rw [Measure.restrict_apply measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
      Measure.restrict_apply (measurableSet_Iic.inter measurableSet_Iic),
      Measure.map_apply (by fun_prop) (measurableSet_Iic.inter measurableSet_Iic)]
    set y : ℝ≥0 := min x (n : ℝ≥0)
    have hinter_eq : Set.Iic x ∩ Set.Iic (n : ℝ≥0) = Set.Iic y := Set.Iic_inter_Iic
    rw [hinter_eq]
    by_cases hay : a ≤ y
    · have hpre : (fun s : ℝ≥0 ↦ a + s) ⁻¹' Set.Iic y = Set.Iic (y - a) := by
        ext s; simp only [Set.mem_preimage, Set.mem_Iic]
        exact (le_tsub_iff_left hay).symm
      have hinter2 : Set.Iic y ∩ Set.Ici a = Set.Icc a y := Set.Iic_inter_Ici
      rw [hpre, hinter2, TauCeti.nnvolume_Iic, TauCeti.nnvolume_Icc, ENNReal.coe_sub]
    · push Not at hay
      have hpre : (fun s : ℝ≥0 ↦ a + s) ⁻¹' Set.Iic y = ∅ := by
        ext s; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
        exact lt_of_lt_of_le hay le_self_add
      have hinter2 : Set.Iic y ∩ Set.Ici a = ∅ :=
        Set.eq_empty_of_forall_notMem fun s hs ↦ not_le.mpr hay (hs.2.trans hs.1)
      rw [hpre, hinter2, measure_empty]
  rw [heq_n]

private lemma lintegral_altIntensityPath_split (lam : ℝ) (u v : ℕ → ℝ≥0)
    {q : ℝ≥0 → ℝ≥0∞} (hq : Measurable q) :
    ∫⁻ s : ℝ≥0, q s * ENNReal.ofReal (altIntensityPath lam u v s) ∂TauCeti.nnvolume =
      ENNReal.ofReal lam * (∫⁻ s in Set.Iio (u 0), q s ∂TauCeti.nnvolume) +
        ∫⁻ s : ℝ≥0, q (u 0 + v 0 + s) *
          ENNReal.ofReal (altIntensityPath lam (fun m ↦ u (m + 1)) (fun m ↦ v (m + 1)) s)
          ∂TauCeti.nnvolume := by
  let a : ℝ≥0 := u 0 + v 0
  have hunion : (Set.univ : Set ℝ≥0) = Set.Iio a ∪ Set.Ici a :=
    (Set.Iio_union_Ici (a := a)).symm
  have hdisj : Disjoint (Set.Iio a) (Set.Ici a) :=
    Set.disjoint_left.mpr fun s h1 h2 ↦ not_lt.mpr h2 h1
  have hm_rhs : Measurable fun s : ℝ≥0 ↦
      q s * ENNReal.ofReal (altIntensityPath lam u v s) := by
    have hI : Measurable fun s : ℝ≥0 ↦ altIntensityPath lam u v s :=
      (measurable_altIntensityPath lam (U := fun n (_ : Unit) ↦ u n)
        (V := fun n (_ : Unit) ↦ v n) (fun _ ↦ measurable_const)
        (fun _ ↦ measurable_const)).comp
        (measurable_id.prodMk (measurable_const (a := ())))
    exact hq.mul (ENNReal.measurable_ofReal.comp hI)
  rw [← setLIntegral_univ, hunion, lintegral_union measurableSet_Ici hdisj]
  congr 1
  · have hunion2 : Set.Iio a = Set.Iio (u 0) ∪ Set.Ico (u 0) a := by
      ext s
      simp only [a, Set.mem_Iio, Set.mem_union, Set.mem_Ico]
      constructor
      · intro hs
        by_cases hsu : s < u 0
        · exact Or.inl hsu
        · exact Or.inr ⟨not_lt.mp hsu, hs⟩
      · rintro (hs | ⟨_, hs⟩)
        · exact lt_of_lt_of_le hs le_self_add
        · exact hs
    have hdisj2 : Disjoint (Set.Iio (u 0)) (Set.Ico (u 0) a) :=
      Set.disjoint_left.mpr fun s h1 h2 ↦ not_lt.mpr h2.1 h1
    rw [hunion2, lintegral_union measurableSet_Ico hdisj2]
    have hpart1 : ∫⁻ s in Set.Iio (u 0),
        q s * ENNReal.ofReal (altIntensityPath lam u v s) ∂TauCeti.nnvolume =
        ENNReal.ofReal lam * ∫⁻ s in Set.Iio (u 0), q s ∂TauCeti.nnvolume := by
      rw [← lintegral_const_mul _ hq]
      refine setLIntegral_congr_fun measurableSet_Iio fun s hs ↦ ?_
      rw [altIntensityPath_Iio_head hs, mul_comm]
    have hpart2 : ∫⁻ s in Set.Ico (u 0) a,
        q s * ENNReal.ofReal (altIntensityPath lam u v s) ∂TauCeti.nnvolume = 0 := by
      refine (setLIntegral_eq_zero_iff' measurableSet_Ico hm_rhs.aemeasurable).mpr ?_
      refine ae_of_all _ fun s hs ↦ ?_
      rw [altIntensityPath_Ico_head hs.1 hs.2, ENNReal.ofReal_zero, mul_zero]
    rw [hpart1, hpart2, add_zero]
  · have hmp : MeasurePreserving (fun s : ℝ≥0 ↦ a + s) TauCeti.nnvolume
        (TauCeti.nnvolume.restrict (Set.Ici a)) :=
      ⟨by fun_prop, nnvolume_map_add_left a⟩
    rw [← hmp.lintegral_comp hm_rhs]
    refine lintegral_congr fun s ↦ ?_
    dsimp only [Function.comp_apply, a]
    rw [altIntensityPath_add_head]

private lemma nnrealExpMeasure_add_split {r : ℝ} (hr : 0 < r) {f : ℝ≥0 → ℝ≥0∞}
    (hf : Measurable f) (a : ℝ≥0) :
    ∫⁻ u in Set.Ioi a, f u ∂(TauCeti.Probability.nnrealExpMeasure r) =
      ENNReal.ofReal (Real.exp (-r * (a : ℝ))) *
        ∫⁻ s : ℝ≥0, f (a + s) ∂(TauCeti.Probability.nnrealExpMeasure r) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have htail_eq : expMeasure r (Set.Ioi (a : ℝ)) = ENNReal.ofReal (Real.exp (-r * (a : ℝ))) := by
    rw [TauCeti.Probability.measure_Ioi_expMeasure hr (a : ℝ)]
    simp [a.coe_nonneg, neg_mul]
  have htail : ENNReal.ofReal (Real.exp (-r * (a : ℝ))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hcond := TauCeti.Probability.map_sub_cond_expMeasure hr a.coe_nonneg
  have hcond_eq : ProbabilityTheory.cond (expMeasure r) (Set.Ioi (a : ℝ)) =
      (ENNReal.ofReal (Real.exp (-r * (a : ℝ))))⁻¹ •
        (expMeasure r).restrict (Set.Ioi (a : ℝ)) := by
    ext t ht
    rw [ProbabilityTheory.cond_apply measurableSet_Ioi, htail_eq, smul_apply,
      Measure.restrict_apply ht, smul_eq_mul, Set.inter_comm]
  have hpre : Real.toNNReal ⁻¹' Set.Ioi a = Set.Ioi (a : ℝ) := by
    ext x; simp [Real.lt_toNNReal_iff_coe_lt]
  have hrest : (TauCeti.Probability.nnrealExpMeasure r).restrict (Set.Ioi a) =
      (ENNReal.ofReal (Real.exp (-r * (a : ℝ))) •
        ProbabilityTheory.cond (expMeasure r) (Set.Ioi (a : ℝ))).map Real.toNNReal := by
    ext s hs
    rw [Measure.restrict_apply hs, TauCeti.Probability.nnrealExpMeasure_def,
      Measure.map_apply measurable_real_toNNReal (hs.inter measurableSet_Ioi),
      Measure.map_apply measurable_real_toNNReal hs, Set.preimage_inter, hpre,
      smul_apply, hcond_eq, smul_apply,
      Measure.restrict_apply (hs.preimage measurable_real_toNNReal),
      smul_eq_mul, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel htail ENNReal.ofReal_ne_top,
      one_mul]
  rw [hrest, lintegral_map hf measurable_real_toNNReal, lintegral_smul_measure]
  congr 1
  have hae : (fun x : ℝ ↦ f (a + Real.toNNReal (x - (a : ℝ)))) =ᵐ[
      ProbabilityTheory.cond (expMeasure r) (Set.Ioi (a : ℝ))]
      fun x : ℝ ↦ f (Real.toNNReal x) := by
    change ∀ᵐ x ∂ProbabilityTheory.cond (expMeasure r) (Set.Ioi (a : ℝ)),
      f (a + Real.toNNReal (x - (a : ℝ))) = f (Real.toNNReal x)
    rw [ae_iff, hcond_eq, smul_apply, smul_eq_mul, mul_eq_zero,
      Measure.restrict_apply' measurableSet_Ioi]
    right
    refine measure_mono_null (fun x hx ↦ ?_) measure_empty
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioi] at hx
    exfalso
    apply hx.1
    have hnn : a + Real.toNNReal (x - (a : ℝ)) = Real.toNNReal x := by
      ext
      simp [Real.coe_toNNReal _ (sub_nonneg.mpr hx.2.le),
        Real.coe_toNNReal _ (a.coe_nonneg.trans hx.2.le)]
    rw [hnn]
  rw [← lintegral_congr_ae hae]
  change (∫⁻ x : ℝ, ((fun z : ℝ≥0 ↦ f (a + z)) ∘ Real.toNNReal) (x - (a : ℝ))
      ∂ProbabilityTheory.cond (expMeasure r) (Set.Ioi (a : ℝ))) =
    ∫⁻ s : ℝ≥0, f (a + s) ∂TauCeti.Probability.nnrealExpMeasure r
  rw [← lintegral_map (f := (fun z : ℝ≥0 ↦ f (a + z)) ∘ Real.toNNReal)
      (g := fun x : ℝ ↦ x - (a : ℝ))
      ((hf.comp (measurable_const_add a)).comp measurable_real_toNNReal)
      (by fun_prop), hcond]
  change (∫⁻ x : ℝ, (fun z : ℝ≥0 ↦ f (a + z)) (Real.toNNReal x) ∂expMeasure r) =
    ∫⁻ s : ℝ≥0, f (a + s) ∂TauCeti.Probability.nnrealExpMeasure r
  rw [← lintegral_map (f := fun z : ℝ≥0 ↦ f (a + z)) (hf.comp (measurable_const_add a))
      measurable_real_toNNReal,
    ← TauCeti.Probability.nnrealExpMeasure_def]

private lemma prod_nnrealExp_off_le_split {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    {H : ℝ≥0 → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ p : ℝ≥0 × ℝ≥0,
      ({q : ℝ≥0 × ℝ≥0 | q.1 ≤ q.2}.indicator (fun q ↦ H q.1) p)
      ∂((TauCeti.Probability.nnrealExpMeasure k).prod (TauCeti.Probability.nnrealExpMeasure lam))) =
    ENNReal.ofReal (k / (lam + k)) *
      ∫⁻ x : ℝ≥0, H x ∂(TauCeti.Probability.nnrealExpMeasure (lam + k)) := by
  let μU := TauCeti.Probability.nnrealExpMeasure k
  let μE := TauCeti.Probability.nnrealExpMeasure lam
  let μX := TauCeti.Probability.nnrealExpMeasure (lam + k)
  have : IsProbabilityMeasure μU := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hk
  have : IsProbabilityMeasure μE := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hlam
  have : IsProbabilityMeasure μX :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure (add_pos hlam hk)
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have : IsProbabilityMeasure (expMeasure k) := isProbabilityMeasure_expMeasure hk
  have : IsProbabilityMeasure (expMeasure (lam + k)) :=
    isProbabilityMeasure_expMeasure (add_pos hlam hk)
  have hm_ind : Measurable ({q : ℝ≥0 × ℝ≥0 | q.1 ≤ q.2}.indicator (fun q ↦ H q.1)) :=
    (hH.comp measurable_fst).indicator (measurableSet_le measurable_fst measurable_snd)
  rw [lintegral_prod _ hm_ind.aemeasurable]
  have hinner : ∀ u : ℝ≥0,
      (∫⁻ e₀ : ℝ≥0, ({q : ℝ≥0 × ℝ≥0 | q.1 ≤ q.2}.indicator (fun q ↦ H q.1)) (u, e₀) ∂μE) =
      ENNReal.ofReal (Real.exp (-lam * (u : ℝ))) * H u := by
    intro u
    have heq : (fun e₀ : ℝ≥0 ↦ ({q : ℝ≥0 × ℝ≥0 | q.1 ≤ q.2}.indicator (fun q ↦ H q.1)) (u, e₀)) =
        (Set.Ici u).indicator (fun _ ↦ H u) := by
      ext e₀; by_cases hu : u ≤ e₀ <;> simp [hu]
    rw [heq, lintegral_indicator measurableSet_Ici, lintegral_const,
      Measure.restrict_apply_univ]
    have htail_Ici : μE (Set.Ici u) = ENNReal.ofReal (Real.exp (-lam * (u : ℝ))) := by
      have hsing : μE {u} = 0 := by
        dsimp only [μE]
        rw [TauCeti.Probability.nnrealExpMeasure_def,
          Measure.map_apply measurable_real_toNNReal (measurableSet_singleton u)]
        have hpre_sing : Real.toNNReal ⁻¹' {u} ⊆ {(u : ℝ)} ∪ Set.Iic 0 := by
          intro x hx
          simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
          by_cases hx0 : x ≤ 0
          · exact Or.inr hx0
          · push Not at hx0
            left
            have := congrArg (fun z : ℝ≥0 ↦ (z : ℝ)) hx
            simpa [Real.coe_toNNReal x hx0.le] using this
        refine measure_mono_null hpre_sing (measure_union_null ?_ ?_)
        · exact measure_singleton (u : ℝ)
        · rw [TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi lam,
            withDensity_apply _ measurableSet_Iic]
          refine (setLIntegral_eq_zero_iff' measurableSet_Iic
            ((measurable_exponentialPDFReal lam).ennreal_ofReal.aemeasurable)).mpr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx0 hxle
          exact False.elim (not_lt_of_ge hxle hx0)
      have hunion_Ici : Set.Ici u = Set.Ioi u ∪ {u} := by
        ext x; simp [le_iff_lt_or_eq, or_comm]
      rw [hunion_Ici, measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl u))
        (measurableSet_singleton u), hsing, add_zero]
      dsimp only [μE]
      rw [TauCeti.Probability.nnrealExpMeasure_def,
        Measure.map_apply measurable_real_toNNReal measurableSet_Ioi]
      have hpre : Real.toNNReal ⁻¹' Set.Ioi u = Set.Ioi (u : ℝ) := by
        ext x; simp [Real.lt_toNNReal_iff_coe_lt]
      rw [hpre, TauCeti.Probability.measure_Ioi_expMeasure hlam (u : ℝ)]
      simp [u.coe_nonneg, neg_mul]
    rw [htail_Ici, mul_comm]
  have houter_eq : (∫⁻ x : ℝ≥0, ∫⁻ y : ℝ≥0,
      ({q : ℝ≥0 × ℝ≥0 | q.1 ≤ q.2}.indicator (fun q ↦ H q.1) (x, y)) ∂μE ∂μU) =
      ∫⁻ u : ℝ≥0, ENNReal.ofReal (Real.exp (-lam * (u : ℝ))) * H u ∂μU :=
    lintegral_congr hinner
  rw [houter_eq]
  dsimp only [μU, μX]
  have hm_rhs_r : Measurable fun r : ℝ ↦ H (Real.toNNReal r) :=
    hH.comp measurable_real_toNNReal
  have hm_lhs_r : Measurable fun r : ℝ ↦
      ENNReal.ofReal (Real.exp (-lam * (Real.toNNReal r : ℝ))) * H (Real.toNNReal r) :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).mul hm_rhs_r
  have h_pdf_meas : ∀ r : ℝ, Measurable (exponentialPDF r) :=
    fun r ↦ (measurable_exponentialPDFReal r).ennreal_ofReal
  rw [TauCeti.Probability.nnrealExpMeasure_def,
    lintegral_map (by fun_prop) measurable_real_toNNReal,
    TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi k,
    lintegral_withDensity_eq_lintegral_mul _ (h_pdf_meas k) hm_lhs_r,
    TauCeti.Probability.nnrealExpMeasure_def,
    lintegral_map (by fun_prop) measurable_real_toNNReal,
    TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi (lam + k),
    lintegral_withDensity_eq_lintegral_mul _ (h_pdf_meas (lam + k)) hm_rhs_r,
    ← lintegral_const_mul _ ((h_pdf_meas (lam + k)).mul hm_rhs_r)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  simp only [Pi.mul_apply, exponentialPDF_of_nonneg hr.le]
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (div_nonneg hk.le (add_pos hlam hk).le)]
  congr 2
  have hlk : lam + k ≠ 0 := (add_pos hlam hk).ne'
  calc k * Real.exp (-(k * r)) * Real.exp (-lam * (Real.toNNReal r : ℝ))
      = k * (Real.exp (-(k * r)) * Real.exp (-lam * r)) := by
          rw [Real.coe_toNNReal r hr.le]; ring
    _ = k * Real.exp (-(k * r) + -lam * r) := by rw [← Real.exp_add]
    _ = k / (lam + k) * ((lam + k) * Real.exp (-((lam + k) * r))) := by
          have heq : -(k * r) + -lam * r = -((lam + k) * r) := by ring
          rw [heq]; field_simp

/-- Shifted Cox Laplace functional for the alternating two-state intensity `altIntensityPath`
starting at time `t : ℝ≥0`, evaluated on test function `g : ℝ≥0 → ℝ≥0∞`:
`𝔼[exp(-∫_0^∞ (1 - exp(-g(t + s))) Λ(t + s) ds)]`. -/
def coxShiftedLaplace (lam k : ℝ) (G : Measure ℝ≥0) (g : ℝ≥0 → ℝ≥0∞) (t : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ ω : (ℕ → ℝ≥0) × (ℕ → ℝ≥0),
    (ENNReal.expNeg
      (∫⁻ s : ℝ≥0, (1 - (ENNReal.expNeg (g (t + s)) : ℝ≥0∞)) *
        ENNReal.ofReal (altIntensityPath lam (fun m ↦ ω.1 m) (fun m ↦ ω.2 m) s)
        ∂TauCeti.nnvolume) : ℝ≥0∞)
    ∂((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure k).prod
      (Measure.infinitePi fun _ : ℕ ↦ G))

/-- Measurability of `coxShiftedLaplace lam k G g` in the time-shift parameter `t : ℝ≥0`. -/
theorem measurable_coxShiftedLaplace {k : ℝ} (hk : 0 < k) (lam : ℝ) (G : Measure ℝ≥0)
    [IsProbabilityMeasure G] {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) :
    Measurable (coxShiftedLaplace lam k G g) := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure k) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hk
  have hI_meas : Measurable fun q : (ℝ≥0 × ((ℕ → ℝ≥0) × (ℕ → ℝ≥0))) × ℝ≥0 ↦
      ENNReal.ofReal (altIntensityPath lam (fun m ↦ q.1.2.1 m) (fun m ↦ q.1.2.2 m) q.2) := by
    have h1 := measurable_altIntensityPath lam
      (U := fun m (ω : (ℕ → ℝ≥0) × (ℕ → ℝ≥0)) ↦ ω.1 m)
      (V := fun m (ω : (ℕ → ℝ≥0) × (ℕ → ℝ≥0)) ↦ ω.2 m)
      (fun m ↦ (measurable_pi_apply m).comp measurable_fst)
      (fun m ↦ (measurable_pi_apply m).comp measurable_snd)
    exact ENNReal.measurable_ofReal.comp
      (h1.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  have hq_meas : Measurable fun q : (ℝ≥0 × ((ℕ → ℝ≥0) × (ℕ → ℝ≥0))) × ℝ≥0 ↦
      (1 - (ENNReal.expNeg (g (q.1.1 + q.2)) : ℝ≥0∞)) *
        ENNReal.ofReal (altIntensityPath lam (fun m ↦ q.1.2.1 m) (fun m ↦ q.1.2.2 m) q.2) := by
    have hg' : Measurable fun q : (ℝ≥0 × ((ℕ → ℝ≥0) × (ℕ → ℝ≥0))) × ℝ≥0 ↦
        g (q.1.1 + q.2) :=
      hg.comp ((measurable_fst.comp measurable_fst).add measurable_snd)
    have hsub : Measurable fun q : (ℝ≥0 × ((ℕ → ℝ≥0) × (ℕ → ℝ≥0))) × ℝ≥0 ↦
        (1 : ℝ≥0∞) - (ENNReal.expNeg (g (q.1.1 + q.2)) : ℝ≥0∞) :=
      measurable_const.sub
        (ENNReal.continuous_coe.measurable.comp (ENNReal.measurable_expNeg.comp hg'))
    exact hsub.mul hI_meas
  have hexp_meas : Measurable fun p : ℝ≥0 × ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) ↦
      (ENNReal.expNeg
        (∫⁻ s : ℝ≥0, (1 - (ENNReal.expNeg (g (p.1 + s)) : ℝ≥0∞)) *
          ENNReal.ofReal (altIntensityPath lam (fun m ↦ p.2.1 m) (fun m ↦ p.2.2 m) s)
          ∂TauCeti.nnvolume) : ℝ≥0∞) :=
    ENNReal.continuous_coe.measurable.comp
      (ENNReal.measurable_expNeg.comp hq_meas.lintegral_prod_right')
  exact hexp_meas.lintegral_prod_right'

/-- Upper bound `coxShiftedLaplace lam k G g t ≤ 1`. -/
theorem coxShiftedLaplace_le_one {k : ℝ} (hk : 0 < k) (lam : ℝ) (G : Measure ℝ≥0)
    [IsProbabilityMeasure G] (g : ℝ≥0 → ℝ≥0∞) (t : ℝ≥0) :
    coxShiftedLaplace lam k G g t ≤ 1 := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure k) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hk
  unfold coxShiftedLaplace
  calc ∫⁻ ω : (ℕ → ℝ≥0) × (ℕ → ℝ≥0),
        (ENNReal.expNeg
          (∫⁻ s : ℝ≥0, (1 - (ENNReal.expNeg (g (t + s)) : ℝ≥0∞)) *
            ENNReal.ofReal (altIntensityPath lam (fun m ↦ ω.1 m) (fun m ↦ ω.2 m) s)
            ∂TauCeti.nnvolume) : ℝ≥0∞)
        ∂((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure k).prod
          (Measure.infinitePi fun _ : ℕ ↦ G))
      ≤ ∫⁻ _ : (ℕ → ℝ≥0) × (ℕ → ℝ≥0), (1 : ℝ≥0∞)
          ∂((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure k).prod
            (Measure.infinitePi fun _ : ℕ ↦ G)) :=
        lintegral_mono fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
    _ ≤ 1 := by rw [lintegral_const, measure_univ, mul_one]

private lemma coxShiftedLaplace_cycle1 {lam k : ℝ} (hk : 0 < k)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) (t : ℝ≥0) :
    coxShiftedLaplace lam k G g t =
      ∫⁻ u : ℝ≥0, ∫⁻ v : ℝ≥0,
        (ENNReal.expNeg (ENNReal.ofReal lam *
          ∫⁻ s : ℝ≥0 in Set.Iio u, (1 - (ENNReal.expNeg (g (t + s)) : ℝ≥0∞)) ∂TauCeti.nnvolume) :
          ℝ≥0∞) *
          coxShiftedLaplace lam k G g (t + u + v) ∂G ∂(TauCeti.Probability.nnrealExpMeasure k) := by
  let μU := TauCeti.Probability.nnrealExpMeasure k
  have : IsProbabilityMeasure μU := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hk
  let P_U := Measure.infinitePi fun _ : ℕ ↦ μU
  let P_V := Measure.infinitePi fun _ : ℕ ↦ G
  let sh : (ℕ → ℝ≥0) → ℝ≥0 × (ℕ → ℝ≥0) := fun x ↦ (x 0, fun m ↦ x (m + 1))
  have hsh_meas : Measurable sh :=
    (measurable_pi_apply 0).prodMk (Measurable.of_eval fun m ↦ measurable_pi_apply (m + 1))
  have hmp_U : MeasurePreserving sh P_U (μU.prod P_U) :=
    ⟨hsh_meas, infinitePi_map_head_tail μU⟩
  have hmp_V : MeasurePreserving sh P_V (G.prod P_V) :=
    ⟨hsh_meas, infinitePi_map_head_tail G⟩
  have hq : Measurable fun s : ℝ≥0 ↦ 1 - (ENNReal.expNeg (g (t + s)) : ℝ≥0∞) :=
    measurable_const.sub (ENNReal.continuous_coe.measurable.comp
      (ENNReal.measurable_expNeg.comp (hg.comp (measurable_const_add t))))
  have hsplit_ω : ∀ ω : (ℕ → ℝ≥0) × (ℕ → ℝ≥0),
      (ENNReal.expNeg
        (∫⁻ s : ℝ≥0, (1 - (ENNReal.expNeg (g (t + s)) : ℝ≥0∞)) *
          ENNReal.ofReal (altIntensityPath lam (fun m ↦ ω.1 m) (fun m ↦ ω.2 m) s)
          ∂TauCeti.nnvolume) : ℝ≥0∞) =
      (ENNReal.expNeg (ENNReal.ofReal lam *
        ∫⁻ s : ℝ≥0 in Set.Iio (ω.1 0),
          (1 - (ENNReal.expNeg (g (t + s)) : ℝ≥0∞)) ∂TauCeti.nnvolume) :
        ℝ≥0∞) *
      (ENNReal.expNeg
        (∫⁻ s : ℝ≥0, (1 - (ENNReal.expNeg (g (t + ω.1 0 + ω.2 0 + s)) : ℝ≥0∞)) *
          ENNReal.ofReal (altIntensityPath lam (fun m ↦ ω.1 (m + 1)) (fun m ↦ ω.2 (m + 1)) s)
          ∂TauCeti.nnvolume) : ℝ≥0∞) := by
    intro ω
    rw [lintegral_altIntensityPath_split lam (fun m ↦ ω.1 m) (fun m ↦ ω.2 m) hq,
      ENNReal.expNeg_add, ENNReal.coe_mul]
    simp only [add_assoc]
  unfold coxShiftedLaplace
  simp_rw [hsplit_ω]
  let Φ (p : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℝ≥0 × (ℕ → ℝ≥0))) : ℝ≥0∞ :=
    (ENNReal.expNeg (ENNReal.ofReal lam *
      ∫⁻ s : ℝ≥0 in Set.Iio p.1.1,
        (1 - (ENNReal.expNeg (g (t + s)) : ℝ≥0∞)) ∂TauCeti.nnvolume) :
      ℝ≥0∞) *
    (ENNReal.expNeg
      (∫⁻ s : ℝ≥0, (1 - (ENNReal.expNeg (g (t + p.1.1 + p.2.1 + s)) : ℝ≥0∞)) *
        ENNReal.ofReal (altIntensityPath lam (fun m ↦ p.1.2 m) (fun m ↦ p.2.2 m) s)
        ∂TauCeti.nnvolume) : ℝ≥0∞)
  have hΦ_meas : Measurable Φ := by
    have h1 : Measurable fun p : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℝ≥0 × (ℕ → ℝ≥0)) ↦
        (ENNReal.expNeg (ENNReal.ofReal lam *
          ∫⁻ s : ℝ≥0 in Set.Iio p.1.1,
            (1 - (ENNReal.expNeg (g (t + s)) : ℝ≥0∞)) ∂TauCeti.nnvolume) :
          ℝ≥0∞) := by
      have h_ind : Measurable fun q : ((ℝ≥0 × (ℕ → ℝ≥0)) × (ℝ≥0 × (ℕ → ℝ≥0))) × ℝ≥0 ↦
          (Set.Iio q.1.1.1).indicator (fun s ↦ 1 - (ENNReal.expNeg (g (t + s)) : ℝ≥0∞)) q.2 :=
        (hq.comp measurable_snd).indicator
          (measurableSet_lt measurable_snd
            (measurable_fst.comp (measurable_fst.comp measurable_fst)))
      have heq_lint_pt : ∀ p : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℝ≥0 × (ℕ → ℝ≥0)),
          (∫⁻ s : ℝ≥0 in Set.Iio p.1.1,
            (1 - (ENNReal.expNeg (g (t + s)) : ℝ≥0∞)) ∂TauCeti.nnvolume) =
          ∫⁻ s : ℝ≥0,
            (Set.Iio p.1.1).indicator (fun s ↦ 1 - (ENNReal.expNeg (g (t + s)) : ℝ≥0∞)) s
            ∂TauCeti.nnvolume := fun p ↦
        (lintegral_indicator measurableSet_Iio
          (fun s ↦ 1 - (ENNReal.expNeg (g (t + s)) : ℝ≥0∞))).symm
      simp_rw [heq_lint_pt]
      exact ENNReal.continuous_coe.measurable.comp
        (ENNReal.measurable_expNeg.comp (h_ind.lintegral_prod_right'.const_mul _))
    have h2 : Measurable fun p : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℝ≥0 × (ℕ → ℝ≥0)) ↦
        (ENNReal.expNeg
          (∫⁻ s : ℝ≥0, (1 - (ENNReal.expNeg (g (t + p.1.1 + p.2.1 + s)) : ℝ≥0∞)) *
            ENNReal.ofReal (altIntensityPath lam (fun m ↦ p.1.2 m) (fun m ↦ p.2.2 m) s)
            ∂TauCeti.nnvolume) : ℝ≥0∞) := by
      have hI : Measurable fun q : ((ℝ≥0 × (ℕ → ℝ≥0)) × (ℝ≥0 × (ℕ → ℝ≥0))) × ℝ≥0 ↦
          ENNReal.ofReal (altIntensityPath lam (fun m ↦ q.1.1.2 m) (fun m ↦ q.1.2.2 m) q.2) := by
        have h1' := measurable_altIntensityPath lam
          (U := fun m (ω : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℝ≥0 × (ℕ → ℝ≥0))) ↦ ω.1.2 m)
          (V := fun m (ω : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℝ≥0 × (ℕ → ℝ≥0))) ↦ ω.2.2 m)
          (fun m ↦ (measurable_pi_apply m).comp (measurable_snd.comp measurable_fst))
          (fun m ↦ (measurable_pi_apply m).comp (measurable_snd.comp measurable_snd))
        exact ENNReal.measurable_ofReal.comp (h1'.comp (measurable_snd.prodMk measurable_fst))
      have hshift_arg : Measurable fun q : ((ℝ≥0 × (ℕ → ℝ≥0)) × (ℝ≥0 × (ℕ → ℝ≥0))) × ℝ≥0 ↦
          q.1.1.1 + q.1.2.1 + q.2 :=
        ((measurable_fst.comp (measurable_fst.comp measurable_fst)).add
          (measurable_fst.comp (measurable_snd.comp measurable_fst))).add measurable_snd
      have hm_first : Measurable fun q : ((ℝ≥0 × (ℕ → ℝ≥0)) × (ℝ≥0 × (ℕ → ℝ≥0))) × ℝ≥0 ↦
          1 - (ENNReal.expNeg (g (t + q.1.1.1 + q.1.2.1 + q.2)) : ℝ≥0∞) := by
        have heq_arg : (fun q : ((ℝ≥0 × (ℕ → ℝ≥0)) × (ℝ≥0 × (ℕ → ℝ≥0))) × ℝ≥0 ↦
            1 - (ENNReal.expNeg (g (t + q.1.1.1 + q.1.2.1 + q.2)) : ℝ≥0∞)) =
            (fun s : ℝ≥0 ↦ 1 - (ENNReal.expNeg (g (t + s)) : ℝ≥0∞)) ∘
              fun q ↦ q.1.1.1 + q.1.2.1 + q.2 := by
          ext q; simp [add_assoc]
        rw [heq_arg]
        exact hq.comp hshift_arg
      have hprod : Measurable fun q : ((ℝ≥0 × (ℕ → ℝ≥0)) × (ℝ≥0 × (ℕ → ℝ≥0))) × ℝ≥0 ↦
          (1 - (ENNReal.expNeg (g (t + q.1.1.1 + q.1.2.1 + q.2)) : ℝ≥0∞)) *
            ENNReal.ofReal (altIntensityPath lam (fun m ↦ q.1.1.2 m) (fun m ↦ q.1.2.2 m) q.2) :=
        hm_first.mul hI
      exact ENNReal.continuous_coe.measurable.comp
        (ENNReal.measurable_expNeg.comp hprod.lintegral_prod_right')
    exact h1.mul h2
  have hcomp_UV :
      (∫⁻ ω : (ℕ → ℝ≥0) × (ℕ → ℝ≥0),
        (ENNReal.expNeg (ENNReal.ofReal lam *
          ∫⁻ s : ℝ≥0 in Set.Iio (ω.1 0),
            (1 - (ENNReal.expNeg (g (t + s)) : ℝ≥0∞)) ∂TauCeti.nnvolume) :
          ℝ≥0∞) *
        (ENNReal.expNeg
          (∫⁻ s : ℝ≥0, (1 - (ENNReal.expNeg (g (t + ω.1 0 + ω.2 0 + s)) : ℝ≥0∞)) *
            ENNReal.ofReal (altIntensityPath lam (fun m ↦ ω.1 (m + 1)) (fun m ↦ ω.2 (m + 1)) s)
            ∂TauCeti.nnvolume) : ℝ≥0∞) ∂(P_U.prod P_V)) =
      ∫⁻ p : (ℝ≥0 × (ℕ → ℝ≥0)) × (ℝ≥0 × (ℕ → ℝ≥0)), Φ p ∂((μU.prod P_U).prod (G.prod P_V)) := by
    have hmp_prod : MeasurePreserving (Prod.map sh sh) (P_U.prod P_V)
        ((μU.prod P_U).prod (G.prod P_V)) := hmp_U.prod hmp_V
    rw [← hmp_prod.lintegral_comp hΦ_meas]
    rfl
  rw [hcomp_UV, lintegral_prod _ hΦ_meas.aemeasurable,
    lintegral_prod _ hΦ_meas.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun u ↦ ?_
  have hm_swap1 : AEMeasurable
      (Function.uncurry fun (u' : ℕ → ℝ≥0) (q : ℝ≥0 × (ℕ → ℝ≥0)) ↦ Φ ((u, u'), q))
      (P_U.prod (G.prod P_V)) :=
    (hΦ_meas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable
  have hm_outer1 : AEMeasurable
      (fun q : ℝ≥0 × (ℕ → ℝ≥0) ↦ ∫⁻ u' : ℕ → ℝ≥0, Φ ((u, u'), q) ∂P_U) (G.prod P_V) :=
    ((hΦ_meas.comp
      ((measurable_const.prodMk measurable_fst).prodMk
        measurable_snd)).lintegral_prod_left').aemeasurable
  rw [lintegral_lintegral_swap hm_swap1, lintegral_prod _ hm_outer1]
  refine lintegral_congr fun v ↦ ?_
  dsimp only [Φ]
  have hm_inner_u' : ∀ y : ℕ → ℝ≥0, Measurable fun u' : ℕ → ℝ≥0 ↦
      (ENNReal.expNeg
        (∫⁻ s : ℝ≥0, (1 - (ENNReal.expNeg (g (t + u + v + s)) : ℝ≥0∞)) *
          ENNReal.ofReal (altIntensityPath lam (fun m ↦ u' m) (fun m ↦ y m) s)
          ∂TauCeti.nnvolume) : ℝ≥0∞) := by
    intro y
    have hI := measurable_altIntensityPath lam
      (U := fun m (u' : ℕ → ℝ≥0) ↦ u' m)
      (V := fun m (_ : ℕ → ℝ≥0) ↦ y m)
      (fun m ↦ measurable_pi_apply m)
      (fun _ ↦ measurable_const)
    have hq' : Measurable fun p : (ℕ → ℝ≥0) × ℝ≥0 ↦
        (1 - (ENNReal.expNeg (g (t + u + v + p.2)) : ℝ≥0∞)) *
          ENNReal.ofReal (altIntensityPath lam (fun m ↦ p.1 m) (fun m ↦ y m) p.2) :=
      (measurable_const.sub (ENNReal.continuous_coe.measurable.comp
        (ENNReal.measurable_expNeg.comp
          (hg.comp ((measurable_const_add (t + u + v)).comp measurable_snd))))).mul
        (ENNReal.measurable_ofReal.comp (hI.comp (measurable_snd.prodMk measurable_fst)))
    exact ENNReal.continuous_coe.measurable.comp
      (ENNReal.measurable_expNeg.comp hq'.lintegral_prod_right')
  have hm_pair_uv : Measurable fun q : (ℕ → ℝ≥0) × (ℕ → ℝ≥0) ↦
      (ENNReal.expNeg
        (∫⁻ s : ℝ≥0, (1 - (ENNReal.expNeg (g (t + u + v + s)) : ℝ≥0∞)) *
          ENNReal.ofReal (altIntensityPath lam (fun m ↦ q.1 m) (fun m ↦ q.2 m) s)
          ∂TauCeti.nnvolume) : ℝ≥0∞) := by
    have hI := measurable_altIntensityPath lam
      (U := fun m (q : (ℕ → ℝ≥0) × (ℕ → ℝ≥0)) ↦ q.1 m)
      (V := fun m (q : (ℕ → ℝ≥0) × (ℕ → ℝ≥0)) ↦ q.2 m)
      (fun m ↦ (measurable_pi_apply m).comp measurable_fst)
      (fun m ↦ (measurable_pi_apply m).comp measurable_snd)
    have hq' : Measurable fun p : ((ℕ → ℝ≥0) × (ℕ → ℝ≥0)) × ℝ≥0 ↦
        (1 - (ENNReal.expNeg (g (t + u + v + p.2)) : ℝ≥0∞)) *
          ENNReal.ofReal (altIntensityPath lam (fun m ↦ p.1.1 m) (fun m ↦ p.1.2 m) p.2) :=
      (measurable_const.sub (ENNReal.continuous_coe.measurable.comp
        (ENNReal.measurable_expNeg.comp
          (hg.comp ((measurable_const_add (t + u + v)).comp measurable_snd))))).mul
        (ENNReal.measurable_ofReal.comp (hI.comp (measurable_snd.prodMk measurable_fst)))
    exact ENNReal.continuous_coe.measurable.comp
      (ENNReal.measurable_expNeg.comp hq'.lintegral_prod_right')
  have h_pull_c : ∀ y : ℕ → ℝ≥0,
      (∫⁻ u' : ℕ → ℝ≥0,
        (ENNReal.expNeg (ENNReal.ofReal lam *
          ∫⁻ s : ℝ≥0 in Set.Iio u, (1 - (ENNReal.expNeg (g (t + s)) : ℝ≥0∞)) ∂TauCeti.nnvolume) :
          ℝ≥0∞) *
        (ENNReal.expNeg
          (∫⁻ s : ℝ≥0, (1 - (ENNReal.expNeg (g (t + u + v + s)) : ℝ≥0∞)) *
            ENNReal.ofReal (altIntensityPath lam (fun m ↦ u' m) (fun m ↦ y m) s)
            ∂TauCeti.nnvolume) : ℝ≥0∞) ∂P_U) =
      (ENNReal.expNeg (ENNReal.ofReal lam *
        ∫⁻ s : ℝ≥0 in Set.Iio u, (1 - (ENNReal.expNeg (g (t + s)) : ℝ≥0∞)) ∂TauCeti.nnvolume) :
        ℝ≥0∞) *
      ∫⁻ u' : ℕ → ℝ≥0,
        (ENNReal.expNeg
          (∫⁻ s : ℝ≥0, (1 - (ENNReal.expNeg (g (t + u + v + s)) : ℝ≥0∞)) *
            ENNReal.ofReal (altIntensityPath lam (fun m ↦ u' m) (fun m ↦ y m) s)
            ∂TauCeti.nnvolume) : ℝ≥0∞) ∂P_U := fun y ↦
    lintegral_const_mul _ (hm_inner_u' y)
  rw [lintegral_congr h_pull_c, lintegral_const_mul _ hm_pair_uv.lintegral_prod_left',
    ← lintegral_prod_symm _ hm_pair_uv.aemeasurable]

private lemma ennreal_tsum_zero_add (f : ℕ → ℝ≥0∞) :
    ∑' m : ℕ, f m = f 0 + ∑' m : ℕ, f (m + 1) := by
  simp only [tsum_eq_iSup_sum]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun s ↦ ?_
    let t := s.preimage Nat.succ Nat.succ_injective.injOn
    have himg : ∑ m ∈ t, f (m + 1) = ∑ k ∈ t.image Nat.succ, f k :=
      (Finset.sum_image Nat.succ_injective.injOn).symm
    have hsub : ∑ m ∈ s, f m ≤ f 0 + ∑ m ∈ t, f (m + 1) := by
      by_cases h0 : 0 ∈ s
      · rw [← Finset.add_sum_erase s f h0, himg]
        refine add_le_add_right (Finset.sum_le_sum_of_subset fun x hx ↦ ?_) _
        have hxne : x ≠ 0 := (Finset.mem_erase.mp hx).1
        refine Finset.mem_image.mpr ⟨x - 1, Finset.mem_preimage.mpr ?_,
          Nat.succ_pred_eq_of_ne_zero hxne⟩
        rw [Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hxne)]
        exact (Finset.mem_erase.mp hx).2
      · refine le_add_of_nonneg_of_le bot_le ?_
        rw [himg]
        refine Finset.sum_le_sum_of_subset fun x hx ↦ ?_
        have hxne : x ≠ 0 := by rintro rfl; exact h0 hx
        refine Finset.mem_image.mpr ⟨x - 1, Finset.mem_preimage.mpr ?_,
          Nat.succ_pred_eq_of_ne_zero hxne⟩
        rwa [Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hxne)]
    exact hsub.trans (add_le_add_right (le_iSup (fun u : Finset ℕ ↦ ∑ m ∈ u, f (m + 1)) t) _)
  · rw [ENNReal.add_iSup]
    refine iSup_le fun t ↦ ?_
    calc f 0 + ∑ m ∈ t, f (m + 1)
        = ∑ m ∈ insert 0 (t.image Nat.succ), f m := by
            rw [Finset.sum_insert (by simp), Finset.sum_image Nat.succ_injective.injOn]
      _ ≤ ⨆ s : Finset ℕ, ∑ m ∈ s, f m := le_iSup (fun s : Finset ℕ ↦ ∑ m ∈ s, f m) _

private lemma coxShiftedLaplace_inner_split {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g)
    (t u : ℝ≥0) :
    (∫⁻ e : ℕ → ℝ≥0,
      (ENNReal.expNeg (∑' m : ℕ, (Set.Iio u).indicator (fun s ↦ g (t + s))
        (TauCeti.Probability.arrival (fun j (w : ℕ → ℝ≥0) ↦ w j) (m + 1) e)) : ℝ≥0∞)
      ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure lam)) *
    (∫⁻ v : ℝ≥0, coxShiftedLaplace lam k G g (t + u + v) ∂G) =
    ∫⁻ e₀ : ℝ≥0,
      (({w : ℝ≥0 | u ≤ w}).indicator
          (fun _ ↦ ∫⁻ v : ℝ≥0, coxShiftedLaplace lam k G g (t + u + v) ∂G) e₀ +
        ({w : ℝ≥0 | w < u}).indicator (fun w ↦
          ENNReal.expNeg (g (t + w)) *
            (∫⁻ e' : ℕ → ℝ≥0,
              ENNReal.expNeg (∑' m : ℕ, (Set.Iio (u - w)).indicator (fun s ↦ g (t + w + s))
                (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) e'))
              ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure lam)) *
            (∫⁻ v : ℝ≥0, coxShiftedLaplace lam k G g (t + u + v) ∂G)) e₀)
      ∂(TauCeti.Probability.nnrealExpMeasure lam) := by
  let μE := TauCeti.Probability.nnrealExpMeasure lam
  have : IsProbabilityMeasure μE := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hlam
  let P_E := Measure.infinitePi fun _ : ℕ ↦ μE
  have hM_meas := measurable_coxShiftedLaplace hk lam G hg
  have hq : Measurable fun s : ℝ≥0 ↦ g (t + s) := hg.comp (measurable_const_add t)
  let sh : (ℕ → ℝ≥0) → ℝ≥0 × (ℕ → ℝ≥0) := fun e ↦ (e 0, fun m ↦ e (m + 1))
  have hsh_meas : Measurable sh :=
    (measurable_pi_apply 0).prodMk (Measurable.of_eval fun m ↦ measurable_pi_apply (m + 1))
  have hmp_E : MeasurePreserving sh P_E (μE.prod P_E) :=
    ⟨hsh_meas, infinitePi_map_head_tail μE⟩
  let H_off_u : ℝ≥0∞ := ∫⁻ v : ℝ≥0, coxShiftedLaplace lam k G g (t + u + v) ∂G
  have harr : ∀ m : ℕ,
      Measurable (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1)) :=
    fun m ↦ TauCeti.Probability.measurable_arrival (fun j ↦ measurable_pi_apply j) (m + 1)
  have hsplit_sum : ∀ e : ℕ → ℝ≥0,
      (ENNReal.expNeg (∑' m : ℕ, (Set.Iio u).indicator (fun s ↦ g (t + s))
        (TauCeti.Probability.arrival (fun j (w : ℕ → ℝ≥0) ↦ w j) (m + 1) e)) : ℝ≥0∞) =
      (ENNReal.expNeg ((Set.Iio u).indicator (fun s ↦ g (t + s)) (e 0)) : ℝ≥0∞) *
      (ENNReal.expNeg (∑' m : ℕ, (Set.Iio u).indicator (fun s ↦ g (t + s))
        (e 0 + TauCeti.Probability.arrival (fun j (w : ℕ → ℝ≥0) ↦ w (j + 1)) (m + 1) e)) :
        ℝ≥0∞) := by
    intro e
    let seq : ℕ → ℝ≥0∞ := fun m ↦ (Set.Iio u).indicator (fun s ↦ g (t + s))
      (TauCeti.Probability.arrival (fun j (w : ℕ → ℝ≥0) ↦ w j) (m + 1) e)
    have hts : ∑' m : ℕ, seq m = seq 0 + ∑' m : ℕ, seq (m + 1) :=
      ennreal_tsum_zero_add seq
    have harr_shift : ∀ m : ℕ,
        TauCeti.Probability.arrival (fun j (w : ℕ → ℝ≥0) ↦ w j) (m + 1) e =
        e 0 + TauCeti.Probability.arrival (fun j (w : ℕ → ℝ≥0) ↦ w (j + 1)) m e := by
      intro m
      induction m with
      | zero =>
          simp only [TauCeti.Probability.arrival_succ, TauCeti.Probability.arrival_zero,
            zero_add, add_zero]
      | succ m ih =>
          rw [TauCeti.Probability.arrival_succ, ih,
            TauCeti.Probability.arrival_succ, add_assoc]
    rw [hts, ENNReal.expNeg_add, ENNReal.coe_mul]
    simp only [seq, harr_shift, TauCeti.Probability.arrival_zero, add_zero]
  simp_rw [hsplit_sum]
  have hq_ind : Measurable ((Set.Iio u).indicator (fun s ↦ g (t + s))) :=
    hq.indicator measurableSet_Iio
  have hm_prod : Measurable fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦
      (ENNReal.expNeg ((Set.Iio u).indicator (fun s ↦ g (t + s)) p.1) : ℝ≥0∞) *
      (ENNReal.expNeg (∑' m : ℕ, (Set.Iio u).indicator (fun s ↦ g (t + s))
        (p.1 + TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) p.2)) :
        ℝ≥0∞) := by
    have h1 : Measurable fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦
        (ENNReal.expNeg ((Set.Iio u).indicator (fun s ↦ g (t + s)) p.1) : ℝ≥0∞) :=
      ENNReal.continuous_coe.measurable.comp
        (ENNReal.measurable_expNeg.comp (hq_ind.comp measurable_fst))
    have hsum : Measurable fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦
        ∑' m : ℕ, (Set.Iio u).indicator (fun s ↦ g (t + s))
          (p.1 + TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) p.2) :=
      Measurable.tsum fun m ↦ hq_ind.comp (measurable_fst.add ((harr m).comp measurable_snd))
    have h2 : Measurable fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦
        (ENNReal.expNeg (∑' m : ℕ, (Set.Iio u).indicator (fun s ↦ g (t + s))
          (p.1 + TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) p.2)) :
          ℝ≥0∞) :=
      ENNReal.continuous_coe.measurable.comp (ENNReal.measurable_expNeg.comp hsum)
    exact h1.mul h2
  have hcomp_E :
      (∫⁻ e : ℕ → ℝ≥0,
        (ENNReal.expNeg ((Set.Iio u).indicator (fun s ↦ g (t + s)) (e 0)) : ℝ≥0∞) *
        (ENNReal.expNeg (∑' m : ℕ, (Set.Iio u).indicator (fun s ↦ g (t + s))
          (e 0 + TauCeti.Probability.arrival (fun j (w : ℕ → ℝ≥0) ↦ w (j + 1)) (m + 1) e)) :
          ℝ≥0∞) ∂P_E) =
      ∫⁻ p : ℝ≥0 × (ℕ → ℝ≥0),
        (ENNReal.expNeg ((Set.Iio u).indicator (fun s ↦ g (t + s)) p.1) : ℝ≥0∞) *
        (ENNReal.expNeg (∑' m : ℕ, (Set.Iio u).indicator (fun s ↦ g (t + s))
          (p.1 + TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) p.2)) :
          ℝ≥0∞) ∂(μE.prod P_E) := by
    rw [← hmp_E.lintegral_comp hm_prod]
    refine lintegral_congr fun a ↦ ?_
    have harr_eq : ∀ k : ℕ,
        TauCeti.Probability.arrival (fun j (w : ℕ → ℝ≥0) ↦ w (j + 1)) k a =
        TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) k (fun m ↦ a (m + 1)) := by
      intro k
      induction k with
      | zero => simp [TauCeti.Probability.arrival_zero]
      | succ k ih => simp [TauCeti.Probability.arrival_succ, ih]
    simp only [sh, harr_eq]
  have hinner_meas : Measurable fun e₀ : ℝ≥0 ↦
      ∫⁻ z : ℕ → ℝ≥0,
        (ENNReal.expNeg (∑' m : ℕ, (Set.Iio u).indicator (fun s ↦ g (t + s))
          (e₀ + TauCeti.Probability.arrival (fun j (y : ℕ → ℝ≥0) ↦ y j) (m + 1) z)) :
          ℝ≥0∞) ∂P_E := by
    have hsum : Measurable fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦
        ∑' m : ℕ, (Set.Iio u).indicator (fun s ↦ g (t + s))
          (p.1 + TauCeti.Probability.arrival (fun j (y : ℕ → ℝ≥0) ↦ y j) (m + 1) p.2) :=
      Measurable.tsum fun m ↦ hq_ind.comp (measurable_fst.add ((harr m).comp measurable_snd))
    exact (ENNReal.continuous_coe.measurable.comp
      (ENNReal.measurable_expNeg.comp hsum)).lintegral_prod_right'
  rw [hcomp_E, lintegral_prod _ hm_prod.aemeasurable]
  have hpull_e0 :
      (∫⁻ x : ℝ≥0, ∫⁻ y : ℕ → ℝ≥0,
        (ENNReal.expNeg ((Set.Iio u).indicator (fun s ↦ g (t + s)) x) : ℝ≥0∞) *
        (ENNReal.expNeg (∑' m : ℕ, (Set.Iio u).indicator (fun s ↦ g (t + s))
          (x + TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) y)) :
          ℝ≥0∞) ∂P_E ∂μE) =
      ∫⁻ e₀ : ℝ≥0,
        (ENNReal.expNeg ((Set.Iio u).indicator (fun s ↦ g (t + s)) e₀) : ℝ≥0∞) *
        (∫⁻ y : ℕ → ℝ≥0,
          (ENNReal.expNeg (∑' m : ℕ, (Set.Iio u).indicator (fun s ↦ g (t + s))
            (e₀ + TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) y)) :
            ℝ≥0∞) ∂P_E) ∂μE := by
    refine lintegral_congr fun e₀ ↦ ?_
    have hm_y : Measurable fun y : ℕ → ℝ≥0 ↦
        (ENNReal.expNeg (∑' m : ℕ, (Set.Iio u).indicator (fun s ↦ g (t + s))
          (e₀ + TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) y)) :
          ℝ≥0∞) := by
      have hsum : Measurable fun y : ℕ → ℝ≥0 ↦
          ∑' m : ℕ, (Set.Iio u).indicator (fun s ↦ g (t + s))
            (e₀ + TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) y) :=
        Measurable.tsum fun m ↦ hq_ind.comp ((measurable_const_add e₀).comp (harr m))
      exact ENNReal.continuous_coe.measurable.comp (ENNReal.measurable_expNeg.comp hsum)
    exact lintegral_const_mul _ hm_y
  have hprod_e0_meas : Measurable fun e₀ : ℝ≥0 ↦
      (ENNReal.expNeg ((Set.Iio u).indicator (fun s ↦ g (t + s)) e₀) : ℝ≥0∞) *
        ∫⁻ y : ℕ → ℝ≥0,
          (ENNReal.expNeg (∑' m : ℕ, (Set.Iio u).indicator (fun s ↦ g (t + s))
            (e₀ + TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) y)) :
            ℝ≥0∞) ∂P_E :=
    (ENNReal.continuous_coe.measurable.comp
      (ENNReal.measurable_expNeg.comp hq_ind)).mul hinner_meas
  rw [hpull_e0, ← lintegral_mul_const H_off_u hprod_e0_meas]
  refine lintegral_congr fun e₀ ↦ ?_
  by_cases hlt : e₀ < u
  · have hnle : ¬ u ≤ e₀ := not_le.mpr hlt
    simp only [Set.mem_ofPred_eq, hnle, not_false_eq_true, Set.indicator_of_notMem, zero_add,
      hlt, Set.indicator_of_mem, Set.mem_Iio]
    have hterm_eq : ∀ (e' : ℕ → ℝ≥0) (m : ℕ),
        (Set.Iio u).indicator (fun s ↦ g (t + s))
          (e₀ + TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) e') =
        (Set.Iio (u - e₀)).indicator (fun s ↦ g (t + e₀ + s))
          (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) e') := by
      intro e' m
      let a := TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) e'
      by_cases ha : a < u - e₀
      · have ha' : e₀ + a < u :=
          add_tsub_cancel_of_le hlt.le ▸ add_lt_add_of_le_of_lt le_rfl ha
        rw [Set.indicator_of_mem ha', Set.indicator_of_mem ha, add_assoc]
      · have ha' : ¬ e₀ + a < u := fun h ↦ ha (lt_tsub_iff_left.mpr h)
        rw [Set.indicator_of_notMem ha', Set.indicator_of_notMem ha]
    simp_rw [hterm_eq]
    dsimp only [P_E, μE, H_off_u]
  · have hle : u ≤ e₀ := not_lt.mp hlt
    simp only [Set.mem_ofPred_eq, hle, Set.indicator_of_mem, hlt, not_false_eq_true,
      Set.indicator_of_notMem, add_zero, Set.mem_Iio, ENNReal.expNeg_zero, ENNReal.coe_one,
      one_mul]
    have hzero : ∀ (e' : ℕ → ℝ≥0) (m : ℕ),
        (Set.Iio u).indicator (fun s ↦ g (t + s))
          (e₀ + TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) e') = 0 := by
      intro e' m
      exact Set.indicator_of_notMem (not_lt.mpr (hle.trans le_self_add)) _
    simp_rw [hzero, tsum_zero, ENNReal.expNeg_zero, ENNReal.coe_one]
    rw [lintegral_const, measure_univ, mul_one, one_mul]

private lemma coxShiftedLaplace_on_part {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) (t : ℝ≥0) :
    (∫⁻ p : ℝ≥0 × ℝ≥0, ({q : ℝ≥0 × ℝ≥0 | q.2 < q.1}.indicator (fun q ↦
      ENNReal.expNeg (g (t + q.2)) *
        (∫⁻ e' : ℕ → ℝ≥0,
          ENNReal.expNeg (∑' m : ℕ, (Set.Iio (q.1 - q.2)).indicator (fun s ↦ g (t + q.2 + s))
            (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) e'))
          ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure lam)) *
        (∫⁻ v : ℝ≥0, coxShiftedLaplace lam k G g (t + q.1 + v) ∂G)) p)
      ∂((TauCeti.Probability.nnrealExpMeasure k).prod (TauCeti.Probability.nnrealExpMeasure lam))) =
    ENNReal.ofReal (lam / (lam + k)) *
      (∫⁻ w : ℝ≥0, ENNReal.expNeg (g (t + w)) * coxShiftedLaplace lam k G g (t + w)
        ∂(TauCeti.Probability.nnrealExpMeasure (lam + k))) := by
  let μU := TauCeti.Probability.nnrealExpMeasure k
  let μE := TauCeti.Probability.nnrealExpMeasure lam
  let μX := TauCeti.Probability.nnrealExpMeasure (lam + k)
  have : IsProbabilityMeasure μU := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hk
  have : IsProbabilityMeasure μE := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hlam
  have : IsProbabilityMeasure μX :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure (add_pos hlam hk)
  let P_E := Measure.infinitePi fun _ : ℕ ↦ μE
  have hM_meas := measurable_coxShiftedLaplace hk lam G hg
  let H_off (u : ℝ≥0) : ℝ≥0∞ := ∫⁻ v : ℝ≥0, coxShiftedLaplace lam k G g (t + u + v) ∂G
  have hH_off_meas : Measurable H_off :=
    (hM_meas.comp ((measurable_const.add measurable_fst).add measurable_snd)).lintegral_prod_right'
  have harr : ∀ m : ℕ,
      Measurable (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1)) :=
    fun m ↦ TauCeti.Probability.measurable_arrival (fun j ↦ measurable_pi_apply j) (m + 1)
  have hmB_pair : Measurable ({q : ℝ≥0 × ℝ≥0 | q.2 < q.1}.indicator (fun q ↦
      ENNReal.expNeg (g (t + q.2)) *
        (∫⁻ e' : ℕ → ℝ≥0,
          ENNReal.expNeg (∑' m : ℕ, (Set.Iio (q.1 - q.2)).indicator (fun s ↦ g (t + q.2 + s))
            (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) e')) ∂P_E) *
        H_off q.1)) := by
    have hind_q : Measurable fun q : (ℝ≥0 × ℝ≥0) × (ℕ → ℝ≥0) ↦
        ∑' m : ℕ, ({r : (ℝ≥0 × ℝ≥0) × (ℕ → ℝ≥0) |
          TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) r.2 <
            r.1.1 - r.1.2}).indicator
          (fun r ↦ g (t + r.1.2 +
            TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) r.2)) q :=
      Measurable.tsum fun m ↦
        (hg.comp ((measurable_const.add (measurable_snd.comp measurable_fst)).add
          ((harr m).comp measurable_snd))).indicator
          (measurableSet_lt ((harr m).comp measurable_snd)
            ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst)))
    have hlint_q : Measurable fun q : ℝ≥0 × ℝ≥0 ↦
        ∫⁻ e' : ℕ → ℝ≥0,
          ENNReal.expNeg (∑' m : ℕ, (Set.Iio (q.1 - q.2)).indicator (fun s ↦ g (t + q.2 + s))
            (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) e')) ∂P_E := by
      have heq2 : (fun q : ℝ≥0 × ℝ≥0 ↦
          ∫⁻ e' : ℕ → ℝ≥0,
            ENNReal.expNeg (∑' m : ℕ, (Set.Iio (q.1 - q.2)).indicator (fun s ↦ g (t + q.2 + s))
              (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) e')) ∂P_E) =
          fun q : ℝ≥0 × ℝ≥0 ↦ ∫⁻ e' : ℕ → ℝ≥0,
            (ENNReal.expNeg (∑' m : ℕ, ({r : (ℝ≥0 × ℝ≥0) × (ℕ → ℝ≥0) |
              TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) r.2 <
                r.1.1 - r.1.2}).indicator
              (fun r ↦ g (t + r.1.2 +
                TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) r.2))
              (q, e')) : ℝ≥0∞) ∂P_E := by
        ext q; refine lintegral_congr fun e' ↦ ?_; congr 2
      rw [heq2]
      exact (ENNReal.continuous_coe.measurable.comp
        (ENNReal.measurable_expNeg.comp hind_q)).lintegral_prod_right'
    have h1 : Measurable fun q : ℝ≥0 × ℝ≥0 ↦ (ENNReal.expNeg (g (t + q.2)) : ℝ≥0∞) :=
      ENNReal.continuous_coe.measurable.comp
        (ENNReal.measurable_expNeg.comp (hg.comp (measurable_const.add measurable_snd)))
    exact ((h1.mul hlint_q).mul (hH_off_meas.comp measurable_fst)).indicator
      (measurableSet_lt measurable_snd measurable_fst)
  have hlint_q : Measurable fun q : ℝ≥0 × ℝ≥0 ↦
      ∫⁻ e' : ℕ → ℝ≥0,
        ENNReal.expNeg (∑' m : ℕ, (Set.Iio (q.1 - q.2)).indicator (fun s ↦ g (t + q.2 + s))
          (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) e')) ∂P_E := by
    have hind_q : Measurable fun q : (ℝ≥0 × ℝ≥0) × (ℕ → ℝ≥0) ↦
        ∑' m : ℕ, ({r : (ℝ≥0 × ℝ≥0) × (ℕ → ℝ≥0) |
          TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) r.2 <
            r.1.1 - r.1.2}).indicator
          (fun r ↦ g (t + r.1.2 +
            TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) r.2)) q :=
      Measurable.tsum fun m ↦
        (hg.comp ((measurable_const.add (measurable_snd.comp measurable_fst)).add
          ((harr m).comp measurable_snd))).indicator
          (measurableSet_lt ((harr m).comp measurable_snd)
            ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst)))
    have heq2 : (fun q : ℝ≥0 × ℝ≥0 ↦
        ∫⁻ e' : ℕ → ℝ≥0,
          ENNReal.expNeg (∑' m : ℕ, (Set.Iio (q.1 - q.2)).indicator (fun s ↦ g (t + q.2 + s))
            (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) e')) ∂P_E) =
        fun q : ℝ≥0 × ℝ≥0 ↦ ∫⁻ e' : ℕ → ℝ≥0,
          (ENNReal.expNeg (∑' m : ℕ, ({r : (ℝ≥0 × ℝ≥0) × (ℕ → ℝ≥0) |
            TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) r.2 <
              r.1.1 - r.1.2}).indicator
            (fun r ↦ g (t + r.1.2 +
              TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) r.2))
            (q, e')) : ℝ≥0∞) ∂P_E := by
      ext q; refine lintegral_congr fun e' ↦ ?_; congr 2
    rw [heq2]
    exact (ENNReal.continuous_coe.measurable.comp
      (ENNReal.measurable_expNeg.comp hind_q)).lintegral_prod_right'
  rw [lintegral_prod_symm _ hmB_pair.aemeasurable]
  have h_e0 : ∀ e₀ : ℝ≥0,
      (∫⁻ u : ℝ≥0, ({q : ℝ≥0 × ℝ≥0 | q.2 < q.1}).indicator (fun q ↦
        ENNReal.expNeg (g (t + q.2)) *
          (∫⁻ e' : ℕ → ℝ≥0,
            ENNReal.expNeg (∑' m : ℕ, (Set.Iio (q.1 - q.2)).indicator (fun s ↦ g (t + q.2 + s))
              (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) e')) ∂P_E) *
          H_off q.1) (u, e₀) ∂μU) =
      ENNReal.expNeg (g (t + e₀)) * ENNReal.ofReal (Real.exp (-k * (e₀ : ℝ))) *
        coxShiftedLaplace lam k G g (t + e₀) := by
    intro e₀
    have hind_Ioi : (fun u : ℝ≥0 ↦ ({q : ℝ≥0 × ℝ≥0 | q.2 < q.1}).indicator (fun q ↦
        ENNReal.expNeg (g (t + q.2)) *
          (∫⁻ e' : ℕ → ℝ≥0,
            ENNReal.expNeg (∑' m : ℕ, (Set.Iio (q.1 - q.2)).indicator (fun s ↦ g (t + q.2 + s))
              (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) e')) ∂P_E) *
          H_off q.1) (u, e₀)) =
        (Set.Ioi e₀).indicator (fun u ↦
          ENNReal.expNeg (g (t + e₀)) *
            (∫⁻ e' : ℕ → ℝ≥0,
              ENNReal.expNeg (∑' m : ℕ, (Set.Iio (u - e₀)).indicator (fun s ↦ g (t + e₀ + s))
                (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) e')) ∂P_E) *
            H_off u) := by
      ext u; by_cases hu : e₀ < u <;> simp [hu]
    have hm_u : Measurable fun u : ℝ≥0 ↦
        (ENNReal.expNeg (g (t + e₀)) : ℝ≥0∞) *
          (∫⁻ e' : ℕ → ℝ≥0,
            ENNReal.expNeg (∑' m : ℕ, (Set.Iio (u - e₀)).indicator (fun s ↦ g (t + e₀ + s))
              (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) e')) ∂P_E) *
          H_off u :=
      (measurable_const.mul (hlint_q.comp (measurable_id.prodMk measurable_const))).mul hH_off_meas
    rw [hind_Ioi, lintegral_indicator measurableSet_Ioi,
      nnrealExpMeasure_add_split hk hm_u e₀]
    have hshift_u : ∀ s : ℝ≥0,
        (ENNReal.expNeg (g (t + e₀)) : ℝ≥0∞) *
          (∫⁻ e' : ℕ → ℝ≥0,
            ENNReal.expNeg (∑' m : ℕ, (Set.Iio (e₀ + s - e₀)).indicator (fun r ↦ g (t + e₀ + r))
              (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) e')) ∂P_E) *
          H_off (e₀ + s) =
        (ENNReal.expNeg (g (t + e₀)) : ℝ≥0∞) *
          ((∫⁻ e' : ℕ → ℝ≥0,
            ENNReal.expNeg (∑' m : ℕ, (Set.Iio s).indicator (fun r ↦ g (t + e₀ + r))
              (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) e')) ∂P_E) *
            (∫⁻ v : ℝ≥0, coxShiftedLaplace lam k G g (t + e₀ + s + v) ∂G)) := by
      intro s
      dsimp only [H_off]
      simp only [add_tsub_cancel_left, add_assoc, mul_assoc]
    have h_inner_congr :
        (∫⁻ s : ℝ≥0,
          (ENNReal.expNeg (g (t + e₀)) : ℝ≥0∞) *
            (∫⁻ e' : ℕ → ℝ≥0,
              ENNReal.expNeg (∑' m : ℕ, (Set.Iio (e₀ + s - e₀)).indicator (fun r ↦ g (t + e₀ + r))
                (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) e')) ∂P_E) *
            H_off (e₀ + s) ∂μU) =
        ∫⁻ s : ℝ≥0,
          (ENNReal.expNeg (g (t + e₀)) : ℝ≥0∞) *
            ((∫⁻ e' : ℕ → ℝ≥0,
              ENNReal.expNeg (∑' m : ℕ, (Set.Iio s).indicator (fun r ↦ g (t + e₀ + r))
                (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) e')) ∂P_E) *
              (∫⁻ v : ℝ≥0, coxShiftedLaplace lam k G g (t + e₀ + s + v) ∂G)) ∂μU :=
      lintegral_congr hshift_u
    have hm_s1 : Measurable fun s : ℝ≥0 ↦
        ∫⁻ e' : ℕ → ℝ≥0,
          ENNReal.expNeg (∑' m : ℕ, (Set.Iio s).indicator (fun r ↦ g (t + e₀ + r))
            (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) e')) ∂P_E := by
      have heq_s : (fun s : ℝ≥0 ↦
          ∫⁻ e' : ℕ → ℝ≥0,
            ENNReal.expNeg (∑' m : ℕ, (Set.Iio s).indicator (fun r ↦ g (t + e₀ + r))
              (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) e')) ∂P_E) =
          fun s : ℝ≥0 ↦
            (fun q : ℝ≥0 × ℝ≥0 ↦
              ∫⁻ e' : ℕ → ℝ≥0,
                ENNReal.expNeg (∑' m : ℕ, (Set.Iio (q.1 - q.2)).indicator (fun r ↦ g (t + q.2 + r))
                  (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) e')) ∂P_E)
              (e₀ + s, e₀) := by
        ext s; simp only [add_tsub_cancel_left]
      rw [heq_s]
      exact hlint_q.comp ((measurable_const_add e₀).prodMk measurable_const)
    have hm_s2 : Measurable fun s : ℝ≥0 ↦
        ∫⁻ v : ℝ≥0, coxShiftedLaplace lam k G g (t + e₀ + s + v) ∂G :=
      (hM_meas.comp
        ((measurable_const.add measurable_fst).add measurable_snd)).lintegral_prod_right'
    have hm_s : Measurable fun s : ℝ≥0 ↦
        (∫⁻ e' : ℕ → ℝ≥0,
          ENNReal.expNeg (∑' m : ℕ, (Set.Iio s).indicator (fun r ↦ g (t + e₀ + r))
            (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) e')) ∂P_E) *
          (∫⁻ v : ℝ≥0, coxShiftedLaplace lam k G g (t + e₀ + s + v) ∂G) :=
      hm_s1.mul hm_s2
    have hm_v : ∀ s : ℝ≥0, Measurable fun v : ℝ≥0 ↦
        coxShiftedLaplace lam k G g (t + e₀ + s + v) :=
      fun s ↦ hM_meas.comp (measurable_const_add (t + e₀ + s))
    rw [h_inner_congr, lintegral_const_mul _ hm_s, ← mul_assoc, mul_comm (ENNReal.ofReal _)]
    congr 1
    rw [coxShiftedLaplace_cycle1 hk G hg (t + e₀)]
    refine lintegral_congr fun s ↦ ?_
    dsimp only [P_E, μE]
    have hg_shift : Measurable fun r : ℝ≥0 ↦ g (t + e₀ + r) :=
      hg.comp (measurable_const_add (t + e₀))
    rw [poisson_Iio_laplace hlam hg_shift s, lintegral_const_mul _ (hm_v s)]
  rw [lintegral_congr h_e0]
  have h_ratio : ∀ e₀ : ℝ≥0,
      (ENNReal.expNeg (g (t + e₀)) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-k * (e₀ : ℝ))) *
        coxShiftedLaplace lam k G g (t + e₀) =
      ENNReal.ofReal (Real.exp (-k * (e₀ : ℝ))) *
        ((ENNReal.expNeg (g (t + e₀)) : ℝ≥0∞) * coxShiftedLaplace lam k G g (t + e₀)) := by
    intro e₀; ring
  simp_rw [h_ratio]
  change (∫⁻ e₀ : ℝ≥0,
      ENNReal.ofReal (Real.exp (-k * (e₀ : ℝ))) *
        ((ENNReal.expNeg (g (t + e₀)) : ℝ≥0∞) * coxShiftedLaplace lam k G g (t + e₀))
      ∂(TauCeti.Probability.nnrealExpMeasure lam)) =
    ENNReal.ofReal (lam / (lam + k)) *
      (∫⁻ w : ℝ≥0, ENNReal.expNeg (g (t + w)) * coxShiftedLaplace lam k G g (t + w)
        ∂(TauCeti.Probability.nnrealExpMeasure (lam + k)))
  have hm_rhs_r : Measurable fun r : ℝ ↦
      (ENNReal.expNeg (g (t + Real.toNNReal r)) : ℝ≥0∞) *
        coxShiftedLaplace lam k G g (t + Real.toNNReal r) :=
    (ENNReal.continuous_coe.measurable.comp
      (ENNReal.measurable_expNeg.comp
        (hg.comp (measurable_const.add measurable_real_toNNReal)))).mul
      (hM_meas.comp (measurable_const.add measurable_real_toNNReal))
  have hm_lhs_r : Measurable fun r : ℝ ↦
      ENNReal.ofReal (Real.exp (-k * (Real.toNNReal r : ℝ))) *
        ((ENNReal.expNeg (g (t + Real.toNNReal r)) : ℝ≥0∞) *
          coxShiftedLaplace lam k G g (t + Real.toNNReal r)) :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).mul hm_rhs_r
  have h_pdf_meas : ∀ r : ℝ, Measurable (exponentialPDF r) :=
    fun r ↦ (measurable_exponentialPDFReal r).ennreal_ofReal
  rw [TauCeti.Probability.nnrealExpMeasure_def,
    lintegral_map (by fun_prop) measurable_real_toNNReal,
    TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi lam,
    lintegral_withDensity_eq_lintegral_mul _ (h_pdf_meas lam) hm_lhs_r,
    TauCeti.Probability.nnrealExpMeasure_def,
    lintegral_map (by fun_prop) measurable_real_toNNReal,
    TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi (lam + k),
    lintegral_withDensity_eq_lintegral_mul _ (h_pdf_meas (lam + k)) hm_rhs_r,
    ← lintegral_const_mul _ ((h_pdf_meas (lam + k)).mul hm_rhs_r)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  simp only [Pi.mul_apply, exponentialPDF_of_nonneg hr.le]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (div_nonneg hlam.le (add_pos hlam hk).le)]
  congr 3
  have hlk : lam + k ≠ 0 := (add_pos hlam hk).ne'
  calc lam * Real.exp (-(lam * r)) * Real.exp (-k * (Real.toNNReal r : ℝ))
      = lam * (Real.exp (-(lam * r)) * Real.exp (-k * r)) := by
          rw [Real.coe_toNNReal r hr.le]; ring
    _ = lam * Real.exp (-(lam * r) + -k * r) := by rw [← Real.exp_add]
    _ = lam / (lam + k) * ((lam + k) * Real.exp (-((lam + k) * r))) := by
          have heq : -(lam * r) + -k * r = -((lam + k) * r) := by ring
          rw [heq]; field_simp

lemma coxShiftedLaplace_oneStep {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) (t : ℝ≥0) :
    coxShiftedLaplace lam k G g t =
      ENNReal.ofReal (lam / (lam + k)) *
        (∫⁻ w : ℝ≥0, ENNReal.expNeg (g (t + w)) * coxShiftedLaplace lam k G g (t + w)
          ∂(TauCeti.Probability.nnrealExpMeasure (lam + k))) +
      ENNReal.ofReal (k / (lam + k)) *
        (∫⁻ x : ℝ≥0, (∫⁻ v : ℝ≥0, coxShiftedLaplace lam k G g (t + x + v) ∂G)
          ∂(TauCeti.Probability.nnrealExpMeasure (lam + k))) := by
  let μU := TauCeti.Probability.nnrealExpMeasure k
  let μE := TauCeti.Probability.nnrealExpMeasure lam
  have : IsProbabilityMeasure μU := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hk
  have : IsProbabilityMeasure μE := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hlam
  let P_E := Measure.infinitePi fun _ : ℕ ↦ μE
  have hM_meas := measurable_coxShiftedLaplace hk lam G hg
  have hq : Measurable fun s : ℝ≥0 ↦ g (t + s) := hg.comp (measurable_const_add t)
  let H_off (u : ℝ≥0) : ℝ≥0∞ := ∫⁻ v : ℝ≥0, coxShiftedLaplace lam k G g (t + u + v) ∂G
  have hH_off_meas : Measurable H_off :=
    (hM_meas.comp ((measurable_const.add measurable_fst).add measurable_snd)).lintegral_prod_right'
  have harr : ∀ m : ℕ,
      Measurable (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1)) :=
    fun m ↦ TauCeti.Probability.measurable_arrival (fun j ↦ measurable_pi_apply j) (m + 1)
  have hsub_pois : ∀ u : ℝ≥0,
      (ENNReal.expNeg (ENNReal.ofReal lam *
        ∫⁻ s : ℝ≥0 in Set.Iio u, (1 - (ENNReal.expNeg (g (t + s)) : ℝ≥0∞)) ∂TauCeti.nnvolume) :
        ℝ≥0∞) =
      ∫⁻ e : ℕ → ℝ≥0,
        (ENNReal.expNeg (∑' m : ℕ, (Set.Iio u).indicator (fun s ↦ g (t + s))
          (TauCeti.Probability.arrival (fun j (w : ℕ → ℝ≥0) ↦ w j) (m + 1) e)) : ℝ≥0∞)
        ∂P_E := fun u ↦ by
    rw [poisson_Iio_laplace hlam hq u]
  rw [coxShiftedLaplace_cycle1 hk G hg t]
  simp_rw [hsub_pois]
  have hpull_G : ∀ u : ℝ≥0,
      (∫⁻ v : ℝ≥0,
        (∫⁻ e : ℕ → ℝ≥0,
          ENNReal.expNeg (∑' m : ℕ, (Set.Iio u).indicator (fun s ↦ g (t + s))
            (TauCeti.Probability.arrival (fun j (w : ℕ → ℝ≥0) ↦ w j) (m + 1) e)) ∂P_E) *
        coxShiftedLaplace lam k G g (t + u + v) ∂G) =
      (∫⁻ e : ℕ → ℝ≥0,
        ENNReal.expNeg (∑' m : ℕ, (Set.Iio u).indicator (fun s ↦ g (t + s))
          (TauCeti.Probability.arrival (fun j (w : ℕ → ℝ≥0) ↦ w j) (m + 1) e)) ∂P_E) *
      H_off u := fun u ↦
    lintegral_const_mul _ (hM_meas.comp (measurable_const_add (t + u)))
  simp_rw [hpull_G]
  have h_outer_u :
      (∫⁻ u : ℝ≥0,
        (∫⁻ e : ℕ → ℝ≥0,
          ENNReal.expNeg (∑' m : ℕ, (Set.Iio u).indicator (fun s ↦ g (t + s))
            (TauCeti.Probability.arrival (fun j (w : ℕ → ℝ≥0) ↦ w j) (m + 1) e)) ∂P_E) *
        H_off u ∂μU) =
      ∫⁻ u : ℝ≥0, ∫⁻ e₀ : ℝ≥0,
        (({w : ℝ≥0 | u ≤ w}).indicator (fun _ ↦ H_off u) e₀ +
          ({w : ℝ≥0 | w < u}).indicator (fun w ↦
            ENNReal.expNeg (g (t + w)) *
              (∫⁻ e' : ℕ → ℝ≥0,
                ENNReal.expNeg (∑' m : ℕ, (Set.Iio (u - w)).indicator (fun s ↦ g (t + w + s))
                  (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) e')) ∂P_E) *
              H_off u) e₀) ∂μE ∂μU :=
    lintegral_congr fun u ↦ coxShiftedLaplace_inner_split hlam hk G hg t u
  rw [h_outer_u]
  have hmA : Measurable ({q : ℝ≥0 × ℝ≥0 | q.1 ≤ q.2}.indicator (fun q ↦ H_off q.1)) :=
    (hH_off_meas.comp measurable_fst).indicator (measurableSet_le measurable_fst measurable_snd)
  have hmB : Measurable ({q : ℝ≥0 × ℝ≥0 | q.2 < q.1}.indicator (fun q ↦
      ENNReal.expNeg (g (t + q.2)) *
        (∫⁻ e' : ℕ → ℝ≥0,
          ENNReal.expNeg (∑' m : ℕ, (Set.Iio (q.1 - q.2)).indicator (fun s ↦ g (t + q.2 + s))
            (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) e')) ∂P_E) *
        H_off q.1)) := by
    have hind_q : Measurable fun q : (ℝ≥0 × ℝ≥0) × (ℕ → ℝ≥0) ↦
        ∑' m : ℕ, ({r : (ℝ≥0 × ℝ≥0) × (ℕ → ℝ≥0) |
          TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) r.2 <
            r.1.1 - r.1.2}).indicator
          (fun r ↦ g (t + r.1.2 +
            TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) r.2)) q :=
      Measurable.tsum fun m ↦
        (hg.comp ((measurable_const.add (measurable_snd.comp measurable_fst)).add
          ((harr m).comp measurable_snd))).indicator
          (measurableSet_lt ((harr m).comp measurable_snd)
            ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst)))
    have hlint_q : Measurable fun q : ℝ≥0 × ℝ≥0 ↦
        ∫⁻ e' : ℕ → ℝ≥0,
          ENNReal.expNeg (∑' m : ℕ, (Set.Iio (q.1 - q.2)).indicator (fun s ↦ g (t + q.2 + s))
            (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) e')) ∂P_E := by
      have heq2 : (fun q : ℝ≥0 × ℝ≥0 ↦
          ∫⁻ e' : ℕ → ℝ≥0,
            ENNReal.expNeg (∑' m : ℕ, (Set.Iio (q.1 - q.2)).indicator (fun s ↦ g (t + q.2 + s))
              (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) e')) ∂P_E) =
          fun q : ℝ≥0 × ℝ≥0 ↦ ∫⁻ e' : ℕ → ℝ≥0,
            (ENNReal.expNeg (∑' m : ℕ, ({r : (ℝ≥0 × ℝ≥0) × (ℕ → ℝ≥0) |
              TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) r.2 <
                r.1.1 - r.1.2}).indicator
              (fun r ↦ g (t + r.1.2 +
                TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) r.2))
              (q, e')) : ℝ≥0∞) ∂P_E := by
        ext q; refine lintegral_congr fun e' ↦ ?_; congr 2
      rw [heq2]
      exact (ENNReal.continuous_coe.measurable.comp
        (ENNReal.measurable_expNeg.comp hind_q)).lintegral_prod_right'
    have h1 : Measurable fun q : ℝ≥0 × ℝ≥0 ↦ (ENNReal.expNeg (g (t + q.2)) : ℝ≥0∞) :=
      ENNReal.continuous_coe.measurable.comp
        (ENNReal.measurable_expNeg.comp (hg.comp (measurable_const.add measurable_snd)))
    exact ((h1.mul hlint_q).mul (hH_off_meas.comp measurable_fst)).indicator
      (measurableSet_lt measurable_snd measurable_fst)
  have h_pair_eq : ∀ u e₀ : ℝ≥0,
      (({w : ℝ≥0 | u ≤ w}).indicator (fun _ ↦ H_off u) e₀ +
        ({w : ℝ≥0 | w < u}).indicator (fun w ↦
          ENNReal.expNeg (g (t + w)) *
            (∫⁻ e' : ℕ → ℝ≥0,
              ENNReal.expNeg (∑' m : ℕ, (Set.Iio (u - w)).indicator (fun s ↦ g (t + w + s))
                (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) e')) ∂P_E) *
            H_off u) e₀) =
      (({q : ℝ≥0 × ℝ≥0 | q.1 ≤ q.2}.indicator (fun q ↦ H_off q.1)) +
        ({q : ℝ≥0 × ℝ≥0 | q.2 < q.1}.indicator (fun q ↦
          ENNReal.expNeg (g (t + q.2)) *
            (∫⁻ e' : ℕ → ℝ≥0,
              ENNReal.expNeg (∑' m : ℕ, (Set.Iio (q.1 - q.2)).indicator (fun s ↦ g (t + q.2 + s))
                (TauCeti.Probability.arrival (fun j (z : ℕ → ℝ≥0) ↦ z j) (m + 1) e')) ∂P_E) *
            H_off q.1))) (u, e₀) := by
    intro u e₀
    simp only [Pi.add_apply]
    by_cases h1 : u ≤ e₀ <;> by_cases h2 : e₀ < u
    · exact absurd h2 (not_lt.mpr h1)
    · simp [h1, h2]
    · simp [h1, h2]
    · exact absurd (lt_of_not_ge h1) h2
  simp_rw [h_pair_eq]
  rw [← lintegral_prod _ (hmA.add hmB).aemeasurable]
  simp only [Pi.add_apply]
  rw [lintegral_add_left hmA _, add_comm]
  congr 1
  · exact coxShiftedLaplace_on_part hlam hk G hg t
  · exact prod_nnrealExp_off_le_split hlam hk hH_off_meas

/-- When `g (t + s) = 0` for all `s : ℝ≥0`, `coxShiftedLaplace lam k G g t = 1`. -/
lemma coxShiftedLaplace_eq_one_of_forall_eq_zero {lam k : ℝ} (hk : 0 < k)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] {g : ℝ≥0 → ℝ≥0∞} {t : ℝ≥0}
    (hg0 : ∀ s : ℝ≥0, g (t + s) = 0) :
    coxShiftedLaplace lam k G g t = 1 := by
  let _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hk
  unfold coxShiftedLaplace
  have hinner : ∀ ω : (ℕ → ℝ≥0) × (ℕ → ℝ≥0),
      (ENNReal.expNeg (∫⁻ s : ℝ≥0, (1 - (ENNReal.expNeg (g (t + s)) : ℝ≥0∞)) *
        ENNReal.ofReal (altIntensityPath lam (fun n ↦ ω.1 n) (fun n ↦ ω.2 n) s)
        ∂TauCeti.nnvolume) : ℝ≥0∞) = 1 := fun ω ↦ by
    simp [hg0]
  simp_rw [hinner]
  rw [lintegral_const, measure_univ, mul_one]

/-- At `t = 0`, `coxShiftedLaplace lam k G h 0` equals the canonical expectation of
`exp(-∫ 1 - exp(-h(x)) d(altDirectingMeasure lam U V)(x))`. -/
lemma coxShiftedLaplace_zero_eq_lintegral_altDirectingMeasure (lam k : ℝ)
    (G : Measure ℝ≥0) {h : ℝ≥0 → ℝ≥0∞} (hh : Measurable h) :
    coxShiftedLaplace lam k G h 0 =
      ∫⁻ p : (ℕ → ℝ≥0) × (ℕ → ℝ≥0),
        (ENNReal.expNeg (∫⁻ x : ℝ≥0, 1 - (ENNReal.expNeg (h x) : ℝ≥0∞)
          ∂(altDirectingMeasure lam p.1 p.2)) : ℝ≥0∞)
        ∂((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure k).prod
          (Measure.infinitePi fun _ : ℕ ↦ G)) := by
  unfold coxShiftedLaplace
  refine lintegral_congr fun p ↦ ?_
  simp only [zero_add]
  congr 1
  have hdens : Measurable fun s : ℝ≥0 ↦ ENNReal.ofReal (altIntensityPath lam p.1 p.2 s) :=
    ENNReal.measurable_ofReal.comp ((measurable_altIntensityPath lam
      (U := fun m (_ : ℝ≥0) ↦ p.1 m) (V := fun m (_ : ℝ≥0) ↦ p.2 m)
      (fun _ ↦ measurable_const) (fun _ ↦ measurable_const)).comp
      (measurable_id.prodMk (measurable_const (a := (0 : ℝ≥0)))))
  rw [altDirectingMeasure_def, lintegral_withDensity_eq_lintegral_mul _ hdens (by fun_prop)]
  congr 1
  refine lintegral_congr fun s ↦ mul_comm _ _

end CoxLaplaceRenewalEquation

end Papers.arxiv_2409_18362

end

end
